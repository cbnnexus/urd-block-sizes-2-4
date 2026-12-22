#!/usr/bin/env python3
"""Independent first-principles verifier for six (v, {2, 4}, 1)-URDs with r2 = 2.

Written directly from the combinatorial definition and group-development recipe
for v in {108, 120, 132, 156, 168, 204}, without importing or copying the
finder's verifier or generator.
"""

from __future__ import annotations

import argparse
import copy
import json
import random
import sys
from collections import Counter
from pathlib import Path
from typing import Any

TARGET_ORDERS = (108, 120, 132, 156, 168, 204)


class VerificationError(ValueError):
    """Raised when a design, starter certificate, or comparison fails."""


def _no_duplicate_keys_hook(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        if k in out:
            raise VerificationError(f"Duplicate JSON key: {k!r}")
        out[k] = v
    return out


def load_json_strict(path: Path) -> Any:
    with path.open("r", encoding="utf-8") as fh:
        return json.load(fh, object_pairs_hook=_no_duplicate_keys_hook)


def is_strict_int(val: Any) -> bool:
    return type(val) is int


def check_strict_int_range(val: Any, lo: int, hi_exclusive: int, label: str) -> int:
    if not is_strict_int(val):
        raise VerificationError(
            f"{label}: expected strict int, got {type(val).__name__} ({val!r})"
        )
    if not (lo <= val < hi_exclusive):
        raise VerificationError(
            f"{label}: integer {val} out of range [{lo}, {hi_exclusive})"
        )
    return val


# ---------------------------------------------------------------------------
# 1. Direct definition checker for a (v, {2, 4}, 1)-URD with r2 = 2
# ---------------------------------------------------------------------------


def verify_schedule_from_definition(
    v: int,
    pair_rounds: Any,
    four_rounds: Any,
    *,
    label: str = "schedule",
) -> dict[str, Any]:
    """Verify a schedule directly from the definition of a (v, {2, 4}, 1)-URD with r2=2.

    Checks:
    - Exact arithmetic feasibility: v >= 12 and v % 12 == 0, r2 = 2, r4 = (v - 3) / 3.
    - Exact integer point labels 0..v-1 (rejecting bool, float, str, out-of-range).
    - Exact round counts and uniform block sizes (2 for pair_rounds, 4 for four_rounds).
    - Every round is an exact partition of {0, ..., v - 1}.
    - Direct count of every unordered pair {a, b} (0 <= a < b < v):
      * each pair occurs at most once in four_rounds;
      * each pair occurs at most once in pair_rounds;
      * each pair occurs exactly once in total across pair_rounds and four_rounds.
    - Leave graph L after removing all four-round edges:
      * 2-regular simple graph on {0, ..., v - 1};
      * every connected component is an even cycle (no odd cycles / triangles);
      * the two pair rounds are edge-disjoint perfect matchings whose union is E(L),
        alternating along every cycle.
    """
    if not is_strict_int(v) or v < 12 or v % 12 != 0:
        raise VerificationError(
            f"{label}: order v={v!r} must be a positive multiple of 12"
        )

    expected_r2 = 2
    expected_r4 = (v - 3) // 3
    if 2 + 3 * expected_r4 != v - 1:
        raise VerificationError(f"{label}: arithmetic mismatch for v={v}")
    expected_pairs_per_round = v // 2
    expected_fours_per_round = v // 4
    expected_total_pairs = v * (v - 1) // 2

    if not isinstance(pair_rounds, list):
        raise VerificationError(f"{label}: pair_rounds must be a list")
    if not isinstance(four_rounds, list):
        raise VerificationError(f"{label}: four_rounds must be a list")
    if len(pair_rounds) != expected_r2:
        raise VerificationError(
            f"{label}: expected {expected_r2} pair rounds, got {len(pair_rounds)}"
        )
    if len(four_rounds) != expected_r4:
        raise VerificationError(
            f"{label}: expected {expected_r4} four rounds, got {len(four_rounds)}"
        )

    # Explicit flat count arrays indexed by upper-triangular pair (a, b) with a < b.
    # For v <= 204, v*v <= 41616, so direct dense counting is exact and fast.
    four_counts = bytearray(v * v)
    pair_counts = bytearray(v * v)

    # Validate four-rounds and tally pairs from 4-blocks.
    four_pair_total = 0
    for r_idx, rnd in enumerate(four_rounds):
        if not isinstance(rnd, list) or len(rnd) != expected_fours_per_round:
            raise VerificationError(
                f"{label}: four round {r_idx} must have {expected_fours_per_round} blocks"
            )
        seen = bytearray(v)
        for b_idx, blk in enumerate(rnd):
            if not isinstance(blk, list) or len(blk) != 4:
                raise VerificationError(
                    f"{label}: four round {r_idx} block {b_idx} must be a 4-element list"
                )
            pts = [
                check_strict_int_range(
                    x, 0, v, f"{label}: four[{r_idx}][{b_idx}][{i}]"
                )
                for i, x in enumerate(blk)
            ]
            for x in pts:
                if seen[x]:
                    raise VerificationError(
                        f"{label}: point {x} repeated in four round {r_idx}"
                    )
                seen[x] = 1
            for i in range(4):
                ai = pts[i]
                for j in range(i + 1, 4):
                    bj = pts[j]
                    a, b = (ai, bj) if ai < bj else (bj, ai)
                    idx = a * v + b
                    if four_counts[idx] >= 1:
                        raise VerificationError(
                            f"{label}: unordered pair ({a}, {b}) repeated in four rounds "
                            f"(at four round {r_idx}, block {b_idx})"
                        )
                    four_counts[idx] = 1
                    four_pair_total += 1
        if sum(seen) != v:
            raise VerificationError(
                f"{label}: four round {r_idx} does not partition 0..{v-1}"
            )

    # Build the leave graph L of pairs missing after all four-rounds.
    leave_edges: set[tuple[int, int]] = set()
    leave_adj: list[list[int]] = [[] for _ in range(v)]
    for a in range(v):
        row_off = a * v
        for b in range(a + 1, v):
            if four_counts[row_off + b] == 0:
                leave_edges.add((a, b))
                leave_adj[a].append(b)
                leave_adj[b].append(a)

    # Check leave graph is 2-regular and decompose into disjoint cycles.
    for u in range(v):
        if len(leave_adj[u]) != 2:
            raise VerificationError(
                f"{label}: leave graph vertex {u} has degree {len(leave_adj[u])}, expected 2"
            )

    visited = bytearray(v)
    cycle_lengths: Counter[int] = Counter()
    cycles: list[list[int]] = []
    for start in range(v):
        if visited[start]:
            continue
        cyc: list[int] = []
        prev = -1
        cur = start
        while True:
            visited[cur] = 1
            cyc.append(cur)
            n0, n1 = leave_adj[cur]
            nxt = n1 if n0 == prev else n0
            prev, cur = cur, nxt
            if cur == start:
                break
            if visited[cur]:
                raise VerificationError(
                    f"{label}: leave graph component at {start} is not a simple cycle"
                )
        if len(cyc) < 4 or len(cyc) % 2 != 0:
            raise VerificationError(
                f"{label}: leave graph contains cycle of length {len(cyc)} "
                f"(must be even and >= 4; odd cycles cannot split into two matchings)"
            )
        cycle_lengths[len(cyc)] += 1
        cycles.append(cyc)

    # Validate pair-rounds and tally pairs from 2-blocks.
    matching_edges: list[set[tuple[int, int]]] = []
    pair_total = 0
    for r_idx, rnd in enumerate(pair_rounds):
        if not isinstance(rnd, list) or len(rnd) != expected_pairs_per_round:
            raise VerificationError(
                f"{label}: pair round {r_idx} must have {expected_pairs_per_round} blocks"
            )
        seen = bytearray(v)
        m_edges: set[tuple[int, int]] = set()
        for b_idx, blk in enumerate(rnd):
            if not isinstance(blk, list) or len(blk) != 2:
                raise VerificationError(
                    f"{label}: pair round {r_idx} block {b_idx} must be a 2-element list"
                )
            p0 = check_strict_int_range(blk[0], 0, v, f"{label}: pair[{r_idx}][{b_idx}][0]")
            p1 = check_strict_int_range(blk[1], 0, v, f"{label}: pair[{r_idx}][{b_idx}][1]")
            if p0 == p1:
                raise VerificationError(
                    f"{label}: degenerate pair ({p0}, {p1}) in pair round {r_idx}"
                )
            for x in (p0, p1):
                if seen[x]:
                    raise VerificationError(
                        f"{label}: point {x} repeated in pair round {r_idx}"
                    )
                seen[x] = 1
            a, b = (p0, p1) if p0 < p1 else (p1, p0)
            idx = a * v + b
            if pair_counts[idx] >= 1:
                raise VerificationError(
                    f"{label}: unordered pair ({a}, {b}) repeated across pair rounds"
                )
            if four_counts[idx] >= 1:
                raise VerificationError(
                    f"{label}: unordered pair ({a}, {b}) appears in both pair and four rounds"
                )
            pair_counts[idx] = 1
            m_edges.add((a, b))
            pair_total += 1
        if sum(seen) != v:
            raise VerificationError(
                f"{label}: pair round {r_idx} does not partition 0..{v-1}"
            )
        matching_edges.append(m_edges)

    # Direct exhaustive verification of all v(v-1)/2 unordered pairs.
    missing_total = 0
    bad_total = 0
    for a in range(v):
        row_off = a * v
        for b in range(a + 1, v):
            c = four_counts[row_off + b] + pair_counts[row_off + b]
            if c == 0:
                missing_total += 1
            elif c != 1:
                bad_total += 1
    if missing_total != 0 or bad_total != 0:
        raise VerificationError(
            f"{label}: pair coverage failed (missing={missing_total}, repeated={bad_total})"
        )

    if four_pair_total + pair_total != expected_total_pairs:
        raise VerificationError(
            f"{label}: total pair count mismatch {four_pair_total + pair_total} != {expected_total_pairs}"
        )

    # Confirm the two matchings are disjoint, exhaust leave_edges, and alternate on every cycle.
    m0, m1 = matching_edges
    if m0 & m1:
        raise VerificationError(f"{label}: pair rounds share edges")
    if (m0 | m1) != leave_edges:
        raise VerificationError(
            f"{label}: union of two pair rounds does not equal leave graph edges"
        )
    for cyc in cycles:
        k = len(cyc)
        edge_colors = []
        for i in range(k):
            u, w = cyc[i], cyc[(i + 1) % k]
            e = (u, w) if u < w else (w, u)
            if e in m0:
                edge_colors.append(0)
            elif e in m1:
                edge_colors.append(1)
            else:
                raise VerificationError(f"{label}: leave edge {e} missing from pair rounds")
        for i in range(k):
            if edge_colors[i] == edge_colors[(i + 1) % k]:
                raise VerificationError(
                    f"{label}: pair rounds do not alternate around leave cycle"
                )

    return {
        "v": v,
        "r2": expected_r2,
        "r4": expected_r4,
        "total_pairs": expected_total_pairs,
        "four_pairs": four_pair_total,
        "pair_pairs": pair_total,
        "leave_cycles": dict(sorted(cycle_lengths.items())),
    }


# ---------------------------------------------------------------------------
# 2. Finite abelian group model & independent starter expansion
# ---------------------------------------------------------------------------


class AbelianGroup:
    """Additive group G of order m = v/2: Z/mZ for v != 108, Z/18Z x Z/3Z for v = 108."""

    def __init__(self, v: int) -> None:
        if v % 12 != 0 or v < 12:
            raise VerificationError(f"Unsupported order v={v}")
        self.v = v
        self.n = v // 12
        self.m = v // 2
        self.is_product_108 = v == 108
        self.h = 9 if self.is_product_108 else (self.m // 2)

    def add(self, x: int, y: int) -> int:
        if self.is_product_108:
            ax, bx = x % 18, x // 18
            ay, by = y % 18, y // 18
            return ((ax + ay) % 18) + 18 * ((bx + by) % 3)
        return (x + y) % self.m

    def sub(self, x: int, y: int) -> int:
        if self.is_product_108:
            ax, bx = x % 18, x // 18
            ay, by = y % 18, y // 18
            return ((ax - ay) % 18) + 18 * ((bx - by) % 3)
        return (x - y) % self.m

    def shift_point(self, pt: int, t: int) -> int:
        x, layer = divmod(pt, 2)
        return 2 * self.add(x, t) + layer

    def projection_index(self, r: int, x: int) -> int:
        if self.is_product_108:
            a, b = x % 18, x // 18
            if r == 18:
                return a
            if r == 6:
                return (a % 2) + 2 * b
            if r == 2:
                return a % 2
            raise VerificationError(f"Unexpected r={r} for product group at v=108")
        if self.m % r != 0:
            raise VerificationError(f"r={r} does not divide m={self.m}")
        return x % r

    def proj_is_homomorphism_cosets(self, r: int) -> None:
        """Verify independently that fibers of projection_index(r, .) are cosets of a subgroup."""
        ker = {x for x in range(self.m) if self.projection_index(r, x) == 0}
        if len(ker) != self.m // r:
            raise VerificationError(f"Kernel size mismatch for r={r}")
        for x in ker:
            for y in ker:
                if self.sub(x, y) not in ker:
                    raise VerificationError(f"Kernel not a subgroup for r={r}")
        fibers: dict[int, set[int]] = {j: set() for j in range(r)}
        for x in range(self.m):
            j = self.projection_index(r, x)
            fibers[j].add(x)
        for j, fib in fibers.items():
            if len(fib) != len(ker):
                raise VerificationError(f"Fiber {j} wrong size for r={r}")
            rep = next(iter(fib))
            coset = {self.add(rep, k) for k in ker}
            if coset != fib:
                raise VerificationError(f"Fiber {j} is not a coset of kernel for r={r}")

    def element_order(self, g: int) -> int:
        cur = 0
        for step in range(1, self.m + 1):
            cur = self.add(cur, g)
            if cur == 0:
                return step
        raise VerificationError(f"Could not determine order of {g}")

    def short_shifts(self) -> list[int]:
        if self.is_product_108:
            # Shifts (a, b) with 0 <= a < 9, 0 <= b < 3 in increasing encoded integer x = a + 18b.
            return [a + 18 * b for b in range(3) for a in range(9)]
        return list(range(self.m // 2))


def verify_and_expand_starter(v: int, starter: Any) -> tuple[dict[str, Any], dict[str, Any]]:
    """Independently check algebraic starter conditions AND expand into full rounds."""
    if not isinstance(starter, dict):
        raise VerificationError(f"v={v}: starter entry must be a JSON object")
    expected_keys = {"groups", "matchings", "short"}
    if set(starter.keys()) != expected_keys:
        raise VerificationError(
            f"v={v}: starter keys {set(starter.keys())} != {expected_keys}"
        )

    G = AbelianGroup(v)
    # Check involution h
    if G.h == 0 or G.add(G.h, G.h) != 0:
        raise VerificationError(f"v={v}: invalid involution h={G.h}")
    nonzero_order2 = [x for x in range(1, G.m) if G.add(x, x) == 0]
    if nonzero_order2 != [G.h]:
        raise VerificationError(
            f"v={v}: expected unique order-2 element {G.h}, found {nonzero_order2}"
        )

    # 1. Matchings
    matchings = starter["matchings"]
    if not isinstance(matchings, list) or len(matchings) != 2:
        raise VerificationError(f"v={v}: matchings must be a list of length 2")
    s0 = check_strict_int_range(matchings[0], 0, G.m, f"v={v}: matchings[0]")
    s1 = check_strict_int_range(matchings[1], 0, G.m, f"v={v}: matchings[1]")
    if s0 == s1:
        raise VerificationError(f"v={v}: matchings offsets must be distinct")

    # 2. Short starter block: must be { (0,0), (h,0), (d,1), (d+h,1) }
    short_blk = starter["short"]
    if not isinstance(short_blk, list) or len(short_blk) != 4:
        raise VerificationError(f"v={v}: short must be a list of 4 integers")
    short_pts = [
        check_strict_int_range(x, 0, v, f"v={v}: short[{i}]")
        for i, x in enumerate(short_blk)
    ]
    if len(set(short_pts)) != 4:
        raise VerificationError(f"v={v}: short block has duplicate points")
    short_l0 = [p // 2 for p in short_pts if p % 2 == 0]
    short_l1 = [p // 2 for p in short_pts if p % 2 == 1]
    if set(short_l0) != {0, G.h}:
        raise VerificationError(
            f"v={v}: short block layer-0 coordinates {short_l0} != {{0, {G.h}}}"
        )
    if len(short_l1) != 2 or G.sub(short_l1[1], short_l1[0]) != G.h:
        raise VerificationError(
            f"v={v}: short block layer-1 coordinates {short_l1} do not differ by h={G.h}"
        )
    d0, d1 = short_l1[0], short_l1[1]

    # Verify short shifts are a complete set of coset reps for {0, h}.
    s_shifts = G.short_shifts()
    coset_union = set()
    for t in s_shifts:
        coset_union.add(t)
        coset_union.add(G.add(t, G.h))
    if len(s_shifts) != G.m // 2 or len(coset_union) != G.m:
        raise VerificationError(f"v={v}: short shifts are not exact coset reps of {{0, h}}")

    # 3. Ordinary groups
    groups = starter["groups"]
    if not isinstance(groups, list):
        raise VerificationError(f"v={v}: groups must be a list")
    expected_rs = [2 * G.n, 6] + [2] * (G.n - 4)
    actual_rs = []

    diff_l0: list[int] = []
    diff_l1: list[int] = []
    diff_cross: list[int] = [d0, d1, s0, s1]

    checked_hom_rs: set[int] = set()

    for g_idx, entry in enumerate(groups):
        if not isinstance(entry, list) or len(entry) != 2:
            raise VerificationError(f"v={v}: groups[{g_idx}] must be [r, blocks]")
        r = check_strict_int_range(entry[0], 1, G.m + 1, f"v={v}: groups[{g_idx}][0]")
        actual_rs.append(r)
        if r % 2 != 0:
            raise VerificationError(f"v={v}: groups[{g_idx}] r={r} must be even")
        if r not in checked_hom_rs:
            G.proj_is_homomorphism_cosets(r)
            checked_hom_rs.add(r)

        blocks = entry[1]
        if not isinstance(blocks, list) or len(blocks) != r // 2:
            raise VerificationError(
                f"v={v}: groups[{g_idx}] expected {r // 2} blocks, got {len(blocks) if isinstance(blocks, list) else type(blocks)}"
            )

        proj_seen_l0: list[int] = []
        proj_seen_l1: list[int] = []
        for b_idx, blk in enumerate(blocks):
            if not isinstance(blk, list) or len(blk) != 4:
                raise VerificationError(
                    f"v={v}: groups[{g_idx}] block {b_idx} must have 4 points"
                )
            pts = [
                check_strict_int_range(
                    p, 0, v, f"v={v}: groups[{g_idx}][1][{b_idx}][{i}]"
                )
                for i, p in enumerate(blk)
            ]
            if len(set(pts)) != 4:
                raise VerificationError(
                    f"v={v}: groups[{g_idx}] block {b_idx} has repeated point"
                )
            coords = [divmod(p, 2) for p in pts]
            for x, lay in coords:
                pj = G.projection_index(r, x)
                if lay == 0:
                    proj_seen_l0.append(pj)
                else:
                    proj_seen_l1.append(pj)
            # Tally differences across all 6 unordered pairs in block
            for i in range(4):
                xi, li = coords[i]
                for j in range(i + 1, 4):
                    xj, lj = coords[j]
                    if li == 0 and lj == 0:
                        diff_l0.append(G.sub(xj, xi))
                        diff_l0.append(G.sub(xi, xj))
                    elif li == 1 and lj == 1:
                        diff_l1.append(G.sub(xj, xi))
                        diff_l1.append(G.sub(xi, xj))
                    elif li == 0 and lj == 1:
                        diff_cross.append(G.sub(xj, xi))
                    else:
                        diff_cross.append(G.sub(xi, xj))

        if sorted(proj_seen_l0) != list(range(r)):
            raise VerificationError(
                f"v={v}: groups[{g_idx}] (r={r}) layer-0 projections do not cover 0..{r-1} once"
            )
        if sorted(proj_seen_l1) != list(range(r)):
            raise VerificationError(
                f"v={v}: groups[{g_idx}] (r={r}) layer-1 projections do not cover 0..{r-1} once"
            )

    if actual_rs != expected_rs:
        raise VerificationError(
            f"v={v}: group r sequence {actual_rs} != expected {expected_rs}"
        )

    expected_within = [x for x in range(G.m) if x not in (0, G.h)]
    expected_cross = list(range(G.m))
    if sorted(diff_l0) != expected_within:
        raise VerificationError(
            f"v={v}: layer-0 difference list failed (len={len(diff_l0)}, expected {len(expected_within)})"
        )
    if sorted(diff_l1) != expected_within:
        raise VerificationError(
            f"v={v}: layer-1 difference list failed (len={len(diff_l1)}, expected {len(expected_within)})"
        )
    if sorted(diff_cross) != expected_cross:
        raise VerificationError(
            f"v={v}: cross-layer difference list failed (len={len(diff_cross)}, expected {len(expected_cross)})"
        )

    # Theoretical leave cycle prediction from matchings s0, s1
    delta = G.sub(s1, s0)
    ord_delta = G.element_order(delta)
    predicted_leave_cycles = {2 * ord_delta: G.m // ord_delta}

    # 4. Expand into full round lists
    pair_rounds: list[list[list[int]]] = []
    for s in (s0, s1):
        base_pair = [0, 2 * s + 1]
        rnd = [[G.shift_point(base_pair[0], t), G.shift_point(base_pair[1], t)] for t in range(G.m)]
        pair_rounds.append(rnd)

    four_rounds: list[list[list[int]]] = []
    # First round: short block shifted by coset reps of {0, h}
    short_round = [[G.shift_point(p, t) for p in short_pts] for t in s_shifts]
    four_rounds.append(short_round)

    # Remaining rounds from groups
    for r, blocks in groups:
        shifts_by_j: list[list[int]] = [[] for _ in range(r)]
        for t in range(G.m):
            shifts_by_j[G.projection_index(r, t)].append(t)
        for j in range(r):
            rnd = []
            for t in shifts_by_j[j]:
                for blk in blocks:
                    rnd.append([G.shift_point(p, t) for p in blk])
            four_rounds.append(rnd)

    expanded = {"pairs": pair_rounds, "fours": four_rounds}
    alg_summary = {
        "v": v,
        "group": "Z18xZ3" if G.is_product_108 else f"Z{G.m}",
        "within_diff_count": len(diff_l0),
        "cross_diff_count": len(diff_cross),
        "predicted_leave_cycles": predicted_leave_cycles,
    }
    return expanded, alg_summary


def canonicalize_rounds(rounds: list[list[list[int]]]) -> list[list[list[int]]]:
    """Order-invariant canonical representation of a list of rounds."""
    return sorted(sorted(sorted(blk) for blk in rnd) for rnd in rounds)


# ---------------------------------------------------------------------------
# 3. Relabeling & adversarial mutation self-tests
# ---------------------------------------------------------------------------


def relabel_schedule(
    v: int,
    pair_rounds: list[list[list[int]]],
    four_rounds: list[list[list[int]]],
    perm: list[int],
) -> tuple[list[list[list[int]]], list[list[list[int]]]]:
    p2 = [[[perm[x] for x in blk] for blk in rnd] for rnd in pair_rounds]
    f2 = [[[perm[x] for x in blk] for blk in rnd] for rnd in four_rounds]
    return p2, f2


def expect_fail(name: str, fn) -> None:
    try:
        fn()
    except VerificationError:
        return
    raise AssertionError(f"Self-test {name!r} unexpectedly PASSED (should have failed!)")


def run_self_tests(
    all_valid: dict[int, tuple[list[list[list[int]]], list[list[list[int]]]]],
    starters: dict[str, Any],
    control108_path: Path | None = None,
) -> dict[str, Any]:
    """Run positive (relabeling) and negative (corruption/triangle-leave/starter) tests."""
    passed_tests: list[str] = []

    # 1. Random relabelings (permutations) on EVERY one of the six valid orders
    rng = random.Random(20261222)
    for v, (vp, vf) in all_valid.items():
        base_res = verify_schedule_from_definition(v, vp, vf, label=f"base-{v}")
        perm = list(range(v))
        rng.shuffle(perm)
        rp, rf = relabel_schedule(v, vp, vf, perm)
        rng.shuffle(rp)
        rng.shuffle(rf)
        for rnd in rp + rf:
            rng.shuffle(rnd)
            for blk in rnd:
                rng.shuffle(blk)
        r_res = verify_schedule_from_definition(v, rp, rf, label=f"relabel-{v}")
        assert r_res["leave_cycles"] == base_res["leave_cycles"]
    passed_tests.append("relabel_and_shuffle_all_6_orders_pass")

    base_v = 108
    base_pairs, base_fours = all_valid[base_v]

    # 2. Strict int type checks (bool, float, str, out-of-range)
    def test_bool_in_four():
        f = copy.deepcopy(base_fours)
        # Replace 0 with False or 1 with True
        for b in f[0]:
            for i, x in enumerate(b):
                if x == 0:
                    b[i] = False
                    break
            else:
                continue
            break
        verify_schedule_from_definition(base_v, base_pairs, f, label="bool-four")

    expect_fail("bool_in_four", test_bool_in_four)
    passed_tests.append("reject_bool_in_four")

    def test_bool_in_pair():
        p = copy.deepcopy(base_pairs)
        for b in p[0]:
            for i, x in enumerate(b):
                if x == 1:
                    b[i] = True
                    break
            else:
                continue
            break
        verify_schedule_from_definition(base_v, p, base_fours, label="bool-pair")

    expect_fail("bool_in_pair", test_bool_in_pair)
    passed_tests.append("reject_bool_in_pair")

    def test_float_label():
        f = copy.deepcopy(base_fours)
        f[0][0][0] = float(f[0][0][0])
        verify_schedule_from_definition(base_v, base_pairs, f, label="float")

    expect_fail("float_label", test_float_label)
    passed_tests.append("reject_float_label")

    def test_out_of_range():
        f = copy.deepcopy(base_fours)
        f[0][0][0] = base_v
        verify_schedule_from_definition(base_v, base_pairs, f, label="oob")

    expect_fail("out_of_range", test_out_of_range)
    passed_tests.append("reject_out_of_range")

    # 3. Damaged rounds: wrong round counts, wrong block size, duplicate/missing point in partition
    expect_fail(
        "drop_four_round",
        lambda: verify_schedule_from_definition(base_v, base_pairs, base_fours[:-1]),
    )
    expect_fail(
        "extra_four_round",
        lambda: verify_schedule_from_definition(
            base_v, base_pairs, base_fours + [copy.deepcopy(base_fours[0])]
        ),
    )
    expect_fail(
        "drop_pair_round",
        lambda: verify_schedule_from_definition(base_v, base_pairs[:-1], base_fours),
    )
    expect_fail(
        "extra_pair_round",
        lambda: verify_schedule_from_definition(
            base_v, base_pairs + [copy.deepcopy(base_pairs[0])], base_fours
        ),
    )
    passed_tests.append("reject_wrong_round_counts")

    def test_damaged_partition():
        f = copy.deepcopy(base_fours)
        f[0][0][0] = f[0][1][0]
        verify_schedule_from_definition(base_v, base_pairs, f)

    expect_fail("damaged_partition", test_damaged_partition)
    passed_tests.append("reject_damaged_partition")

    def test_wrong_block_size():
        f = copy.deepcopy(base_fours)
        f[0][0] = f[0][0][:3]
        verify_schedule_from_definition(base_v, base_pairs, f)

    expect_fail("wrong_block_size", test_wrong_block_size)
    passed_tests.append("reject_wrong_block_size")

    # 4. Swaps (preserves partition, breaks pair coverage / causes repeated pairs)
    def test_swap_in_four_round():
        f = copy.deepcopy(base_fours)
        f[0][0][0], f[0][1][0] = f[0][1][0], f[0][0][0]
        verify_schedule_from_definition(base_v, base_pairs, f)

    expect_fail("swap_in_four_round", test_swap_in_four_round)
    passed_tests.append("reject_swap_in_four_round")

    def test_swap_in_pair_round():
        p = copy.deepcopy(base_pairs)
        p[0][0][0], p[0][1][0] = p[0][1][0], p[0][0][0]
        verify_schedule_from_definition(base_v, p, base_fours)

    expect_fail("swap_in_pair_round", test_swap_in_pair_round)
    passed_tests.append("reject_swap_in_pair_round")

    # 5. Repeated pair across pair rounds (copy round 0 onto round 1)
    def test_repeated_pair_round():
        p = [copy.deepcopy(base_pairs[0]), copy.deepcopy(base_pairs[0])]
        verify_schedule_from_definition(base_v, p, base_fours)

    expect_fail("repeated_pair_round", test_repeated_pair_round)
    passed_tests.append("reject_repeated_pair_round")

    # 6. Triangle leftovers (odd cycles in leave graph)
    tri_fours_24 = _build_rgdd_3_8()
    dummy_p0 = [[2 * i, 2 * i + 1] for i in range(12)]
    dummy_p1 = [[(2 * i + 1) % 24, (2 * i + 2) % 24] for i in range(12)]
    tri_leave = _inspect_four_leave_only(24, tri_fours_24)
    assert tri_leave == {3: 8}, f"Expected 8 triangles in 24-pt control, got {tri_leave}"
    expect_fail(
        "triangle_leave_24",
        lambda: verify_schedule_from_definition(24, [dummy_p0, dummy_p1], tri_fours_24),
    )
    passed_tests.append("reject_triangle_leave_v24_8xK3")

    if control108_path is not None and control108_path.exists():
        ctrl_fours = _parse_glasgow_control(control108_path, 108)
        ctrl_leave = _inspect_four_leave_only(108, ctrl_fours)
        assert ctrl_leave == {3: 36}, f"Expected 36 triangles in control108, got {ctrl_leave}"
        d0 = [[2 * i, 2 * i + 1] for i in range(54)]
        d1 = [[(2 * i + 1) % 108, (2 * i + 2) % 108] for i in range(54)]
        expect_fail(
            "triangle_leave_control108",
            lambda: verify_schedule_from_definition(108, [d0, d1], ctrl_fours),
        )
        passed_tests.append("reject_triangle_leave_control108_36xK3")

    # 7. Starter certificate corruption tests (both Z18xZ3 at 108 and cyclic at 120)
    def test_starter_corrupt_matching():
        s = copy.deepcopy(starters["108"])
        s["matchings"][1] = s["matchings"][0]
        verify_and_expand_starter(108, s)

    expect_fail("starter_corrupt_matching", test_starter_corrupt_matching)

    def test_starter_corrupt_block():
        s = copy.deepcopy(starters["120"])
        s["groups"][0][1][0][0] = (s["groups"][0][1][0][0] + 2) % 120
        verify_and_expand_starter(120, s)

    expect_fail("starter_corrupt_block", test_starter_corrupt_block)

    def test_starter_bool_short():
        s = copy.deepcopy(starters["108"])
        s["short"][0] = False
        verify_and_expand_starter(108, s)

    expect_fail("starter_bool_short", test_starter_bool_short)
    passed_tests.append("reject_corrupted_starters_x3")

    return {"passed": passed_tests, "count": len(passed_tests)}


def _inspect_four_leave_only(v: int, four_rounds: list[list[list[int]]]) -> dict[int, int]:
    """Verify four_rounds are valid disjoint partitions with no repeated pair; return leave cycle counts."""
    seen_pairs: set[tuple[int, int]] = set()
    for rnd in four_rounds:
        pts = [x for blk in rnd for x in blk]
        assert len(pts) == v and set(pts) == set(range(v))
        for blk in rnd:
            assert len(blk) == 4
            for i in range(4):
                for j in range(i + 1, 4):
                    a, b = (blk[i], blk[j]) if blk[i] < blk[j] else (blk[j], blk[i])
                    assert (a, b) not in seen_pairs
                    seen_pairs.add((a, b))
    adj: list[list[int]] = [[] for _ in range(v)]
    for a in range(v):
        for b in range(a + 1, v):
            if (a, b) not in seen_pairs:
                adj[a].append(b)
                adj[b].append(a)
    assert all(len(adj[u]) == 2 for u in range(v))
    vis = bytearray(v)
    counts: Counter[int] = Counter()
    for s in range(v):
        if vis[s]:
            continue
        length = 0
        prev, cur = -1, s
        while True:
            vis[cur] = 1
            length += 1
            n0, n1 = adj[cur]
            nxt = n1 if n0 == prev else n0
            prev, cur = cur, nxt
            if cur == s:
                break
        counts[length] += 1
    return dict(sorted(counts.items()))


def _build_rgdd_3_8() -> list[list[list[int]]]:
    """Construct a 4-RGDD of type 3^8 on (Z_7 x Z_3) U {21, 22, 23} (leave = 8 triangles).

    Points 0..20 encode (x, layer) -> 3*x + layer; points 21, 22, 23 are fixed infinities.
    Developing the 6 base blocks under x -> x + t (mod 7) yields 7 parallel classes of
    six 4-blocks covering every pair except the 8 disjoint triangles {x}xZ_3 and {21,22,23}.
    """
    base_blocks: list[list[int]] = []
    a_vals = (4, 5, 2)
    for k in range(3):
        blk = [21 + k]
        for j in range(3):
            x = a_vals[j]
            layer = (j + k) % 3
            blk.append(3 * x + layer)
        base_blocks.append(blk)
    # Reg blocks (k = 0, 1, 2):
    for k in range(3):
        l0 = k
        l1 = (k + 1) % 3
        blk = [3 * 0 + l0, 3 * 1 + l0, 3 * 3 + l0, 3 * 6 + l1]
        base_blocks.append(blk)

    rounds: list[list[list[int]]] = []
    for t in range(7):
        rnd = []
        for blk in base_blocks:
            shifted = []
            for p in blk:
                if p >= 21:
                    shifted.append(p)
                else:
                    x, lay = divmod(p, 3)
                    shifted.append(3 * ((x + t) % 7) + lay)
            rnd.append(shifted)
        rounds.append(rnd)
    return rounds


def _parse_glasgow_control(path: Path, expected_v: int) -> list[list[list[int]]]:
    """Parse a JSON list of 4-block schedules and extract the 108-point 27x4 control."""
    data = json.loads(path.read_text(encoding="utf-8"))
    if isinstance(data, list):
        for item in data:
            if (
                isinstance(item, dict)
                and item.get("participants") == expected_v
                and "27 groups of size 4" in str(item.get("group_size", ""))
                and isinstance(item.get("message"), str)
            ):
                return json.loads(item["message"])
    raise VerificationError(f"Could not locate 108x4x35 entry in control file {path}")


# ---------------------------------------------------------------------------
# 4. CLI entry point
# ---------------------------------------------------------------------------


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Independent URD verifier.")
    parser.add_argument(
        "--dir",
        type=Path,
        default=Path(__file__).resolve().parent,
        help="Directory containing starters.json and rounds.json",
    )
    parser.add_argument(
        "--skip-self-test",
        action="store_true",
        help="Skip relabeling and adversarial mutation self-tests",
    )
    parser.add_argument(
        "--control108",
        type=Path,
        default=None,
        help="Optional path to an external 108-point 35-round 4-RGDD(3^36) negative control JSON",
    )
    args = parser.parse_args(argv)
    base_dir: Path = args.dir

    starters = load_json_strict(base_dir / "starters.json")
    rounds_data = load_json_strict(base_dir / "rounds.json")

    expected_str_keys = [str(v) for v in TARGET_ORDERS]
    if sorted(starters.keys(), key=int) != expected_str_keys:
        raise VerificationError(
            f"starters.json keys {sorted(starters.keys())} != {expected_str_keys}"
        )
    if sorted(rounds_data.keys(), key=int) != expected_str_keys:
        raise VerificationError(
            f"rounds.json keys {sorted(rounds_data.keys())} != {expected_str_keys}"
        )

    print("Independent first-principles verification of (v, {2, 4}, 1)-URDs with r2 = 2")
    print("=" * 78)
    print(f"{'v':>4} {'r2':>3} {'r4':>3} {'pairs':>7} {'exact_eq':>9} {'canon_eq':>9}  leave_cycles")

    all_valid: dict[int, tuple[list[list[list[int]]], list[list[list[int]]]]] = {}

    for v in TARGET_ORDERS:
        key = str(v)
        # 1. Independently check algebraic starter conditions AND expand
        expanded, alg_info = verify_and_expand_starter(v, starters[key])

        # 2. Verify independently expanded schedule directly from the definition
        exp_res = verify_schedule_from_definition(
            v, expanded["pairs"], expanded["fours"], label=f"expanded-{v}"
        )
        if exp_res["leave_cycles"] != alg_info["predicted_leave_cycles"]:
            raise VerificationError(
                f"v={v}: leave cycle mismatch between direct traversal "
                f"{exp_res['leave_cycles']} and algebraic prediction "
                f"{alg_info['predicted_leave_cycles']}"
            )

        # 3. Verify supplied rounds.json directly from the definition
        supplied = rounds_data[key]
        if not isinstance(supplied, dict) or set(supplied.keys()) != {"pairs", "fours"}:
            raise VerificationError(f"rounds.json[{key!r}] must have keys pairs, fours")
        sup_res = verify_schedule_from_definition(
            v, supplied["pairs"], supplied["fours"], label=f"rounds.json-{v}"
        )

        # 4. Compare independent expansion against supplied rounds.json
        exact_eq = (
            expanded["pairs"] == supplied["pairs"]
            and expanded["fours"] == supplied["fours"]
        )
        canon_eq = (
            canonicalize_rounds(expanded["pairs"]) == canonicalize_rounds(supplied["pairs"])
            and canonicalize_rounds(expanded["fours"]) == canonicalize_rounds(supplied["fours"])
        )
        if not canon_eq:
            raise VerificationError(
                f"v={v}: independent expansion does not match rounds.json even up to reordering"
            )
        if not exact_eq:
            raise VerificationError(
                f"v={v}: independent expansion matches canonically but differs in exact block/round order"
            )
        if exp_res["leave_cycles"] != sup_res["leave_cycles"]:
            raise VerificationError(f"v={v}: leave cycles differ between expanded and supplied")

        print(
            f"{v:>4} {sup_res['r2']:>3} {sup_res['r4']:>3} {sup_res['total_pairs']:>7} "
            f"{str(exact_eq):>9} {str(canon_eq):>9}  {sup_res['leave_cycles']}"
        )

        all_valid[v] = (supplied["pairs"], supplied["fours"])

    if not args.skip_self_test:
        st = run_self_tests(
            all_valid,
            starters,
            control108_path=args.control108,
        )
        print("-" * 78)
        print(f"Adversarial & relabeling self-tests passed ({st['count']}): {', '.join(st['passed'])}")

    print("ALL INDEPENDENT CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
