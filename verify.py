"""Verify starter differences, reconstruct the rounds, and count every pair."""
import json
from collections import Counter
from itertools import combinations
from pathlib import Path

ORDERS = (108, 120, 132, 156, 168, 204)


def need(condition, message="invalid design"):
    if not condition:
        raise ValueError(message)


def read(path):
    def distinct(items):
        obj = dict(items)
        need(len(obj) == len(items), "duplicate key")
        return obj
    obj = json.loads(Path(path).read_text(), object_pairs_hook=distinct)
    need(set(obj) == set(map(str, ORDERS)), "wrong orders")
    return obj


def inspect(v, rounds, k):
    need(type(rounds) is list)
    counts = Counter()
    for row in rounds:
        need(type(row) is list and len(row) == v // k, "wrong number of blocks")
        for block in row:
            need(type(block) is list and len(block) == k, "wrong block size")
            need(all(type(x) is int for x in block), "non-integer label")
            counts.update(combinations(sorted(block), 2))
        need(sorted(x for b in row for x in b) == list(range(v)), "bad partition")
    need(all(t == 1 for t in counts.values()), "repeated pair")
    return counts


def cycle_lengths(v, edges):
    adj = [set() for _ in range(v)]
    for x, y in edges:
        adj[x].add(y)
        adj[y].add(x)
    need(all(len(a) == 2 for a in adj), "leave is not 2-regular")
    unseen = set(range(v))
    cycles = []
    while unseen:
        start = min(unseen)
        last, x = start, min(adj[start])
        unseen.remove(start)
        length = 1
        while x != start:
            need(x in unseen)
            unseen.remove(x)
            length += 1
            last, x = x, next(iter(adj[x] - {last}))
        cycles.append(length)
    return sorted(cycles)


def leave(v, fours):
    need(len(fours) == (v - 3) // 3, "wrong number of fours rounds")
    count = inspect(v, fours, 4)
    missing = set(combinations(range(v), 2)) - count.keys()
    return missing, cycle_lengths(v, missing), count


def check(v, data):
    need(type(v) is int and v > 0 and v % 12 == 0)
    need(type(data) is dict and set(data) == {"pairs", "fours"})
    missing, cycles, count = leave(v, data["fours"])
    need(all(c % 2 == 0 and c >= 4 for c in cycles), "odd cycle in leave")
    need(len(data["pairs"]) == 2, "wrong number of pair rounds")
    pairs = inspect(v, data["pairs"], 2)
    need(pairs.keys() == missing, "matchings disagree with leave")
    count.update(pairs)
    need(count == Counter(combinations(range(v), 2)), "incorrect total counts")
    return cycles


def certificate(v, recipe):
    """Check only the small starter conditions, without producing rounds."""
    n, m = v // 12, v // 2
    h = 9 if v == 108 else m // 2

    def minus(y, x):
        if v == 108:
            return (y - x) % 18 + 18 * ((y // 18 - x // 18) % 3)
        return (y - x) % m

    def proj(x, r):
        if v == 108 and r == 6:
            return (x % 2, x // 18)
        return x % r

    need(set(recipe) == {"groups", "short", "matchings"})
    short = recipe["short"]
    need(len(short) == 4 and all(type(x) is int and 0 <= x < v for x in short))
    d = short[2] // 2
    need(short == [0, 2*h, 2*d+1, 2*minus(d, h)+1], "bad short orbit")
    cross = [d, minus(d, h)] + recipe["matchings"]
    need(len(cross) == 4 and all(type(x) is int and 0 <= x < m for x in cross))
    within = [[], []]
    groups = recipe["groups"]
    need([r for r, _ in groups] == [2*n, 6] + [2]*(n-4))
    for r, blocks in groups:
        need(type(r) is int and len(blocks) == r // 2)
        for b in blocks:
            need(len(b) == 4 and all(type(x) is int and 0 <= x < v for x in b))
            for p, q in combinations(b, 2):
                x, i = divmod(p, 2)
                y, j = divmod(q, 2)
                if i == j:
                    within[i].extend([minus(y, x), minus(x, y)])
                else:
                    cross.append(minus(y, x) if i == 0 else minus(x, y))
        for i in (0, 1):
            residues = [proj(p//2, r) for b in blocks for p in b if p % 2 == i]
            need(len(residues) == len(set(residues)) == r, "bad projection")
    for diffs in within:
        need(sorted(diffs) == sorted(set(range(m)) - {0, h}), "within differences")
    need(sorted(cross) == list(range(m)), "cross differences")


def expand(v, recipe):
    m = v // 2

    def shift(x, t):
        need(type(x) is int and 0 <= x < v)
        if v == 108:
            return x%2 + 2*((x//2+t)%18) + 36*((x//36+t//18)%3)
        return (x + 2*t) % v

    def translate(b, t):
        return [shift(x, t) for x in b]

    result = {"pairs": [], "fours": []}
    for d in recipe["matchings"]:
        need(type(d) is int and 0 <= d < m)
        result["pairs"].append([translate([0, 2*d+1], t) for t in range(m)])
    reps = range(m//2) if v != 108 else [18*j+i for j in range(3) for i in range(9)]
    result["fours"].append([translate(recipe["short"], t) for t in reps])
    for length, blocks in recipe["groups"]:
        need(type(length) is int and length > 0 and m % length == 0)

        def proj(t):
            if v == 108 and length == 6:
                return t%2 + 2*(t//18)
            return t % length

        for i in range(length):
            row = [translate(b, t) for t in range(m) if proj(t) == i for b in blocks]
            result["fours"].append(row)
    return result


def audit(v, recipe, data):
    cycles = check(v, data)
    certificate(v, recipe)
    rebuilt = expand(v, recipe)
    check(v, rebuilt)
    need(data == rebuilt, "rounds differ from recipe")
    print(v, len(data["fours"]), len(data["pairs"]), v*(v-1)//2, dict(Counter(cycles)))


if __name__ == "__main__":
    recipes = read("starters.json")
    lists = read("rounds.json")
    for size in ORDERS:
        audit(size, recipes[str(size)], lists[str(size)])

