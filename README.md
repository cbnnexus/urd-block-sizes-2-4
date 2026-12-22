# Two rounds of pairs and the rest in fours

**Theorem.** For each order in the table there is an index-one uniformly
resolvable design with block sizes 2 and 4 and exactly two parallel classes
of pairs. In each round every person plays once, and across all rounds
every two people meet exactly once.

| People v | Rounds in fours | Rounds in pairs | Distinct meetings | Cycles left after the fours |
| ---: | ---: | ---: | ---: | --- |
| 108 | 35 | 2 | 5,778 | 18 of length 6 |
| 120 | 39 | 2 | 7,140 | 2 of length 60 |
| 132 | 43 | 2 | 8,646 | 2 of length 66 |
| 156 | 51 | 2 | 12,090 | 26 of length 6 |
| 168 | 55 | 2 | 14,028 | 4 of length 42 |
| 204 | 67 | 2 | 20,706 | 6 of length 34 |

Dinitz, Ling and Danziger studied maximum uniformly resolvable designs
[1]. Schuster and Ge [2] gave an earlier list of possible exceptions.
Wei and Ge [3, Theorems 1.5 and 5.1] listed all six cases above as
possible exceptions. Their 84-point construction [3, Lemma 4.1] inspired
the use of simultaneous translations in two layers. The result here
concerns just the six displayed orders. It makes no claim of priority or
of a complete classification. The 24-point case and the cases with a
single pair round are outside the theorem.

## Checking the result

Use Python 3.10 or later in this directory. Only the standard library is needed.

~~~sh
python verify.py
python test_verify.py
python independent_check.py
python generate.py rebuilt
~~~

In `rounds.json`, select an order by its decimal string, then `pairs` or
`fours`. Each entry is a list of rounds, each round a list of blocks,
each block a list of integer labels from 0 through v-1.

`verify.py` checks the small certificate `starters.json`, expands it and
compares every listed block in order, checks the partitions, and counts
unordered pairs directly in both schedules. `independent_check.py` is a
separately written clean-room verifier from the mathematical definition:
it verifies the group homomorphisms and starter difference conditions,
independently expands `starters.json`, confirms exact and canonical
equality with `rounds.json`, exhaustively tallies all v(v-1)/2 unordered
pairs across both formats, verifies that the leave after the fours is a
disjoint union of even cycles matching the two alternating perfect
matchings, and runs 13 relabeling and adversarial self-tests (including
rejection of a genuine triangle-leave 4-RGDD of type 3^8 on 24 points).
`generate.py` writes `rebuilt/rounds.json`, matching `rounds.json` up to
platform line endings. The proof needs no heuristic search.

## Construction and proof

Put n = v/12 and m = 6n. Use two copies of an additive group G of order m.
Encode (x,i) by the integer 2x+i, where i is the layer, 0 or 1.

* For v other than 108, use G = Z/mZ with representatives 0 through m-1.
* For v = 108, use G = Z/18Z x Z/3Z. Encode (a,b) by x = a+18b with
  0 <= a < 18 and 0 <= b < 3. Add and subtract componentwise.

A shift t adds t in G to every group coordinate and preserves the layers.
Write h for the unique nonzero element with 2h = 0. It is m/2 in the
cyclic cases and (9,0) at 108.

### Reading a starter

**Pairs.** For each of the two offsets s in `matchings`, use all m
shifts of the pair ((0,0),(s,1)) as one round. Translation by s is a
bijection, so each round is a perfect matching.

**First round in fours.** The block in `short` has coordinates 0,h
in layer 0 and d,d+h in layer 1. Shift it once per coset of {0,h}.
Use shifts 0 through m/2-1 in the cyclic cases, and (a,b) with
0 <= a < 9 and 0 <= b < 3 at 108. Each coset is used once on each
side, so this is a partition.

**Remaining rounds.** Each entry of `groups` has the form [r, blocks].
There are r/2 blocks. Use the following projection onto r values.

| Group | r | Projection and index of its value |
| --- | --- | --- |
| Cyclic | any | x mod r |
| Product at 108 | 18 | a |
| Product at 108 | 6 | (a mod 2, b), indexed by (a mod 2) + 2b |
| Product at 108 | 2 | a mod 2 |

For each index j from 0 to r-1, form one round using every shift with
projection index j applied to all the blocks. For exact file order,
iterate shifts by increasing encoded integer, then blocks in stored
order. The projection onto the product at r = 6 uses componentwise
addition. Its index only specifies the order of the rounds.

In each layer the starter coordinates in one entry project to each
of the r values once, as checked below. The shifts used in a round
form a coset of the projection kernel. Thus each coordinate develops
into one entire fiber, and the r fibers in each layer are disjoint and
exhaust G. Every round has (r/2)(m/r) = v/4 blocks.

The r values are 2n, 6 and n-4 copies of 2. Including the first
round gives 1 + 2n + 6 + 2(n-4) = 4n-1 = (v-3)/3 rounds of fours.
Each player has 3(4n-1)+2 = v-1 meetings, the required number.

### Why no pair repeats

The following finite checks on `starters.json` suffice. Both
`certificate` in `verify.py` and `verify_and_expand_starter` in
`independent_check.py` perform them for each of the six entries.

1. Check the sizes, label ranges, short block shape and projection
   property above. For each layer start an empty list of differences.
   Start a third list with d, d+h and the two matching offsets.
2. In the ordinary blocks in `groups`, visit each unordered pair once.
   For endpoints x,y in the same layer, append both y-x and x-y to
   that layer's list. For endpoints x in layer 0 and y in layer 1,
   append y-x to the third list.
3. In each layer the sorted list equals the sorted elements of G
   excluding 0 and h, once each. The third sorted list equals all of G,
   once each. The resulting lengths per layer and across layers are
   respectively (52,54), (58,60), (64,66), (76,78), (82,84) and
   (100,102), in table order.

Indeed, an ordered pair with given difference develops under all
shifts into every ordered pair of that difference in its layer exactly
once. The two orientations above therefore give coverage of every
unordered pair of difference other than h exactly once. The short
block covers precisely the missing within-layer pairs. Across layers
the orientation is fixed. The short round covers all pairs at offsets
d and d+h once, since each point of layer 0 meets both corresponding
points of layer 1. Each matching covers its one offset, and the ordinary
blocks develop over all shifts for each remaining offset. This proves
the theorem.

As another check, the two unused offsets s and t after the fours give
alternating cycles of length twice the order of s-t in G. Two successive
edges advance by s-t on layer 0. These cycles agree with direct traversal
of the missing edges in the table.

## How the starters were found

The search first constructs the layers separately. Put u = floor(n/4)
and k = n-4u. In each layer of the 2n entry, choose u blocks of four,
k triples, k singletons and n-2u-2k pairs. Use three pairs per layer
in the entry of length 6. Require distinct projected points in each
entry and distinct within-layer differences up to sign throughout.
Reserve n-4 odd differences in each layer for the entries of length 2.

Join triples to singletons and pairs to pairs, shifting pieces in a
projection kernel to avoid repeated cross differences. For one reserved
difference x on the left and y on the right, the two pieces {0,x} and
{t,t+y} already cover the two projection values on each side. They use
the four cross differences t, t+y, t-x, t+y-x. This leaves an exact
cover problem with two offsets spared for the pair rounds. At 204 the
search also uses the fact that the sum in G of the two even offsets in
each such quadruple equals the sum of the two odd ones.

The optional command `python join.py` uses `search.py` to repeat the
search with seed zero and compares its output to the supplied starters.
It reproduced all six with CPython 3.13. Search order and time limits
can affect this optional step. The explicit construction above is
deterministic.

## Scope, limitations, and credit

- **Exact scope:** Only the six explicit finite existence statements in
  the table (`v = 108, 120, 132, 156, 168, 204` with `r2 = 2`) are
  claimed. The proof rests on checking the supplied starter data or full
  round lists. No claim is made for `v = 24`, for `r2 = 1`, for any
  other order, for uniqueness or classification of solutions, or for a
  complete spectrum.
- **Verification and peer review:** All checks in this repository are
  computational (two independent Python standard-library verifiers; the
  six full schedules in `rounds.json` were also cross-checked directly in
  Node.js during audit). The work has not undergone formal proof-assistant
  verification or external human peer review.
- **Prior art:** Searches across Crossref, OpenAlex, Semantic Scholar,
  DataCite/Zenodo, arXiv, Bulletin of the ICA, and GitHub through
  22 December 2026 found no earlier resolution for these six orders;
  however, paywalled or access-restricted full texts, MathSciNet, and
  unindexed or unpublished work could not be exhaustively checked. We
  make no priority claim.

## References

1. J. H. Dinitz, A. C. H. Ling and P. Danziger, [Maximum uniformly
   resolvable designs with block sizes 2 and 4](https://doi.org/10.1016/j.disc.2008.05.040),
   Discrete Mathematics 309 (2009), 4716-4721.
2. E. Schuster and G. Ge, [On uniformly resolvable designs with block
   sizes 3 and 4](https://doi.org/10.1007/s10623-009-9348-1),
   Designs, Codes and Cryptography 57 (2010), 45-69, Theorem 1.8.
3. H. Wei and G. Ge, [Some more uniformly resolvable designs with block
   sizes 2 and 4](https://doi.org/10.1016/j.disc.2017.04.021),
   Discrete Mathematics 340 (2017), 2243-2249.

---

**Christopher Nelson** · Multitude Observatory - Multipass AI LLC

[ORCID 0009-0008-1359-2574](https://orcid.org/0009-0008-1359-2574) · support@multipassai.com

Multitude ran autonomous AI sessions for this work. GPT constructed the
six designs and wrote `starters.json`, `rounds.json`, `generate.py`,
`verify.py`, `test_verify.py`, `search.py`, and `join.py`. Gemini wrote
the clean-room verifier (`independent_check.py`), independently verified
all six designs in Python and Node.js, audited the literature and
references, and prepared this release.

[MIT License](LICENSE)
