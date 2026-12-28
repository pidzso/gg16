# Lean 4 formalization: disjoint compatibility graphs of plane perfect matchings

Four Lean 4 files, `SmallSets.lean`, `CutCriterion.lean`, `DoubleCircle.lean` and `Counting.lean`; each imports Mathlib only and compiles on its own. They contain no `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`, `extern` or `opaque`, and each `#print axioms` line lists no axiom other than `propext`, `Classical.choice` and `Quot.sound`. No theorem of the first three files has a hypothesis that stands for an unproved step; for `Counting.lean` see its section. All names are in the namespace `GG16`.

This README is ASCII: `!=`, `<=`, `in`, `and`, `or`, `not`, `exists`, `forall`, `R` stand for the logical symbols and the real numbers.

## The definitions, clause by clause

The definitions that a file uses are repeated in it word for word.

- Point set: `P : V -> R x R`, a map from a set of labels `V` (here `Fin n` or `Fin (2 * n)`) to the plane. A segment, a matching, a tree or a path is given on the labels, as a `SimpleGraph V`; all vertices of `V` belong to the graph, so "spanning" is built in.
- Crossing: `orient a b c` is twice the signed area of the triangle a, b, c. `Cross a b c d` says that the line ab strictly separates c and d and the line cd strictly separates a and b. `cross_iff_openSegment` proves that, when no three of the four points are on a line, this is the same as "the segments ab and cd have a common point other than their ends". Segments with a common end do not cross. `crossing P` is this relation on the labels.
- Plane: `Plane X G` says that no two edges of `G` cross, where `X` is the crossing relation, `crossing P` for a point set.
- Matching: `IsPM M` says that every vertex has exactly one neighbour in `M`. `Matching X` is the type of the plane perfect matchings.
- Disjoint compatible: `DisjComp X H M` says that `H` and `M` have no common edge and no edge of `H` crosses an edge of `M`.
- Families: a plane spanning tree is a graph with Mathlib's `SimpleGraph.IsTree` that is plane; a plane spanning path is a plane graph with `IsSpanningPath`, which says that the graph is isomorphic to Mathlib's `pathGraph m` for some m.
- DCG: `DCG X F` is the graph whose vertices are the plane perfect matchings; two different ones are adjacent when some plane graph of the family `F` is disjoint compatible to both. "Connected" is Mathlib's `SimpleGraph.Connected`, distance is `SimpleGraph.edist`, which is infinite between different components.
- Convex position: `ConvexPolygon P` says that `P 0, ..., P (n-1)` are the vertices of a convex polygon in counterclockwise order: every triple i < j < k is counterclockwise. Every set in convex position has such a numbering, and the graph does not depend on the numbering; this remark is not formalized.
- Double circle: `IsDoubleCircle n P` for 2n points in counterclockwise order. The label 2j is the hull point p_j and the label 2j+1 the inner point q_j, indices mod n. Clauses: n >= 3; the hull points are the vertices of a convex polygon in this order; every inner point is strictly inside this polygon; all points other than p_j, q_j, p_(j+1) are strictly to the left of the directed lines p_j q_j and q_j p_(j+1), which is their inner side. Every double circle has such a numbering (in the counterclockwise direction), and the graph does not depend on the numbering; this remark is not formalized.
- Label model: `labelX n` is the relation on the labels 0, ..., 2n-1 by which two pairs cross iff neither is a hull edge (`HullEdge`: cyclically consecutive even labels) and their ends interleave.
- Allowed graph (`CutCriterion.lean`): `allowedGraph X M` has the pairs that are not in M and cross no edge of M.

## SmallSets.lean

| Lean name | Paper | Meaning |
|---|---|---|
| `cross_iff_openSegment` | none | `Cross` is the crossing of segments, see above. |
| `pts_generalPosition` | Figure 2 | No three of the six points (0,0), (12,0), (6,12), (5,1), (8,5), (3,5) are on a line. |
| `sixPoint_card` | Figure 2 | These points have exactly 11 plane perfect matchings. |
| `sixPoint_path_connected` | Figure 2; Theorem C for one set of 6 points | For these points the graph of the plane spanning paths is connected. |
| `convex6_isolated` | Theorem A, convex position, 2n = 6 | In a convex hexagon no two different plane perfect matchings have a common disjoint compatible plane spanning tree. |
| `convex6_disconnected` | Theorem A, convex position, 2n = 6 | The graph of the plane spanning trees of a convex hexagon is not connected. |
| `convex8_components` | Theorem A, convex position, 2n = 8 | The graph of the plane spanning trees of a convex octagon has exactly three components, with 8, 3 and 3 matchings. |
| `convex8_disconnected` | Theorem A, convex position, 2n = 8 | It is not connected. |
| `convex10_connected` | Theorem A, convex position, 2n = 10 | The graph of the plane spanning trees of a convex 10-gon is connected. |
| `convex6_card`, `convex8_card`, `convex10_card` | none | A convex 6-gon, 8-gon and 10-gon have 5, 14 and 42 plane perfect matchings. |
| `convexPolygon_parabola` | none | The points (i, i^2) are a convex polygon, for every n; so the hypothesis of the convex theorems can be satisfied. |

The theorems on convex polygons hold for all real coordinates. Method: the crossing relation is replaced by a Boolean function of the labels (`crossing_convex`: ends interleave; `crossing_pts`: integer coordinates). The list of all matchings is proved complete (`pms_complete`). A connected graph is certified by a list of matchings, each joined to an earlier one by an explicit tree or path. "No common tree" is certified for each pair by an exhaustive search over the plane subgraphs of the allowed segments, which ends as soon as the segments left do not connect the points. All certificates are checked with `decide +kernel`.

## CutCriterion.lean

| Lean name | Paper | Meaning |
|---|---|---|
| `no_spanning_path_of_cut` | Lemma 6.1 | A finite simple graph with vertex sets K0, I0, I_j, K_j (j = 1..b), where I0 and the I_j are pairwise disjoint and disjoint from K0 and all K_j, and the I_j are not empty. If all neighbours of I0 are in K0, all neighbours of I_j in K0 u K_j, and 2\|I0\| - 2\|K0\| + sum_j (\|I_j\| - \|K_j\| + 1) >= 3, the graph has no Hamiltonian path (Mathlib's `Walk.IsHamiltonian`). |
| `three_caps_no_spanning_path` | Lemma 6.1, as used in Lemma 6.2 | The case of three blocks {x_j, y_j} with all neighbours in {a_j, b_j}: the x_j, y_j are six different vertices, none of them an a_i or b_i. |
| `isolated_of_cut` | Theorem D(a), step | If the allowed graph of a plane perfect matching M satisfies the criterion, M is an isolated vertex of the graph of the plane spanning paths. |

## DoubleCircle.lean

| Lean name | Paper | Meaning |
|---|---|---|
| `doubleCircle_edist_ge_three` | Proposition 8.7, on the word W | In the label model, for 2k <= n and either n = 2k, k >= 9 or k >= 11, the two explicit matchings U and V with k blocks have distance at least 3 in the graph of the plane spanning paths. |
| `doubleCircle_dist_ge_three` | Proposition 8.7, on the word W | In the label model, for n = 18, n = 20 and every n >= 22 there are two matchings at distance at least 3. |
| `crossing_doubleCircle` | Lemma 5.1 | For every double circle in the plane the crossing relation is that of the label model. |
| `doubleCircle_plane_dist_ge_three` | Proposition 8.7; Theorem C, last part | For n = 18, n = 20 and every n >= 22, every double circle on 2n points in the plane has two matchings at distance at least 3. |
| `exists_doubleCircle` | none | For every n >= 3 there is a double circle on 2n points, given by explicit coordinates (`model`). |
| `fig2_isDoubleCircle` | Figure 2, caption | The six points of Figure 2, in the order p_0, q_0, p_1, q_1, p_2, q_2, that is (0,0), (5,1), (12,0), (8,5), (6,12), (3,5), are a double circle with n = 3. `SmallSets.lean` numbers the same points in the order of the caption; the two files are not linked. |

"Distance at least 3" allows an infinite distance; that the graph is connected is not formalized.

## Counting.lean

Counting steps of three proofs. The geometry of these proofs is not formalized; each theorem says in its hypotheses what it takes from it.

| Lean name | Paper | Meaning |
|---|---|---|
| `three_far_indices` | Theorem D(a), proof | Among at least nine numbers f with f + 4 <= h there are a, b, c with a + 4 <= b, b + 4 <= c and c + 4 <= a + h. |
| `cap_indices` | Theorem D(a), proof: the indices f_1, f_5, f_9 | Let h >= 12 and h >= 3i + 9, and let `bad` be a set of at most 3i indices; if i = 0, or if h-3, h-2, h-1 are in `bad`, there are three indices below h outside `bad` with pairwise cyclic distance at least 4. The paper takes the first, fifth and ninth of the smallest nine; the theorem takes the smallest, a middle one and the largest. That `bad` (the indices a for which R_a contains an interior point) has at most 3i elements and can be numbered in this way is the geometric part, which is a hypothesis here. |
| `sigmaPts_closed`, `sigmaPts_le` | Theorem B(b), proof | For s_0 = 2, s_i = a s_(i-1) + (a-1) 2 a^(i-1): a s_d = 2 a^(d+1) + 2 d (a-1) a^d, and for a = d+1: s_d <= (2d+2)(d+1)^d. |
| `razen_size_le` | Theorem B(b), proof | s_d + 2 k_d + k_d + 1 <= (2d+8)(d+1)^d + 1 with k_d = 2 (d+1)^d. |
| `diameter_recursion` | Theorem B(a), proof | If delta(n) <= D for 5 <= n <= 9 and delta(n) <= 2(D+6) + max(delta(ceil(n/2)), delta(floor(n/2))) for n >= 10, then delta(n) <= (2D+12) ceil(log_2 n) + D for n >= 5 (`Nat.clog 2 n` is ceil(log_2 n)). That the diameters satisfy the two hypotheses is the content of Lemmas 4.1 to 4.4, which are not formalized. |

## Hypotheses that stand for unformalized steps

None in `SmallSets.lean`, `CutCriterion.lean` and `DoubleCircle.lean`. The theorems of `Counting.lean` are counting statements, and what the paper's proofs get from geometry enters as named hypotheses: `hbad` and `hlast` in `cap_indices`, `hbase` and `hstep` in `diameter_recursion`.

## Not formalized

- Theorem A for sets that are not in convex position, and for convex position with 2n >= 12.
- The connectivity in Theorem C for double circles in general: only one set of 6 points is treated. That these six points are a double circle in the sense of `IsDoubleCircle` is not stated.
- Theorem D(a): that hull points with few points nearby give three blocks of the criterion (the geometric part, h >= max(12, 3i + 9)).
- Theorem B apart from the two counting steps in `Counting.lean`, the statements on the diameter in Theorem C other than Proposition 8.7, Theorem D(b), Theorem E and Proposition 9.1.

## How to check

Versions: Lean 4.36.0 (`leanprover/lean4:v4.36.0`), Mathlib at commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. In a Lake project that depends on that Mathlib, copy this folder to `R/gg16` and run from the project root

- `lake env lean R/gg16/SmallSets.lean` (16 lines),
- `lake env lean R/gg16/CutCriterion.lean` (3 lines),
- `lake env lean R/gg16/DoubleCircle.lean` (6 lines),
- `lake env lean R/gg16/Counting.lean` (6 lines).

The expected output is one line for each `#print axioms` command, of the form `'GG16.<name>' depends on axioms: [propext, Classical.choice, Quot.sound]` (in `Counting.lean` three lines list fewer axioms), with no error and no warning; the exit status is 0. Run time: 2 to 3 minutes per file with 2 threads; several GB of memory are needed.

Programs (Python 3, standard library only, exact arithmetic, a few seconds each):

- `python gen/gen_small.py SmallSets.lean check` computes the matchings and certificates again and compares them with the block between the markers BEGIN DATA and END DATA of `SmallSets.lean`; without `check` it writes this block. The rest of the three files is written by hand.
- `python gen/check_model.py` tests, without Lean, the clauses of the double circle and the crossing rule of the label model on the points of `model` for n = 3, ..., 9, and that U and V are plane perfect matchings of the label model for n = 18, ..., 30.
- `python gen/mutate.py NAME IN.lean OUT.lean` writes a changed copy that must fail to compile. `small` (for `SmallSets.lean`): one of the six points is moved, one tree edge of the 10-gon and one matching edge of the octagon are changed; the count and the connectedness for the six points, the theorems on the octagon and `convex10_connected` lose their proofs. `cut` (for `CutCriterion.lean`): the bound 3 is replaced by 2; the lemma `count_core` fails, so the three theorems lose their proofs. `circle` (for `DoubleCircle.lean`): k >= 9 is replaced by k >= 8 and the last inner point of `model` is moved away from its side; the theorems on the distance and `exists_doubleCircle` lose their proofs.
