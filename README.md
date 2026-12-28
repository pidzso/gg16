# Supplementary programs for "Connectivity and diameter of the disjoint compatibility graphs of plane perfect matchings"

This folder belongs to the paper `gg16.tex`, `gg16.pdf`. Let S be a set of 2n points in the plane, no three on a line. The vertices of the graph DCG_S(H) are the plane perfect matchings of S, and two of them are adjacent if some member of the family H of plane graphs on S shares no edge with and crosses no edge of either. The families are T (spanning trees), C (spanning caterpillars), C3 (one-legged spanning caterpillars, with at most one leg at each spine vertex for a suitable spine, that is, caterpillars with all degrees at most 3) and P (spanning paths). The paper proves: for 2n >= 6, DCG_S(T) is disconnected if and only if S is in convex position and 2n is 6 or 8 (Theorem A); its diameter is O(log n) for 2n >= 10, and for suitable S at least (1/2 - o(1)) ln n / ln ln n (Theorem B); for every double circle DCG_S(P) is connected with diameter at most 6, the diameter is 2 for 3 <= n <= 8, and it is at least 3 for n = 18, n = 20 and every n >= 22 (Theorem C); DCG_S(P) has an isolated vertex if S has h hull points, i interior points and h >= max(12, 3i+9), and with probability tending to 1 for random points in a convex body with a C^2 boundary arc of positive curvature (Theorem D); DCG_S(C3), DCG_S(C) and DCG_S(T) are connected if S has exactly one interior point and 2n >= 6, or is a generalized double circle with 2n >= 10 (Theorem E). Proposition 9.1 says for which sets of 6 and 8 points the graphs are connected. The proofs are by hand except for these finite parts, which the programs here compute: Theorem A for 6, 8 and 10 points in convex position, the diameter in Theorem C for 3 <= n <= 8, Theorem E for 10 points in convex position, and Proposition 9.1. There is no program for the other statements.

Requirements: Go 1.27 or later, standard library only (the runs below used Go 1.27.5); Python 3, standard library only, for the scripts in `lean/gen` (3.14.11). Run every command from this folder; `go run -C folder .` compiles and runs the program in that folder, and the paths after the dot are relative to it. The programs use at most 2 threads (the runs below had `GOMAXPROCS=2`); `circle_word` with n = 8 needs about 850 MB of memory. The last argument of a command on point sets is the expected number of connected graphs. `PASS` and `FAIL` depend only on this number, on general position and, in `caterpillar_walk` and `path_search`, on the number of order types; the component sizes and the numbers by hull points are printed and must be compared with the expected output of the row. The last line of the output of a Go program is `PASS` (exit status 0) or `FAIL` (exit status 1; `go run` adds the line `exit status 1`). A command passes if its output has the expected text. The commands marked "control" must end with `FAIL`.

Every statement of Section 9 has two programs that share no code. How their methods differ is said below each table.

## Theorem A: trees, points in convex position

All sets of 2n points in convex position have the same crossings, so one set for each n is enough; `point_sets/convex.txt` has the points (i, i^2), i = 0, ..., 2n-1, for 2n = 6, 8, 10.

| Statement | What is checked | Command | Expected output | Run time |
|---|---|---|---|---|
| Theorem A for 6, 8, 10 points in convex position; Section 9, "Convex position" | components of DCG_S(T) | `go run -C tree_search . ../point_sets/convex.txt 1` | `5 matchings, components [1 1 1 1 1]`; `14 matchings, components [3 8 3]`; `42 matchings, components [42]`; `PASS` | 2 s |
| the same | second program | `go run -C tree_list . ../point_sets/convex.txt 1` | `matchings 5 plane spanning trees 273 components [1 1 1 1 1]`; `matchings 14 plane spanning trees 7752 components [8 3 3]`; `matchings 42 plane spanning trees 246675 components [42]`; `PASS` | 7 s |
| control: three points on a line | the same file with one coordinate changed (first set, third point (2,4) to (2,2)) | `go run -C tree_search . ../point_sets/control_line.txt 1` | `set 1: three points on a line`, then `FAIL` | 1 s |
| the same control | second program | `go run -C tree_list . ../point_sets/control_line.txt 1` | `line 1 is not in general position`, then `FAIL` | 1 s |

`tree_search` looks for a common tree for every pair of matchings, by an exhaustive search among the segments that both allow. `tree_list` lists all plane spanning trees and joins all matchings to which a tree is disjoint compatible.

## Theorem C: diameter for double circles with 3 <= n <= 8

| Statement | What is checked | Command | Expected output | Run time |
|---|---|---|---|---|
| Theorem C, diameter 2 for n = 3, ..., 7 (n = 5 also in the proof of Theorem 8.6); Section 9, "Double circles" | number of matchings and diameter of DCG_S(P), from coordinates | `go run -C circle_points . 3 4 5 6 7` | `matchings 11`, `38`, `137`, `520`, `2039`, each time `connected, diameter 2`; `PASS` | 7 s |
| the same, n = 8 | the same | `go run -C circle_points . 8` | `n 8 matchings 8202 ... connected, diameter 2`; `PASS` | 122 s |
| the same, n = 3, ..., 7 | second program, from the word W | `go run -C circle_word . 3 4 5 6 7` | `11 matchings`, `38`, `137`, `520`, `2039`, each time `pairs at distance at least 3: 0, searches cut 0`, a nonadjacent pair and `diameter 2`; `PASS` | 3 s |
| the same, n = 8 | second program | `go run -C circle_word . 8` | `n = 8: 8202 matchings, ... pairs at distance at least 3: 0, searches cut 0`, `diameter 2`; `PASS` | 28 s |
| control: convex position instead of a double circle | 10 points; the points q_j are moved outwards | `go run -C circle_points . convex 5` | `matchings 42 ... DISCONNECTED`, then `FAIL` | 1 s |
| the same control | second program; the hull edges cross like all other segments | `go run -C circle_word . convex 5` | `pairs at distance at least 3: 826` (infinite distance included), then `FAIL` | 1 s |

`circle_points` builds integer coordinates, tests that they form a double circle, searches for a common path for all pairs of matchings up to the 2n symmetries of the crossings, and finds the distances by breadth-first search. `circle_word` uses only the cyclic word W = p_0 q_0 p_1 q_1 ... and the crossing rule of Lemma 5.1; it takes one matching after the other and strikes out all pairs of its neighbours, until every pair has a common neighbour or is adjacent. A search for a path stops after 100000 steps from one starting point and then counts as "no path"; the number of such searches is printed as `searches cut` and is 0 in all runs. This can only leave more pairs open, and the nonadjacent pair is taken from a complete search.

## Theorem E: caterpillars, 10 points in convex position

| Statement | What is checked | Command | Expected output | Run time |
|---|---|---|---|---|
| Theorem E for 10 points in convex position; Section 9, "Convex position" | components of DCG_S(C) and DCG_S(C3) for 6, 8, 10 points | `go run -C caterpillar_walk . ../point_sets/convex.txt 1` | `convex position, 10 points: 42 matchings, components C [42], C3 [42]`; `PASS` | 1 s |
| the same | second program | `go run -C caterpillar_spine . ../point_sets/convex.txt 1` | `set 3, one-legged: n = 10, hull 10, matchings 42, components [42]`, the same line for `caterpillars`; `PASS` | 1 s |
| control: three points on a line | as for Theorem A | `go run -C caterpillar_walk . ../point_sets/control_line.txt 1` | `sets with three points on a line: 1`, then `FAIL` | 2 s |
| the same control | second program | `go run -C caterpillar_spine . ../point_sets/control_line.txt 1` | `set 1 is not in general position`, then `FAIL` | 1 s |

Both programs search for a common caterpillar for pairs of matchings. `caterpillar_walk` treats every pair; it walks along the spine and chooses at each spine vertex the legs and the next vertex. `caterpillar_spine` treats the pairs that are not yet in one component; it first chooses the whole spine as a plane path and then hangs the points left over on it.

## Proposition 9.1: the order types of 6 and 8 points

`point_sets/types6.txt` and `point_sets/types8.txt` have one set for each of the 16 order types of 6 points and the 3315 order types of 8 points, no three points on a line; mirror images count as the same type. That there are no more types is cited in the paper; `caterpillar_walk` and `path_search` check that the sets are pairwise of different types. In the control file one set with three hull points is replaced by a mirror image of the convex hexagon of the list, with its points in another order.

| Statement | What is checked | Command | Expected output | Run time |
|---|---|---|---|---|
| Proposition 9.1, trees, 6 points | components of DCG_S(T) by number of hull points | `go run -C tree_search . ../point_sets/types6.txt 15` | 3, 4, 5, 6 hull points: 6, 6, 3, 1 sets, connected 6, 6, 3, 0; `PASS` | 1 s |
| the same | second program | `go run -C tree_list . ../point_sets/types6.txt 15` | the same numbers; `PASS` | 1 s |
| Proposition 9.1, trees, 8 points | the same | `go run -C tree_search . ../point_sets/types8.txt 3314` | 3, ..., 8 hull points: 1178, 1468, 570, 90, 8, 1 sets, connected all but the last; `PASS` | 8 s |
| the same | second program | `go run -C tree_list . ../point_sets/types8.txt 3314` | the same numbers; `PASS` | 75 s |
| Proposition 9.1, caterpillars and one-legged caterpillars, 6 points; Section 9: 16 order types | components of DCG_S(C), DCG_S(C3); different order types | `go run -C caterpillar_walk . ../point_sets/types6.txt 15` | `sets in general position: 16, different order types: 16`; the numbers of the first row for C and C3; `PASS` | 1 s |
| the same, without the order types | second program | `go run -C caterpillar_spine . ../point_sets/types6.txt 15` | the same numbers; `PASS` | 1 s |
| Proposition 9.1, caterpillars and one-legged caterpillars, 8 points; Section 9: 3315 order types | the same | `go run -C caterpillar_walk . ../point_sets/types8.txt 3314` | `sets in general position: 3315, different order types: 3315`; the numbers for trees and 8 points for C and C3; `PASS` | 34 s |
| the same, without the order types | second program | `go run -C caterpillar_spine . ../point_sets/types8.txt 3314` | the same numbers; `PASS` | 4 s |
| Proposition 9.1, paths, 6 points; Section 9: 16 order types | components of DCG_S(P); different order types | `go run -C path_search . ../point_sets/types6.txt 9` | `different order types: 16`; h = 3, 4, 5, 6: 6, 3, 0, 0 connected of 6, 6, 3, 1; `PASS` | 1 s |
| the same, without the order types | second program | `go run -C path_list . ../point_sets/types6.txt 6 9` | the same numbers; `PASS` | 1 s |
| Proposition 9.1, paths, 8 points; Section 9: 3315 order types | the same | `go run -C path_search . ../point_sets/types8.txt 3306` | `different order types: 3315`; h = 3, ..., 8: 1178, 1468, 570, 90, 0, 0 connected of 1178, 1468, 570, 90, 8, 1; `PASS` | 38 s |
| the same, without the order types | second program | `go run -C path_list . ../point_sets/types8.txt 8 3306` | the same numbers; `PASS` | 5 s |
| control: a set repeated | trees, one convex hexagon too many | `go run -C tree_search . ../point_sets/control_repeated6.txt 15` | `connected 14, expected 15`, then `FAIL` | 2 s |
| the same control | trees, second program | `go run -C tree_list . ../point_sets/control_repeated6.txt 15` | `connected graphs for trees 14 expected 15`, then `FAIL` | 1 s |
| the same control | caterpillars; order types | `go run -C caterpillar_walk . ../point_sets/control_repeated6.txt 15` | `sets in general position: 16, different order types: 15`, `C 14, C3 14, expected 15`, then `FAIL` | 1 s |
| the same control | caterpillars, second program | `go run -C caterpillar_spine . ../point_sets/control_repeated6.txt 15` | `connected 14 of 16, expected 15` twice, then `FAIL` | 1 s |
| the same control | paths; order types | `go run -C path_search . ../point_sets/control_repeated6.txt 9` | `different order types: 15`, `connected: 8  expected: 9`, then `FAIL` | 1 s |
| the same control | paths, second program | `go run -C path_list . ../point_sets/control_repeated6.txt 6 9` | `connected sets 8 expected 9`, then `FAIL` | 1 s |

`path_search` looks for a common path for every pair of matchings. `path_list` lists all 360 or 20160 spanning paths of 6 or 8 points once, keeps for each set the plane ones and joins all matchings to which such a path is disjoint compatible. The two programs also count the disconnected graphs that have an isolated vertex.

## Folders and files

- `gg16.tex`, `gg16.pdf`: the paper.
- `tree_search`, `tree_list`, `caterpillar_walk`, `caterpillar_spine`, `path_search`, `path_list`, `circle_points`, `circle_word`: the Go programs, each `main.go` with `go.mod`.
- `point_sets`: `convex.txt`, `types6.txt`, `types8.txt` and the inputs of the controls, `control_line.txt` and `control_repeated6.txt`. Each line is one set, `x y x y ...`.
- `lean`: the Lean files, see below.

## Lean formalization

The folder `lean` holds the Lean 4 formalization described in the paragraph "Formalization" of Section 9: `SmallSets.lean` (Theorem A for 6, 8 and 10 points in convex position, with real coordinates; the 11 matchings of the six points of Figure 2, and that their graph DCG_S(P) is connected), `CutCriterion.lean` (Lemma 6.1 and the isolated vertex it gives), `DoubleCircle.lean` (Lemma 5.1 and Proposition 8.7 for every double circle in the plane; the six points of Figure 2 are a double circle) and `Counting.lean` (counting steps in the proofs of Theorems B and D(a)). `lean/README.md` explains the definitions, lists every theorem with its statement in the paper, says what is not formalized and how to check the files, and describes the scripts in `lean/gen`: one writes the data of `SmallSets.lean`, one tests the double circle model, one makes changed copies that must fail to compile.

| Statement | What is checked | Command | Expected output | Run time |
|---|---|---|---|---|
| Figure 2 | the four paths of the figure, the matchings each one serves, and that all 11 matchings are reached; the data of `SmallSets.lean` | `python lean/gen/gen_small.py lean/SmallSets.lean check` | `six points: matchings 11 reached 11`; `data block equal: True` | 2 s |
| Lemma 5.1 and the matchings U, V of Proposition 8.7, on the points of the Lean model | the clauses of the double circle and the crossing rule for n = 3, ..., 9; U and V are plane perfect matchings for n = 18, ..., 30 | `python lean/gen/check_model.py` | `n = 3 double circle: yes; pairs of segments compared: 45`, ..., `n = 9 double circle: yes; pairs of segments compared: 9180`; `U and V are plane perfect matchings for n = 18, ..., 30` | 2 s |
| control: changed data | the same for a changed copy, written to the new file `changed.lean` | `python lean/gen/mutate.py small lean/SmallSets.lean changed.lean`, then `python lean/gen/gen_small.py changed.lean check` | `data block equal: False` | 2 s |

## Exact arithmetic

All programs compute with integers (Go: 64 bits; the coordinates are below 2^21 in absolute value, so the products are below 2^44), the script `lean/gen/check_model.py` also with fractions. No floating-point number is used. `circle_word` takes the matchings in a random order from a generator with a fixed seed; the order decides only how many of them are needed.

## License

The programs and the Lean files are under the MIT license (`LICENSE`). The paper is not covered by it.
