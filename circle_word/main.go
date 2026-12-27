// Diameter of the graph DCG_S(P) (plane spanning paths) for the double circle on 2n points,
// from the cyclic word W = p0 q0 p1 q1 ... alone, without coordinates (Lemma 5.1): the
// letters are numbered 0, ..., 2n-1, the hull points are the even numbers, and two segments
// cross if and only if their ends alternate and neither is a hull edge.
// Method: a matching S ("hub") shows for every two of its neighbours that their distance is
// at most 2. All matchings are taken as hubs, one after the other, those without sides
// first, until no pair of matchings is left; so a pair that is left at the end has distance
// at least 3. A nonadjacent pair shows that the diameter is not 1.
//
// usage: go run -C circle_word . [convex] n1 n2 ...    (n at most 8)
// With "convex" the hull edges cross like all other segments, which gives 2n points in
// convex position. The last line of the output is PASS if every diameter is 2, else FAIL.
package main

import (
	"fmt"
	"math/bits"
	"math/rand"
	"os"
	"strconv"
)

type B [2]uint64 // a set of segments

func (b *B) set(i int)      { b[i>>6] |= 1 << (i & 63) }
func (b *B) has(i int) bool { return b[i>>6]>>(i&63)&1 == 1 }
func (b *B) or(c *B) {
	for i := range b {
		b[i] |= c[i]
	}
}

var N int            // number of letters, 2n
var convex bool      // the control
var id [16][16]int   // number of a segment
var cr []B           // cr[e] = segments that cross e
var all [][][2]int   // all matchings
var adj [16]uint64   // points allowed next to a point
var path []int       // the path so far
const limit = 100000 // most steps of a search from one starting point
var nodes, cuts int  // steps of the search; number of searches stopped at the limit

func hull(a, b int) bool {
	d := (a - b + N) % N
	return !convex && a%2 == 0 && b%2 == 0 && (d == 2 || d == N-2)
}
func side(a, b int) bool { d := (a - b + N) % N; return d == 1 || d == N-1 }
func cross(e, f [2]int) bool {
	if hull(e[0], e[1]) || hull(f[0], f[1]) || e[0] == f[0] || e[0] == f[1] || e[1] == f[0] || e[1] == f[1] {
		return false
	}
	return (e[0] < f[0] && f[0] < e[1]) != (e[0] < f[1] && f[1] < e[1])
}

func setup(n int) {
	N = 2 * n
	var pr [][2]int
	for a := 0; a < N; a++ {
		for b := a + 1; b < N; b++ {
			id[a][b], id[b][a] = len(pr), len(pr)
			pr = append(pr, [2]int{a, b})
		}
	}
	cr = make([]B, len(pr))
	for i, e := range pr {
		for j, f := range pr {
			if cross(e, f) {
				cr[i].set(j)
			}
		}
	}
	all = nil
	cuts = 0
	rec(0, nil)
}

// rec lists all matchings.
func rec(used uint64, M [][2]int) {
	a := bits.TrailingZeros64(^used)
	if a >= N {
		all = append(all, append([][2]int{}, M...))
		return
	}
	for b := a + 1; b < N; b++ {
		if used>>uint(b)&1 == 1 {
			continue
		}
		ok := true
		for _, f := range M {
			if cross([2]int{a, b}, f) {
				ok = false
				break
			}
		}
		if ok {
			rec(used|1<<uint(a)|1<<uint(b), append(M, [2]int{a, b}))
		}
	}
}

// dfs extends the path, which ends in v, through all points of left.
func dfs(v int, left uint64, blocked B) bool {
	if left == 0 {
		return true
	}
	nodes++
	if nodes > limit {
		return false
	}
	// every point left needs two open neighbours, except one, which may have only one
	ones := 0
	for l := left; l != 0; l &= l - 1 {
		w := bits.TrailingZeros64(l)
		c := 0
		for a := adj[w] & (left | 1<<uint(v)); a != 0 && c < 2; a &= a - 1 {
			if !blocked.has(id[w][bits.TrailingZeros64(a)]) {
				c++
			}
		}
		if c == 0 {
			return false
		}
		if c == 1 {
			ones++
		}
	}
	if ones > 1 {
		return false
	}
	for a := adj[v] & left; a != 0; a &= a - 1 {
		w := bits.TrailingZeros64(a)
		e := id[v][w]
		if blocked.has(e) {
			continue
		}
		nb := blocked
		nb.or(&cr[e])
		path = append(path, w)
		if dfs(w, left&^(1<<uint(w)), nb) {
			return true
		}
		path = path[:len(path)-1]
	}
	return false
}

// common: is there a plane spanning path disjoint compatible to both matchings?
func common(M, K [][2]int) bool {
	var bl B
	for _, X := range [][][2]int{M, K} {
		for _, e := range X {
			i := id[e[0]][e[1]]
			bl.set(i)
			bl.or(&cr[i])
		}
	}
	for v := 0; v < N; v++ {
		adj[v] = 0
		for w := 0; w < N; w++ {
			if w != v && !bl.has(id[v][w]) {
				adj[v] |= 1 << uint(w)
			}
		}
		if adj[v] == 0 {
			return false
		}
	}
	for v := 0; v < N; v++ {
		path = []int{v}
		nodes = 0
		if dfs(v, (1<<uint(N)-1)&^(1<<uint(v)), B{}) {
			verify(M, K)
			return true
		}
		if nodes > limit {
			cuts++
		}
	}
	return false
}

// verify tests the path found: all letters once, no crossing in the path or with a matching,
// no common segment.
func verify(M, K [][2]int) {
	var seen uint64
	var es [][2]int
	for i, v := range path {
		seen |= 1 << uint(v)
		if i > 0 {
			es = append(es, [2]int{min(v, path[i-1]), max(v, path[i-1])})
		}
	}
	ok := len(path) == N && seen == 1<<uint(N)-1
	for i, e := range es {
		for _, f := range es[:i] {
			ok = ok && !cross(e, f)
		}
		for _, X := range [][][2]int{M, K} {
			for _, f := range X {
				ok = ok && e != f && !cross(e, f)
			}
		}
	}
	if !ok {
		panic("path rejected")
	}
}

func main() {
	args := os.Args[1:]
	if args[0] == "convex" {
		convex = true
		args = args[1:]
	}
	good := true
	for _, a := range args {
		n, _ := strconv.Atoi(a)
		if n < 3 || n > 8 {
			panic("n must be between 3 and 8")
		}
		setup(n)

		// order of the hubs: matchings without sides p_j q_j, q_j p_(j+1), then the others
		var hubs, others [][][2]int
		for _, M := range all {
			s := 0
			for _, e := range M {
				if side(e[0], e[1]) {
					s++
				}
			}
			if s == 0 || s == n {
				hubs = append(hubs, M)
			} else {
				others = append(others, M)
			}
		}
		r := rand.New(rand.NewSource(1))
		r.Shuffle(len(hubs), func(i, j int) { hubs[i], hubs[j] = hubs[j], hubs[i] })
		r.Shuffle(len(others), func(i, j int) { others[i], others[j] = others[j], others[i] })
		hubs = append(hubs, others...)

		// open: the pairs for which no common neighbour is known yet
		open := make([][2]int, 0, len(all)*(len(all)-1)/2)
		for i := range all {
			for j := 0; j < i; j++ {
				open = append(open, [2]int{i, j})
			}
		}
		used := 0
		for _, S := range hubs {
			if len(open) == 0 {
				break
			}
			used++
			state := make([]int8, len(all)) // 0 not known, 1 neighbour of S, 2 not
			near := func(i int) bool {
				if state[i] == 0 {
					state[i] = 2
					if common(all[i], S) {
						state[i] = 1
					}
				}
				return state[i] == 1
			}
			k := 0
			for _, p := range open {
				if !(near(p[0]) && near(p[1])) {
					open[k] = p
					k++
				}
			}
			open = open[:k]
		}
		hubcuts := cuts

		// a pair that is not adjacent
		cuts = 0
		pair := "none"
	search:
		for i := range all {
			for j := 0; j < i; j++ {
				if !common(all[i], all[j]) && cuts == 0 {
					pair = fmt.Sprint(all[i], " ", all[j])
					break search
				}
				cuts = 0
			}
		}

		fmt.Printf("n = %d: %d matchings, hubs used %d, pairs at distance at least 3: %d, searches cut %d\n", n, len(all), used, len(open), hubcuts)
		fmt.Println("  nonadjacent pair:", pair)
		if len(open) == 0 && pair != "none" {
			fmt.Printf("  diameter %d\n", 2)
		} else {
			good = false
			fmt.Println("  the diameter is not 2")
		}
	}
	if !good {
		fmt.Println("FAIL")
		os.Exit(1)
	}
	fmt.Println("PASS")
}
