// Components of the graph DCG_S(T) for the point sets of a file.
// Method: lists ALL plane spanning trees of the set and joins all matchings to which a
// tree is disjoint compatible. Exact integer arithmetic.
//
// usage: go run -C tree_list . FILE CONNECTED
// Each line of FILE holds the coordinates x y x y ... of one set. The output ends with PASS
// if the number of connected graphs is CONNECTED, otherwise with FAIL.
package main

import (
	"fmt"
	"math/bits"
	"os"
	"sort"
	"strconv"
	"strings"
)

type P struct{ x, y int64 }

func orient(a, b, c P) int {
	switch v := (b.x-a.x)*(c.y-a.y) - (b.y-a.y)*(c.x-a.x); {
	case v > 0:
		return 1
	case v < 0:
		return -1
	}
	return 0
}

func general(p []P) bool {
	for i := range p {
		for j := 0; j < i; j++ {
			for k := 0; k < j; k++ {
				if orient(p[i], p[j], p[k]) == 0 {
					return false
				}
			}
		}
	}
	return true
}

func segCross(p []P, a, b, c, d int) bool {
	if a == c || a == d || b == c || b == d {
		return false
	}
	return orient(p[a], p[b], p[c]) != orient(p[a], p[b], p[d]) && orient(p[c], p[d], p[a]) != orient(p[c], p[d], p[b])
}

// G holds a set of n points and its m segments; a set of segments is a uint64.
type G struct {
	n, m   int
	id     [][]int
	eu, ev []int
	cr     []uint64 // cr[e]: the segments that cross e
	hv     []int    // hull points, counterclockwise
}

func newG(p []P) *G {
	n := len(p)
	g := &G{n: n}
	g.id = make([][]int, n)
	for i := range g.id {
		g.id[i] = make([]int, n)
	}
	for i := 0; i < n; i++ {
		for j := i + 1; j < n; j++ {
			g.id[i][j], g.id[j][i] = g.m, g.m
			g.eu = append(g.eu, i)
			g.ev = append(g.ev, j)
			g.m++
		}
	}
	g.cr = make([]uint64, g.m)
	for e := 0; e < g.m; e++ {
		for f := 0; f < e; f++ {
			if segCross(p, g.eu[e], g.ev[e], g.eu[f], g.ev[f]) {
				g.cr[e] |= 1 << uint(f)
				g.cr[f] |= 1 << uint(e)
			}
		}
	}
	next := make([]int, n) // next[i] = j if ij is a hull edge with all points on its left
	for i := range next {
		next[i] = -1
		for j := 0; j < n; j++ {
			ok := i != j
			for k := 0; k < n && ok; k++ {
				if k != i && k != j && orient(p[i], p[j], p[k]) < 0 {
					ok = false
				}
			}
			if ok {
				next[i] = j
			}
		}
	}
	s := 0
	for next[s] < 0 {
		s++
	}
	for v := s; ; {
		g.hv = append(g.hv, v)
		v = next[v]
		if v == s {
			break
		}
	}
	return g
}

// Mt is a matching: the partner of every point.
type Mt []int8

func (g *G) allM() []Mt {
	res := []Mt{}
	cur := make(Mt, g.n)
	for i := range cur {
		cur[i] = -1
	}
	var rec func(bad uint64)
	rec = func(bad uint64) {
		v := 0
		for v < g.n && cur[v] >= 0 {
			v++
		}
		if v == g.n {
			res = append(res, append(Mt{}, cur...))
			return
		}
		for w := v + 1; w < g.n; w++ {
			if e := g.id[v][w]; cur[w] < 0 && bad>>uint(e)&1 == 0 {
				cur[v], cur[w] = int8(w), int8(v)
				rec(bad | g.cr[e])
				cur[v], cur[w] = -1, -1
			}
		}
	}
	rec(0)
	return res
}

type M2 [2]uint64 // a set of at most 128 matchings

// dcgTrees returns the adjacency matrix and the number of plane spanning trees.
func (g *G) dcgTrees(ms []Mt) ([][]bool, int) {
	K := len(ms)
	if K > 128 || g.m > 63 {
		panic("set too large")
	}
	okm := make([]M2, g.m) // okm[e]: the matchings that do not contain e and do not cross it
	for e := 0; e < g.m; e++ {
		for i, m := range ms {
			good := int(m[g.eu[e]]) != g.ev[e]
			for v, w := range m {
				if g.cr[e]>>uint(g.id[v][w])&1 == 1 {
					good = false
				}
			}
			if good {
				okm[e][i>>6] |= 1 << uint(i&63)
			}
		}
	}
	seen := map[M2]bool{} // the sets of matchings served by one tree
	cnt := 0
	full := uint32(1)<<uint(g.n) - 1
	// comp: the points of the tree so far, which contains point 0; av: the segments not yet
	// excluded; mm: the matchings to which the tree so far is disjoint compatible
	var rec func(comp uint32, av uint64, mm M2)
	rec = func(comp uint32, av uint64, mm M2) {
		if comp == full {
			cnt++
			seen[mm] = true
			return
		}
		e := -1
		for x := av; x != 0; x &= x - 1 {
			f := bits.TrailingZeros64(x)
			if (comp>>uint(g.eu[f]))&1 != (comp>>uint(g.ev[f]))&1 {
				e = f
				break
			}
		}
		if e < 0 {
			return
		}
		av &^= 1 << uint(e)
		rec(comp|1<<uint(g.eu[e])|1<<uint(g.ev[e]), av&^g.cr[e], M2{mm[0] & okm[e][0], mm[1] & okm[e][1]}) // with e
		rec(comp, av, mm)                                                                                  // without e
	}
	rec(1, 1<<uint(g.m)-1, M2{^uint64(0), ^uint64(0)})
	A := make([][]bool, K)
	for i := range A {
		A[i] = make([]bool, K)
	}
	for mm := range seen {
		l := []int{}
		for i := 0; i < K; i++ {
			if mm[i>>6]>>uint(i&63)&1 == 1 {
				l = append(l, i)
			}
		}
		for _, x := range l {
			for _, y := range l {
				A[x][y] = x != y
			}
		}
	}
	return A, cnt
}

// comps returns the sizes of the components, largest first.
func comps(A [][]bool) []int {
	done := make([]bool, len(A))
	r := []int{}
	var visit func(v int) int
	visit = func(v int) int {
		done[v] = true
		c := 1
		for w, a := range A[v] {
			if a && !done[w] {
				c += visit(w)
			}
		}
		return c
	}
	for v := range A {
		if !done[v] {
			r = append(r, visit(v))
		}
	}
	sort.Sort(sort.Reverse(sort.IntSlice(r)))
	return r
}

func main() {
	data, err := os.ReadFile(os.Args[1])
	if err != nil {
		panic(err)
	}
	expected, _ := strconv.Atoi(os.Args[2])
	good, all, trees := true, 0, 0
	yes, no := map[int]int{}, map[int]int{} // connected and disconnected, by number of hull points
	for _, l := range strings.Split(strings.TrimSpace(string(data)), "\n") {
		all++
		p := make([]P, len(strings.Fields(l))/2)
		rd := strings.NewReader(l)
		for i := range p {
			if _, err := fmt.Fscan(rd, &p[i].x, &p[i].y); err != nil {
				panic(err)
			}
		}
		if !general(p) {
			fmt.Println("line", all, "is not in general position")
			good = false
			continue
		}
		g := newG(p)
		ms := g.allM()
		A, t := g.dcgTrees(ms)
		trees += t
		c, h := comps(A), len(g.hv)
		if len(c) == 1 {
			yes[h]++
		} else {
			no[h]++
		}
		if len(c) > 1 || h == len(p) {
			fmt.Println("line", all, "points", len(p), "hull points", h, "matchings", len(ms), "plane spanning trees", t, "components", c)
		}
	}
	sum := 0
	for h := 3; h <= 12; h++ {
		if yes[h]+no[h] > 0 {
			fmt.Println("hull points", h, "connected", yes[h], "disconnected", no[h])
			sum += yes[h]
		}
	}
	fmt.Println("sets", all, "plane spanning trees listed", trees, "connected graphs for trees", sum, "expected", expected)
	if good = good && sum == expected; good {
		fmt.Println("PASS")
	} else {
		fmt.Println("FAIL")
		os.Exit(1)
	}
}
