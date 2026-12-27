// Components of DCG_S(C) (plane spanning caterpillars) and DCG_S(C3) (one-legged ones),
// and the number of different order types in the file.
// Method: for every pair of matchings an exhaustive search for a common caterpillar that
// walks along the spine and chooses at each spine vertex its legs and the next vertex.
// Every caterpillar found is checked by "check" from the coordinates. Exact integers.
//
// usage: go run -C caterpillar_walk . FILE K
// One set "x y x y ..." per line of FILE. The last line of the output is PASS if no three
// points of a set are on a line, the sets have pairwise different order types, and exactly
// K graphs of each family are connected; otherwise it is FAIL.
package main

import (
	"fmt"
	"math/bits"
	"os"
	"sort"
	"strconv"
	"strings"
	"sync"
)

type mask uint64 // a set of segments

func (a mask) has(i int) bool { return a>>uint(i)&1 == 1 }

type pt struct{ x, y int64 }
type set struct {
	n    int
	p    []pt
	id   [16][16]int
	ea   [][2]int // the two ends of a segment
	cr   []mask   // the segments that cross it
	ms   [][]int  // matchings as lists of segments
	forb []mask   // the segments of the matching and those that cross it
}

func orient(a, b, c pt) int {
	d := (b.x-a.x)*(c.y-a.y) - (b.y-a.y)*(c.x-a.x)
	if d > 0 {
		return 1
	}
	if d < 0 {
		return -1
	}
	return 0
}

func segcross(p []pt, a, b, c, d int) bool {
	if a == c || a == d || b == c || b == d {
		return false
	}
	return orient(p[a], p[b], p[c]) != orient(p[a], p[b], p[d]) && orient(p[c], p[d], p[a]) != orient(p[c], p[d], p[b])
}

func build(p []pt) *set {
	n := len(p)
	s := &set{n: n, p: p}
	for i := 0; i < n; i++ {
		for j := i + 1; j < n; j++ {
			s.id[i][j] = len(s.ea)
			s.id[j][i] = len(s.ea)
			s.ea = append(s.ea, [2]int{i, j})
		}
	}
	s.cr = make([]mask, len(s.ea))
	for i, e := range s.ea {
		for j, f := range s.ea {
			if segcross(p, e[0], e[1], f[0], f[1]) {
				s.cr[i] |= 1 << uint(j)
			}
		}
	}
	var rec func(un uint, cur []int, fb mask)
	rec = func(un uint, cur []int, fb mask) {
		if un == 0 {
			for _, e := range cur {
				fb |= 1 << uint(e)
			}
			s.ms = append(s.ms, append([]int(nil), cur...))
			s.forb = append(s.forb, fb)
			return
		}
		a := bits.TrailingZeros(un)
		for b := a + 1; b < n; b++ {
			if un>>uint(b)&1 == 1 && !fb.has(s.id[a][b]) {
				rec(un&^(1<<uint(a))&^(1<<uint(b)), append(cur, s.id[a][b]), fb|s.cr[s.id[a][b]])
			}
		}
	}
	rec(1<<uint(n)-1, nil, 0)
	return s
}

// cat returns a plane spanning caterpillar inside av, or nil; one: at most one leg each.
func (s *set) cat(av mask, one bool) []int {
	var out []int
	// the points of un joined to v by a segment of av
	nb := func(v int, un uint, av mask) uint {
		var r uint
		for u := un; u != 0; u &= u - 1 {
			w := bits.TrailingZeros(u)
			if av.has(s.id[v][w]) {
				r |= 1 << uint(w)
			}
		}
		return r
	}
	// rec: v is a spine vertex, un are the open points; choose the legs of v, then go on
	var rec func(v int, un uint, av mask, start bool) bool
	next := func(v int, un uint, av mask) bool {
		if un == 0 {
			return true
		}
		for u := un; u != 0; u &= u - 1 { // every open point needs an edge to an open point or v
			w := bits.TrailingZeros(u)
			if nb(w, (un|1<<uint(v))&^(1<<uint(w)), av) == 0 {
				return false
			}
		}
		for u := nb(v, un, av); u != 0; u &= u - 1 {
			w := bits.TrailingZeros(u)
			e := s.id[v][w]
			out = append(out, e)
			if rec(w, un&^(1<<uint(w)), av&^s.cr[e], false) {
				return true
			}
			out = out[:len(out)-1]
		}
		return false
	}
	rec = func(v int, un uint, av mask, start bool) bool {
		if next(v, un, av) {
			return true
		}
		if start || un == 0 { // the first point is a leaf, so it has no legs
			return false
		}
		c := nb(v, un, av)
		for L := c; L != 0; L = (L - 1) & c {
			if one && L&(L-1) != 0 {
				continue
			}
			a2 := av
			k := len(out)
			for u := L; u != 0; u &= u - 1 {
				e := s.id[v][bits.TrailingZeros(u)]
				out = append(out, e)
				a2 &^= s.cr[e]
			}
			if next(v, un&^L, a2) {
				return true
			}
			out = out[:k]
		}
		return false
	}
	for v := 0; v < s.n; v++ {
		out = out[:0]
		if rec(v, (1<<uint(s.n)-1)&^(1<<uint(v)), av, true) {
			return out
		}
	}
	return nil
}

// check tests the tree T against two matchings, from the coordinates: spanning tree, plane,
// disjoint compatible, a caterpillar, and for one also all degrees at most 3.
func check(p []pt, ea [][2]int, T []int, m1, m2 []int, one bool) bool {
	n := len(p)
	if len(T) != n-1 {
		return false
	}
	deg := make([]int, n)
	r := make([]int, n)
	for i := range r {
		r[i] = i
	}
	for i, e := range T {
		a, b := ea[e][0], ea[e][1]
		deg[a]++
		deg[b]++
		x, y := r[a], r[b]
		if x == y {
			return false
		}
		for k := range r {
			if r[k] == x {
				r[k] = y
			}
		}
		for _, f := range T[:i] {
			if segcross(p, a, b, ea[f][0], ea[f][1]) {
				return false
			}
		}
		for _, l := range [][]int{m1, m2} {
			for _, f := range l {
				if f == e || segcross(p, a, b, ea[f][0], ea[f][1]) {
					return false
				}
			}
		}
	}
	in := make([]int, n) // neighbours that are no leaves
	for _, e := range T {
		a, b := ea[e][0], ea[e][1]
		if deg[a] > 1 && deg[b] > 1 {
			in[a]++
			in[b]++
		}
	}
	for v := range in {
		if in[v] > 2 || one && deg[v] > 3 {
			return false
		}
	}
	return true
}

type uf []int

func (u uf) find(x int) int {
	for u[x] != x {
		x = u[x]
	}
	return x
}

// sizes returns the sizes of the components of DCG_S(C3) (one) or DCG_S(C).
func (s *set) sizes(one bool) []int {
	N := len(s.ms)
	full := mask(1)<<uint(len(s.ea)) - 1
	u := make(uf, N)
	for i := range u {
		u[i] = i
	}
	for i := 0; i < N; i++ {
		for j := i + 1; j < N; j++ {
			if c := s.cat(full&^s.forb[i]&^s.forb[j], one); c != nil {
				if !check(s.p, s.ea, c, s.ms[i], s.ms[j], one) {
					panic("caterpillar rejected")
				}
				u[u.find(i)] = u.find(j)
			}
		}
	}
	m := map[int]int{}
	for i := range u {
		m[u.find(i)]++
	}
	var r []int
	for _, c := range m {
		r = append(r, c)
	}
	sort.Ints(r)
	return r
}

func hullv(p []pt) []int {
	var out []int
	for i := range p {
		ok := false
		for j := range p {
			if j == i {
				continue
			}
			all := true
			for k := range p {
				if k != i && k != j && orient(p[i], p[j], p[k]) < 0 {
					all = false
					break
				}
			}
			ok = ok || all
		}
		if ok {
			out = append(out, i)
		}
	}
	return out
}

// canon is a word that is the same for two sets if and only if they have the same order
// type: the least word of orientations over all numberings that start with a hull point and
// go around it, in both senses.
func canon(p []pt) string {
	best := ""
	hv := hullv(p)
	for _, sg := range []int{1, -1} {
		for _, h := range hv {
			var o []int
			for i := range p {
				if i != h {
					o = append(o, i)
				}
			}
			sort.Slice(o, func(a, b int) bool { return orient(p[h], p[o[a]], p[o[b]]) == sg })
			o = append([]int{h}, o...)
			var sb strings.Builder
			for i := range o {
				for j := i + 1; j < len(o); j++ {
					for k := j + 1; k < len(o); k++ {
						if orient(p[o[i]], p[o[j]], p[o[k]]) == sg {
							sb.WriteByte('+')
						} else {
							sb.WriteByte('-')
						}
					}
				}
			}
			if x := sb.String(); best == "" || x < best {
				best = x
			}
		}
	}
	return best
}

func collinear(p []pt) bool {
	for i := range p {
		for j := i + 1; j < len(p); j++ {
			for k := j + 1; k < len(p); k++ {
				if orient(p[i], p[j], p[k]) == 0 {
					return true
				}
			}
		}
	}
	return false
}

func main() {
	text, err := os.ReadFile(os.Args[1])
	if err != nil {
		panic(err)
	}
	want, _ := strconv.Atoi(os.Args[2])
	var ps [][]pt
	forms := map[string]bool{}
	nline := 0
	for _, l := range strings.Split(string(text), "\n") {
		f := strings.Fields(l)
		if len(f) == 0 {
			continue
		}
		var p []pt
		for i := 0; i+1 < len(f); i += 2 {
			x, ex := strconv.ParseInt(f[i], 10, 64)
			y, ey := strconv.ParseInt(f[i+1], 10, 64)
			if ex != nil || ey != nil {
				panic(l)
			}
			p = append(p, pt{x, y})
		}
		if collinear(p) {
			nline++
			fmt.Println("three points on a line:", p)
			continue
		}
		forms[canon(p)] = true
		ps = append(ps, p)
	}
	fmt.Println("sets with three points on a line:", nline)
	fmt.Printf("sets in general position: %d, different order types: %d\n", len(ps), len(forms))

	type answer struct {
		n, h, m int
		c       [2][]int
	}
	ans := make([]answer, len(ps))
	var wg sync.WaitGroup
	for w := 0; w < 2; w++ { // two threads
		wg.Add(1)
		go func(w int) {
			defer wg.Done()
			for i := w; i < len(ps); i += 2 {
				s := build(ps[i])
				ans[i] = answer{s.n, len(hullv(ps[i])), len(s.ms), [2][]int{s.sizes(false), s.sizes(true)}}
			}
		}(w)
	}
	wg.Wait()
	var total [2]int
	table := map[[2]int][3]int{} // points, hull points -> sets, connected for C, for C3
	for _, a := range ans {
		t := table[[2]int{a.n, a.h}]
		t[0]++
		for f := range a.c {
			if len(a.c[f]) == 1 {
				t[f+1]++
				total[f]++
			}
		}
		table[[2]int{a.n, a.h}] = t
		if a.n == a.h {
			fmt.Printf("convex position, %d points: %d matchings, components C %v, C3 %v\n", a.n, a.m, a.c[0], a.c[1])
		}
	}
	for n := 0; n < 16; n++ {
		for h := 0; h <= n; h++ {
			if t, ok := table[[2]int{n, h}]; ok {
				fmt.Printf("%d points, %d on the hull: sets %d, connected C %d, C3 %d\n", n, h, t[0], t[1], t[2])
			}
		}
	}
	fmt.Printf("connected graphs: C %d, C3 %d, expected %d\n", total[0], total[1], want)
	if nline > 0 || len(forms) != len(ps) || total != [2]int{want, want} {
		fmt.Println("FAIL")
		os.Exit(1)
	}
	fmt.Println("PASS")
}
