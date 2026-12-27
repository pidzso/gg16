// Components of DCG_S(C) (plane spanning caterpillars) and DCG_S(C3) (one-legged ones).
// Method: for two matchings in different components so far, an exhaustive search for a
// common caterpillar: first a plane path as the spine, then legs for the points left over.
// Every caterpillar found is checked by "verify". Exact integer arithmetic.
//
// usage: go run -C caterpillar_spine . FILE K
// FILE: one set per line, "x y x y ...". The last line is PASS if exactly K sets have a
// connected graph, for both families, and FAIL otherwise.
package main

import (
	"bufio"
	"fmt"
	"math/bits"
	"os"
	"strconv"
	"strings"
)

const MX = 11 // more than the largest number of points

type P struct{ x, y int64 }

type Mask uint64 // a set of segments

func (m *Mask) set(i int)     { *m |= 1 << uint(i) }
func (m Mask) has(i int) bool { return m>>uint(i)&1 == 1 }
func (a Mask) list() []int {
	r := []int{}
	for v := uint64(a); v != 0; v &= v - 1 {
		r = append(r, bits.TrailingZeros64(v))
	}
	return r
}

func ori(a, b, c P) int {
	v := (b.x-a.x)*(c.y-a.y) - (b.y-a.y)*(c.x-a.x)
	if v > 0 {
		return 1
	}
	if v < 0 {
		return -1
	}
	return 0
}

type Set struct {
	n      int
	id     [MX][MX]int // number of a segment
	eu, ev []int       // its ends
	cross  []Mask      // the segments that cross it
	all    Mask
	h      int // number of hull edges, which is the number of hull points
	ms     []Mask
}

func genpos(p []P) bool {
	for i := range p {
		for j := i + 1; j < len(p); j++ {
			for k := j + 1; k < len(p); k++ {
				if ori(p[i], p[j], p[k]) == 0 {
					return false
				}
			}
		}
	}
	return true
}

func mk(p []P) *Set {
	s := &Set{n: len(p)}
	for i := 0; i < s.n; i++ {
		for j := i + 1; j < s.n; j++ {
			k := len(s.eu)
			s.id[i][j], s.id[j][i] = k, k
			s.eu = append(s.eu, i)
			s.ev = append(s.ev, j)
		}
	}
	m := len(s.eu)
	s.cross = make([]Mask, m)
	for e := 0; e < m; e++ {
		s.all.set(e)
		a, b := p[s.eu[e]], p[s.ev[e]]
		pos, neg := 0, 0
		for k := 0; k < s.n; k++ {
			o := ori(a, b, p[k])
			if o > 0 {
				pos++
			} else if o < 0 {
				neg++
			}
		}
		if pos == 0 || neg == 0 {
			s.h++
		}
		for f := 0; f < m; f++ {
			c, d := p[s.eu[f]], p[s.ev[f]]
			if ori(a, b, c)*ori(a, b, d) < 0 && ori(c, d, a)*ori(c, d, b) < 0 {
				s.cross[e].set(f)
			}
		}
	}
	s.matchings(uint32(1)<<uint(s.n)-1, 0, 0)
	return s
}

// matchings lists all plane perfect matchings in s.ms.
func (s *Set) matchings(rest uint32, cur, bad Mask) {
	if rest == 0 {
		s.ms = append(s.ms, cur)
		return
	}
	a := bits.TrailingZeros32(rest)
	rest &^= 1 << uint(a)
	for r := rest; r != 0; r &= r - 1 {
		b := bits.TrailingZeros32(r)
		e := s.id[a][b]
		if bad.has(e) {
			continue
		}
		c := cur
		c.set(e)
		s.matchings(rest&^(1<<uint(b)), c, bad|s.cross[e])
	}
}

// allowed: the segments that are not in U and cross no segment of U.
func (s *Set) allowed(U Mask) Mask {
	E := s.all &^ U
	for _, e := range U.list() {
		E &^= s.cross[e]
	}
	return E
}

type srch struct {
	s    *Set
	one  bool // at most one leg per spine vertex
	path [MX]int
	legs [][2]int // leg from the first point to the second, a point of the path
}

// legsOK hangs the points of off on points of on that are not used up, with segments of av.
func (q *srch) legsOK(av Mask, on, off, used uint32) bool {
	if off == 0 {
		return true
	}
	// take the point with the fewest possibilities
	best, bo := 99, uint32(0)
	bv := -1
	for o := off; o != 0; o &= o - 1 {
		v := bits.TrailingZeros32(o)
		opt := uint32(0)
		for w := on &^ used; w != 0; w &= w - 1 {
			u := bits.TrailingZeros32(w)
			if av.has(q.s.id[v][u]) {
				opt |= 1 << uint(u)
			}
		}
		c := bits.OnesCount32(opt)
		if c == 0 {
			return false
		}
		if c < best {
			best, bo, bv = c, opt, v
		}
	}
	for w := bo; w != 0; w &= w - 1 {
		u := bits.TrailingZeros32(w)
		nu := used
		if q.one {
			nu |= 1 << uint(u)
		}
		q.legs = append(q.legs, [2]int{bv, u})
		if q.legsOK(av&^q.s.cross[q.s.id[bv][u]], on, off&^(1<<uint(bv)), nu) {
			return true
		}
		q.legs = q.legs[:len(q.legs)-1]
	}
	return false
}

// dfs extends the path of k points, which are the set on, or closes it to a caterpillar.
func (q *srch) dfs(k int, on uint32, av Mask) bool {
	s := q.s
	off := (uint32(1)<<uint(s.n) - 1) &^ on
	if !q.one || 2*k >= s.n {
		q.legs = q.legs[:0]
		if q.legsOK(av, on, off, 0) {
			return true
		}
	}
	l := q.path[k-1]
	for o := off; o != 0; o &= o - 1 {
		v := bits.TrailingZeros32(o)
		e := s.id[l][v]
		if av.has(e) {
			q.path[k] = v
			if q.dfs(k+1, on|1<<uint(v), av&^s.cross[e]) {
				return true
			}
		}
	}
	return false
}

// cat: does E contain a plane spanning caterpillar?
func (s *Set) cat(E Mask, one bool) bool {
	q := &srch{s: s, one: one}
	for v := 0; v < s.n; v++ {
		q.path[0] = v
		if q.dfs(1, 1<<uint(v), E) {
			if !s.verify(E, q.path[:s.n-len(q.legs)], q.legs, one) {
				panic("bad caterpillar")
			}
			return true
		}
	}
	return false
}

// verify reads only the spine sp and the legs lg.
func (s *Set) verify(E Mask, sp []int, lg [][2]int, one bool) bool {
	cnt := make([]int, s.n)
	on := make([]bool, s.n)
	for _, v := range sp {
		cnt[v]++
		on[v] = true
	}
	var es []int
	for i := 0; i+1 < len(sp); i++ {
		es = append(es, s.id[sp[i]][sp[i+1]])
	}
	lc := make([]int, s.n)
	for _, l := range lg {
		cnt[l[0]]++
		if !on[l[1]] {
			return false
		}
		lc[l[1]]++
		if one && lc[l[1]] > 1 {
			return false
		}
		es = append(es, s.id[l[0]][l[1]])
	}
	for _, c := range cnt {
		if c != 1 {
			return false
		}
	}
	for i, e := range es {
		if !E.has(e) {
			return false
		}
		for _, f := range es[:i] {
			if e == f || s.cross[e].has(f) {
				return false
			}
		}
	}
	return len(es) == s.n-1
}

// components returns their sizes.
func (s *Set) components(one bool) []int {
	m := len(s.ms)
	pa := make([]int, m)
	for k := range pa {
		pa[k] = k
	}
	fd := func(x int) int {
		for pa[x] != x {
			pa[x] = pa[pa[x]]
			x = pa[x]
		}
		return x
	}
	for i := 0; i < m; i++ {
		for j := i + 1; j < m; j++ {
			if x, y := fd(i), fd(j); x != y && s.cat(s.allowed(s.ms[i]|s.ms[j]), one) {
				pa[x] = y
			}
		}
	}
	sz := make([]int, m)
	for k := range pa {
		sz[fd(k)]++
	}
	var r []int
	for _, c := range sz {
		if c > 0 {
			r = append(r, c)
		}
	}
	return r
}

func load(fn string) [][]P {
	f, err := os.Open(fn)
	if err != nil {
		panic(err)
	}
	var out [][]P
	sc := bufio.NewScanner(f)
	for sc.Scan() {
		w := strings.Fields(sc.Text())
		var v []P
		for i := 0; i+1 < len(w); i += 2 {
			x, e1 := strconv.Atoi(w[i])
			y, e2 := strconv.Atoi(w[i+1])
			if e1 != nil || e2 != nil {
				panic("not a number: " + sc.Text())
			}
			v = append(v, P{int64(x), int64(y)})
		}
		out = append(out, v)
	}
	return out
}

func main() {
	k, _ := strconv.Atoi(os.Args[2])
	var conn, disc [2][MX + 1]int
	ok := true
	sets := load(os.Args[1])
	for i, p := range sets {
		if !genpos(p) {
			fmt.Printf("set %d is not in general position\n", i+1)
			ok = false
			continue
		}
		s := mk(p)
		for f, one := range []bool{false, true} {
			c := s.components(one)
			if len(c) == 1 {
				conn[f][s.h]++
			} else {
				disc[f][s.h]++
			}
			if len(c) > 1 || s.h == s.n {
				fmt.Printf("set %d, %s: n = %d, hull %d, matchings %d, components %v\n", i+1, []string{"caterpillars", "one-legged"}[f], s.n, s.h, len(s.ms), c)
			}
		}
	}
	for f, name := range []string{"caterpillars", "one-legged caterpillars"} {
		t := 0
		fmt.Printf("%s, connected/disconnected by hull points:", name)
		for h := range conn[f] {
			if conn[f][h]+disc[f][h] > 0 {
				fmt.Printf(" %d: %d/%d", h, conn[f][h], disc[f][h])
			}
			t += conn[f][h]
		}
		fmt.Printf("; connected %d of %d, expected %d\n", t, len(sets), k)
		ok = ok && t == k
	}
	if !ok {
		fmt.Println("FAIL")
		os.Exit(1)
	}
	fmt.Println("PASS")
}
