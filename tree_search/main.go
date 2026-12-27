// Components of the graph DCG_S(T) (plane spanning trees) for the point sets of a file.
// Method: for every pair of matchings an exhaustive search for a common plane spanning
// tree among the segments that both matchings allow. Exact integer arithmetic.
//
// usage: go run -C tree_search . FILE K
// FILE has one set per line, "x y x y ..."; the last line of the output is PASS if
// exactly K of the graphs are connected, and FAIL otherwise.
package main

import (
	"bufio"
	"fmt"
	"math/bits"
	"os"
	"strconv"
	"strings"
)

type P struct{ x, y int64 }

// Mask is a set of segments.
type Mask [2]uint64

func (m *Mask) set(i int)      { m[i>>6] |= 1 << uint(i&63) }
func (m *Mask) clr(i int)      { m[i>>6] &^= 1 << uint(i&63) }
func (m Mask) has(i int) bool  { return m[i>>6]>>uint(i&63)&1 == 1 }
func (a Mask) and(b Mask) Mask { return Mask{a[0] & b[0], a[1] & b[1]} }
func (a Mask) or(b Mask) Mask  { return Mask{a[0] | b[0], a[1] | b[1]} }
func (a Mask) not(b Mask) Mask { return Mask{a[0] &^ b[0], a[1] &^ b[1]} }
func (a Mask) zero() bool      { return a[0]|a[1] == 0 }
func (a Mask) cnt() int        { return bits.OnesCount64(a[0]) + bits.OnesCount64(a[1]) }
func (a Mask) list() []int {
	r := []int{}
	for w := 0; w < 2; w++ {
		for v := a[w]; v != 0; v &= v - 1 {
			r = append(r, w*64+bits.TrailingZeros64(v))
		}
	}
	return r
}

// ori is the orientation of the triple a, b, c: 1, -1, or 0 on a line.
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
	n     int
	id    [12][12]int // number of the segment ij
	eu    []int       // its two ends
	ev    []int
	cross []Mask // the segments that cross it
	valid Mask   // all segments
	hull  int    // number of hull points
	ms    []Mask // all matchings
}

func mk(p []P) *Set {
	s := &Set{n: len(p)}
	for i := 0; i < s.n; i++ {
		for j := i + 1; j < s.n; j++ {
			k := len(s.eu)
			s.id[i][j], s.id[j][i] = k, k
			s.eu = append(s.eu, i)
			s.ev = append(s.ev, j)
			s.valid.set(k)
		}
	}
	m := len(s.eu)
	s.cross = make([]Mask, m)
	for e := 0; e < m; e++ {
		a, b := p[s.eu[e]], p[s.ev[e]]
		pos, neg := 0, 0
		for k := 0; k < s.n; k++ {
			if o := ori(a, b, p[k]); o > 0 {
				pos++
			} else if o < 0 {
				neg++
			}
		}
		if pos == 0 || neg == 0 { // a hull edge; there are as many as hull points
			s.hull++
		}
		for f := 0; f < m; f++ {
			c, d := p[s.eu[f]], p[s.ev[f]]
			if ori(a, b, c)*ori(a, b, d) < 0 && ori(c, d, a)*ori(c, d, b) < 0 {
				s.cross[e].set(f)
			}
		}
	}
	all := []int{}
	for i := 0; i < s.n; i++ {
		all = append(all, i)
	}
	s.ms = s.matchings(all)
	return s
}

// matchings lists all plane perfect matchings of the listed points.
func (s *Set) matchings(pts []int) []Mask {
	var out []Mask
	var rec func(rest []int, cur, bad Mask)
	rec = func(rest []int, cur, bad Mask) {
		if len(rest) == 0 {
			out = append(out, cur)
			return
		}
		a := rest[0]
		for i := 1; i < len(rest); i++ {
			e := s.id[a][rest[i]]
			if bad.has(e) {
				continue
			}
			nr := append([]int{}, rest[1:i]...)
			nr = append(nr, rest[i+1:]...)
			c := cur
			c.set(e)
			rec(nr, c, bad.or(s.cross[e]))
		}
	}
	rec(pts, Mask{}, Mask{})
	return out
}

func find(u *[12]int, x int) int {
	for u[x] != x {
		x = u[x]
	}
	return x
}

// allowed is the set of the segments that are not in U and cross no segment of U.
func (s *Set) allowed(U Mask) Mask {
	E := s.valid.not(U)
	for _, e := range U.list() {
		E = E.not(s.cross[e])
	}
	return E
}

// adj: do the matchings a and b have a common disjoint compatible plane spanning tree?
func (s *Set) adj(a, b Mask) bool {
	var u [12]int
	for i := range u {
		u[i] = i
	}
	return s.tree(s.allowed(a.or(b)), Mask{}, u, s.n)
}

// tree: does E contain a plane spanning tree? The segments "in" are taken already, u are
// the comp components they form.
func (s *Set) tree(E, in Mask, u [12]int, comp int) bool {
	// a segment that crosses no other segment of E is taken for free
	el := E.not(in).list()
	for _, e := range el {
		if s.cross[e].and(E).zero() {
			in.set(e)
			a, b := find(&u, s.eu[e]), find(&u, s.ev[e])
			if a != b {
				u[a] = b
				comp--
			}
		}
	}
	if comp == 1 {
		return true
	}
	// pick the segment between two components with the fewest crossings; w: components of E
	w, wc := u, comp
	pick, best := -1, -1
	for _, e := range el {
		if in.has(e) {
			continue
		}
		if find(&u, s.eu[e]) != find(&u, s.ev[e]) {
			if c := s.cross[e].and(E).cnt(); best < 0 || c < best {
				best, pick = c, e
			}
		}
		a, b := find(&w, s.eu[e]), find(&w, s.ev[e])
		if a != b {
			w[a] = b
			wc--
		}
	}
	if wc > 1 { // even all of E does not connect the points
		return false
	}
	if s.tree(E.not(s.cross[pick]), in, u, comp) { // with pick
		return true
	}
	E.clr(pick) // without pick
	return s.tree(E, in, u, comp)
}

// comps returns the sizes of the components of the graph on the matchings.
func (s *Set) comps() []int {
	m := len(s.ms)
	A := make([][]bool, m)
	for i := range A {
		A[i] = make([]bool, m)
	}
	for i := 0; i < m; i++ {
		for j := i + 1; j < m; j++ {
			if s.adj(s.ms[i], s.ms[j]) {
				A[i][j], A[j][i] = true, true
			}
		}
	}
	seen := make([]bool, m)
	var sz []int
	for r := range A {
		if seen[r] {
			continue
		}
		seen[r] = true
		q := []int{r}
		for h := 0; h < len(q); h++ {
			for j := range A {
				if !seen[j] && A[q[h]][j] {
					seen[j] = true
					q = append(q, j)
				}
			}
		}
		sz = append(sz, len(q))
	}
	return sz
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

func num(s string) int64 {
	v, err := strconv.ParseInt(s, 10, 64)
	if err != nil {
		panic(err)
	}
	return v
}

func main() {
	f, err := os.Open(os.Args[1])
	if err != nil {
		panic(err)
	}
	want := int(num(os.Args[2]))
	sets, conn, line := 0, 0, 0
	var tot, con [13]int // by number of hull points
	for sc := bufio.NewScanner(f); sc.Scan(); {
		var v []P
		w := bufio.NewScanner(strings.NewReader(sc.Text()))
		w.Split(bufio.ScanWords)
		for w.Scan() {
			x := num(w.Text())
			w.Scan()
			v = append(v, P{x, num(w.Text())})
		}
		sets++
		if !genpos(v) {
			fmt.Printf("set %d: three points on a line\n", sets)
			line++
			continue
		}
		s := mk(v)
		sz := s.comps()
		tot[s.hull]++
		if len(sz) == 1 {
			conn++
			con[s.hull]++
		}
		if s.hull == s.n || len(sz) > 1 {
			fmt.Printf("set %d: %d points, %d hull points, %d matchings, components %v\n", sets, s.n, s.hull, len(s.ms), sz)
		}
	}
	for h, t := range tot {
		if t > 0 {
			fmt.Printf("%d hull points: %d sets, connected %d\n", h, t, con[h])
		}
	}
	fmt.Printf("trees: %d sets, connected %d, expected %d\n", sets, conn, want)
	if conn != want || line > 0 {
		fmt.Println("FAIL")
		os.Exit(1)
	}
	fmt.Println("PASS")
}
