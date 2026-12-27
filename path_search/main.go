// Components of the graph DCG_S(P) (plane spanning paths) for the point sets of a file,
// and the number of different order types in the file.
// Method: for every pair of matchings an exhaustive depth-first search for a common plane
// spanning path. Every path found is checked by "valid". Exact integer arithmetic.
//
// usage: go run -C path_search . FILE K
// One set "x y x y ..." per line of FILE. The output ends with PASS if no three points of a
// set are on a line, the order types are pairwise different and exactly K of the graphs are
// connected, and with FAIL otherwise.
package main

import (
	"bufio"
	"fmt"
	"math/bits"
	"os"
	"sort"
	"strconv"
	"strings"
)

type Pt struct{ x, y int64 }
type Set uint64 // a set of segments, for up to 11 points

func (s *Set) add(i int)     { *s |= 1 << uint(i) }
func (s Set) has(i int) bool { return s>>uint(i)&1 == 1 }
func (s Set) count() int     { return bits.OnesCount64(uint64(s)) }

// pop removes the first segment and returns it.
func (s *Set) pop() int {
	e := bits.TrailingZeros64(uint64(*s))
	*s &= *s - 1
	return e
}

func orient(a, b, c Pt) int {
	d := (b.x-a.x)*(c.y-a.y) - (b.y-a.y)*(c.x-a.x)
	if d > 0 {
		return 1
	}
	if d < 0 {
		return -1
	}
	return 0
}

func general(p []Pt) bool {
	for i := range p {
		for j := i + 1; j < len(p); j++ {
			for k := j + 1; k < len(p); k++ {
				if orient(p[i], p[j], p[k]) == 0 {
					return false
				}
			}
		}
	}
	return true
}

type G struct {
	n      int
	eu, ev []int // ends of the segments
	id     [12][12]int
	cross  []Set   // segments that cross a segment
	inc    []Set   // segments at a point
	ms     [][]int // matchings as lists of segments
	allow  []Set   // the segments not in the matching that cross none of its segments
	hull   int     // number of hull points
}

func build(p []Pt) *G {
	g := &G{n: len(p)}
	for i := 0; i < g.n; i++ {
		for j := i + 1; j < g.n; j++ {
			g.id[i][j] = len(g.eu)
			g.id[j][i] = len(g.eu)
			g.eu = append(g.eu, i)
			g.ev = append(g.ev, j)
		}
	}
	m := len(g.eu)
	all := Set(1)<<uint(m) - 1
	g.cross = make([]Set, m)
	g.inc = make([]Set, g.n)
	for e := 0; e < m; e++ {
		g.inc[g.eu[e]].add(e)
		g.inc[g.ev[e]].add(e)
		a, b := g.eu[e], g.ev[e]
		for f := 0; f < m; f++ {
			c, d := g.eu[f], g.ev[f]
			if a == c || a == d || b == c || b == d {
				continue
			}
			if orient(p[a], p[b], p[c]) != orient(p[a], p[b], p[d]) && orient(p[c], p[d], p[a]) != orient(p[c], p[d], p[b]) {
				g.cross[e].add(f)
			}
		}
	}
	for i := 0; i < g.n; i++ {
		for j := 0; j < g.n; j++ {
			if i != j && onLeft(p, i, j) {
				g.hull++
			}
		}
	}
	var cur []int
	var rec func(used int, forb Set)
	rec = func(used int, forb Set) {
		if used == 1<<uint(g.n)-1 {
			f := forb
			for _, e := range cur {
				f.add(e)
			}
			g.ms = append(g.ms, append([]int(nil), cur...))
			g.allow = append(g.allow, all&^f)
			return
		}
		i := bits.TrailingZeros(^uint(used))
		for j := i + 1; j < g.n; j++ {
			if e := g.id[i][j]; used>>uint(j)&1 == 0 && !forb.has(e) {
				cur = append(cur, e)
				rec(used|1<<uint(i)|1<<uint(j), forb|g.cross[e])
				cur = cur[:len(cur)-1]
			}
		}
	}
	rec(0, 0)
	return g
}

// onLeft: are all other points on the left of the line from i to j?
func onLeft(q []Pt, i, j int) bool {
	for k := range q {
		if k != i && k != j && orient(q[i], q[j], q[k]) < 0 {
			return false
		}
	}
	return true
}

// reach returns the points joined to "from" by segments of s.
func (g *G) reach(from int, s Set) int {
	seen := 1 << uint(from)
	st := []int{from}
	for len(st) > 0 {
		v := st[len(st)-1]
		st = st[:len(st)-1]
		for x := s & g.inc[v]; x != 0; {
			e := x.pop()
			w := g.eu[e] + g.ev[e] - v
			if seen>>uint(w)&1 == 0 {
				seen |= 1 << uint(w)
				st = append(st, w)
			}
		}
	}
	return seen
}

// path returns a plane spanning path with segments of a, or nil if there is none.
func (g *G) path(a Set) []int {
	full := 1<<uint(g.n) - 1
	if g.reach(0, a) != full {
		return nil
	}
	deg1 := 0
	for v := 0; v < g.n; v++ {
		if (a & g.inc[v]).count() == 1 {
			deg1++
		}
	}
	if deg1 > 2 {
		return nil
	}
	var seq []int
	var rec func(v, used int, a Set) bool
	rec = func(v, used int, a Set) bool {
		seq = append(seq, v)
		used |= 1 << uint(v)
		if used == full {
			return true
		}
		if g.reach(v, a)|used == full { // the segments of a at visited points are removed
			rest := a &^ g.inc[v]
			for x := a & g.inc[v]; x != 0; {
				e := x.pop()
				w := g.eu[e] + g.ev[e] - v
				if used>>uint(w)&1 == 0 && rec(w, used, rest&^g.cross[e]) {
					return true
				}
			}
		}
		seq = seq[:len(seq)-1]
		return false
	}
	for v := 0; v < g.n; v++ {
		seq = seq[:0]
		if rec(v, 0, a) {
			return seq
		}
	}
	return nil
}

// valid: is seq a plane spanning path with segments of a?
func (g *G) valid(seq []int, a Set) bool {
	visited := map[int]bool{}
	var used Set
	for i, v := range seq {
		visited[v] = true
		if i > 0 {
			e := g.id[seq[i-1]][v]
			if !a.has(e) || g.cross[e]&used != 0 {
				return false
			}
			used.add(e)
		}
	}
	return len(seq) == g.n && len(visited) == g.n
}

// comps returns the sizes of the components.
func (g *G) comps() []int {
	par := make([]int, len(g.ms))
	for i := range par {
		par[i] = i
	}
	find := func(i int) int {
		for par[i] != i {
			par[i] = par[par[i]]
			i = par[i]
		}
		return i
	}
	for i := range g.ms {
		for j := 0; j < i; j++ {
			a := g.allow[i] & g.allow[j]
			if q := g.path(a); q != nil {
				if !g.valid(q, a) {
					panic("path rejected")
				}
				par[find(i)] = find(j)
			}
		}
	}
	sz := map[int]int{}
	for i := range par {
		sz[find(i)]++
	}
	var sizes []int
	for _, s := range sz {
		sizes = append(sizes, s)
	}
	sort.Sort(sort.Reverse(sort.IntSlice(sizes)))
	return sizes
}

// canon: a word that two sets share exactly if they have the same order type. For the set
// and its mirror image and for each hull edge ij with all points on its left, the other
// points are sorted around i; the word of their orientations is formed, and the least taken.
func canon(p []Pt) string {
	n := len(p)
	best := ""
	for refl := 0; refl < 2; refl++ {
		q := make([]Pt, n)
		for i := range p {
			q[i] = p[i]
			if refl == 1 {
				q[i].x = -q[i].x
			}
		}
		for i := 0; i < n; i++ {
			for j := 0; j < n; j++ {
				if j == i || !onLeft(q, i, j) {
					continue
				}
				o := []int{}
				for k := 0; k < n; k++ {
					if k != i {
						o = append(o, k)
					}
				}
				sort.Slice(o, func(a, b int) bool { return orient(q[i], q[o[a]], q[o[b]]) > 0 })
				b := make([]byte, 0, 128)
				for a := 0; a < n-1; a++ {
					for c := a + 1; c < n-1; c++ {
						for d := c + 1; d < n-1; d++ {
							if orient(q[o[a]], q[o[c]], q[o[d]]) > 0 {
								b = append(b, '1')
							} else {
								b = append(b, '0')
							}
						}
					}
				}
				if s := string(b); best == "" || s < best {
					best = s
				}
			}
		}
	}
	return best
}

func main() {
	f, err := os.Open(os.Args[1])
	if err != nil {
		panic(err)
	}
	k, _ := strconv.Atoi(os.Args[2])
	type agg struct{ sets, conn, isolated int }
	byh := map[int]*agg{}
	seen := map[string]bool{}
	sets, conn, bad := 0, 0, 0
	for sc := bufio.NewScanner(f); sc.Scan(); sets++ {
		var p []Pt
		for rest := strings.TrimSpace(sc.Text()); rest != ""; {
			var a, b string
			a, rest, _ = strings.Cut(rest, " ")
			b, rest, _ = strings.Cut(rest, " ")
			x, e1 := strconv.ParseInt(a, 10, 64)
			y, e2 := strconv.ParseInt(b, 10, 64)
			if e1 != nil || e2 != nil {
				panic(sc.Text())
			}
			p = append(p, Pt{x, y})
		}
		if !general(p) {
			fmt.Println("NOT IN GENERAL POSITION: set", sets+1)
			bad++
			continue
		}
		seen[canon(p)] = true
		g := build(p)
		sizes := g.comps()
		if byh[g.hull] == nil {
			byh[g.hull] = &agg{}
		}
		r := byh[g.hull]
		r.sets++
		if len(sizes) == 1 {
			r.conn++
			conn++
		} else if sizes[len(sizes)-1] == 1 {
			r.isolated++
		}
	}
	fmt.Println("sets:", sets, " not in general position:", bad, " different order types:", len(seen))
	for h := 3; h < 12; h++ {
		if r := byh[h]; r != nil {
			fmt.Printf("h=%d: %d sets, %d connected, %d disconnected, of these %d with an isolated matching\n", h, r.sets, r.conn, r.sets-r.conn, r.isolated)
		}
	}
	fmt.Println("connected:", conn, " expected:", k)
	if bad > 0 || len(seen) != sets || conn != k {
		fmt.Println("FAIL")
		os.Exit(1)
	}
	fmt.Println("PASS")
}
