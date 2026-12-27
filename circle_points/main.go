// Diameter of the graph DCG_S(P) (plane spanning paths) for a double circle on 2n points
// that is given by integer coordinates; the program tests that they are a double circle.
// Method: an exhaustive search for a common path for every pair (M, M') where M runs through
// one matching of each orbit of the 2n symmetries of the crossings (rotations and
// reflections); then all distances by breadth-first search.
//
// usage: go run -C circle_points . [convex] n1 n2 ...    (n at most 8)
// With "convex" the points q_j are moved outwards to convex position, and the test for the
// double circle is left out. The output ends with PASS if every diameter is 2, else FAIL.
package main

import (
	"fmt"
	"math/bits"
	"os"
	"sync"
	"sync/atomic"
)

type mask [2]uint64 // a set of segments

func (a mask) or(b mask) mask     { return mask{a[0] | b[0], a[1] | b[1]} }
func (a mask) andnot(b mask) mask { return mask{a[0] &^ b[0], a[1] &^ b[1]} }
func (a mask) and(b mask) mask    { return mask{a[0] & b[0], a[1] & b[1]} }
func (a mask) cnt() int           { return bits.OnesCount64(a[0]) + bits.OnesCount64(a[1]) }
func bit(i int) mask {
	var m mask
	m[i>>6] = 1 << (i & 63)
	return m
}

var N int          // number of points; p_j has the number 2j, q_j the number 2j+1
var pt [][2]int64  // coordinates
var id [16][16]int // number of a segment
var ends [][2]int  // its ends
var crs []mask     // the segments that cross it
var inc [16]mask   // the segments at a point

func orient(a, b, c [2]int64) int {
	v := (b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0])
	if v > 0 {
		return 1
	}
	if v < 0 {
		return -1
	}
	return 0
}
func cross(a, b, c, d int) bool {
	if a == c || a == d || b == c || b == d {
		return false
	}
	return orient(pt[a], pt[b], pt[c]) != orient(pt[a], pt[b], pt[d]) && orient(pt[c], pt[d], pt[a]) != orient(pt[c], pt[d], pt[b])
}

// setup: p_j = (8j, 8j^2) lie on a parabola, q_j is near the middle of the side p_j p_(j+1),
// inside the polygon for the double circle, outside for convex position.
func setup(n int, convex bool) {
	N = 2 * n
	pt = nil
	for j := int64(0); j < int64(n); j++ {
		in, last := int64(2), int64(1)
		if convex {
			in, last = -2, -1
		}
		pt = append(pt, [2]int64{8 * j, 8 * j * j})
		if j < int64(n)-1 {
			pt = append(pt, [2]int64{8*j + 4, 8*j*j + 8*j + 4 + in})
		} else {
			pt = append(pt, [2]int64{4 * j, 4*j*j - last}) // the side p_(n-1) p_0 is above
		}
	}
	for i := 0; i < N; i++ {
		for j := 0; j < i; j++ {
			for k := 0; k < j; k++ {
				if orient(pt[i], pt[j], pt[k]) == 0 {
					panic("three points on a line")
				}
			}
		}
	}
	for j := 0; j < n && !convex; j++ { // the definition of a double circle
		a, q, b := 2*j, 2*j+1, (2*j+2)%N
		if orient(pt[a], pt[b], pt[q]) != 1 {
			panic("q_j outside")
		}
		for k := 0; k < N; k++ {
			if k == a || k == q || k == b {
				continue
			}
			if orient(pt[a], pt[b], pt[k]) != 1 || orient(pt[a], pt[q], pt[k]) == orient(pt[a], pt[q], pt[b]) || orient(pt[q], pt[b], pt[k]) == orient(pt[q], pt[b], pt[a]) {
				panic("not a double circle")
			}
		}
	}
	ends, inc = nil, [16]mask{}
	for a := 0; a < N; a++ {
		for b := a + 1; b < N; b++ {
			id[a][b] = len(ends)
			id[b][a] = len(ends)
			ends = append(ends, [2]int{a, b})
		}
	}
	crs = make([]mask, len(ends))
	for i, e := range ends {
		inc[e[0]] = inc[e[0]].or(bit(i))
		inc[e[1]] = inc[e[1]].or(bit(i))
		for j, f := range ends {
			if cross(e[0], e[1], f[0], f[1]) {
				crs[i] = crs[i].or(bit(j))
			}
		}
	}
	for g := 0; g < N; g++ { // test that the symmetries keep crossings
		for i, e := range ends {
			for j, f := range ends {
				x := crs[i].and(bit(j)).cnt() > 0
				i2, j2 := id[sym(g, e[0])][sym(g, e[1])], id[sym(g, f[0])][sym(g, f[1])]
				if x != (crs[i2].and(bit(j2)).cnt() > 0) {
					panic("symmetry")
				}
			}
		}
	}
}

// sym applies symmetry g to the point x: n rotations, then n reflections.
func sym(g, x int) int {
	if g < N/2 {
		return (x + 2*g) % N
	}
	return ((2*g-x)%N + N) % N
}

// dfs extends the path, which ends in cur, through all points of unv; avail are the
// segments still allowed between these points.
func dfs(cur int, unv uint32, avail mask, path *[]int) bool {
	if unv == 0 {
		return true
	}
	ones := 0 // points with one segment left: at most one, the end of the path
	for u := unv; u != 0; u &= u - 1 {
		d := avail.and(inc[bits.TrailingZeros32(u)]).cnt()
		if d == 0 {
			return false
		}
		if d == 1 {
			ones++
			if ones > 1 {
				return false
			}
		}
	}
	rest := avail.andnot(inc[cur])
	for u := unv; u != 0; u &= u - 1 {
		v := bits.TrailingZeros32(u)
		s := id[cur][v]
		if avail[s>>6]>>(s&63)&1 == 0 {
			continue
		}
		*path = append(*path, v)
		if dfs(v, unv&^(1<<v), rest.andnot(crs[s]), path) {
			return true
		}
		*path = (*path)[:len(*path)-1]
	}
	return false
}

// hpath returns a plane spanning path with segments of avail, or nil if there is none.
func hpath(avail mask) []int {
	all := uint32(1)<<N - 1
	low := uint32(0) // points with one allowed segment are ends of the path
	for v := 0; v < N; v++ {
		d := avail.and(inc[v]).cnt()
		if d == 0 {
			return nil
		}
		if d == 1 {
			low |= 1 << v
		}
	}
	if bits.OnesCount32(low) > 2 {
		return nil
	}
	starts := all
	if low != 0 {
		starts = low & -low
	}
	for ; starts != 0; starts &= starts - 1 {
		v := bits.TrailingZeros32(starts)
		p := []int{v}
		if dfs(v, all&^(1<<v), avail, &p) {
			return p
		}
	}
	return nil
}

// verify reads the points, the path and the matchings only.
func verify(p []int, M ...[]int) {
	seen := map[int]bool{}
	for _, v := range p {
		seen[v] = true
	}
	if len(p) != N || len(seen) != N {
		panic("not spanning")
	}
	for i := 0; i+1 < N; i++ {
		for j := 0; j < i; j++ {
			if cross(p[i], p[i+1], p[j], p[j+1]) {
				panic("path crosses itself")
			}
		}
		for _, m := range M {
			for a, b := range m {
				if a < b && (cross(p[i], p[i+1], a, b) || (p[i] == a && p[i+1] == b) || (p[i] == b && p[i+1] == a)) {
					panic("path against matching")
				}
			}
		}
	}
}

// matchings lists all plane perfect matchings, each as the partner of every point.
func matchings() [][]int {
	var Ms [][]int
	cur := make([]int, N)
	for i := range cur {
		cur[i] = -1
	}
	var gen func(bad mask)
	gen = func(bad mask) {
		a := 0
		for a < N && cur[a] >= 0 {
			a++
		}
		if a == N {
			Ms = append(Ms, append([]int{}, cur...))
			return
		}
		for b := a + 1; b < N; b++ {
			s := id[a][b]
			if cur[b] < 0 && bad.and(bit(s)).cnt() == 0 {
				cur[a], cur[b] = b, a
				gen(bad.or(crs[s]))
				cur[a], cur[b] = -1, -1
			}
		}
	}
	gen(mask{})
	return Ms
}

// diameter returns the diameter, or -1 if the graph is disconnected.
func diameter(n int, Ms [][]int) (diam, orbits, edges int) {
	K := len(Ms)
	key := func(m []int) string {
		b := make([]byte, N)
		for i, x := range m {
			b[i] = byte(x)
		}
		return string(b)
	}
	idx := map[string]int{}
	for i, m := range Ms {
		idx[key(m)] = i
	}
	img := make([][]int, N) // img[g][i]: the image of matching i under symmetry g
	for g := range img {
		img[g] = make([]int, K)
		for i, m := range Ms {
			x := make([]int, N)
			for a, b := range m {
				x[sym(g, a)] = sym(g, b)
			}
			j, ok := idx[key(x)]
			if !ok {
				panic("image")
			}
			img[g][i] = j
		}
	}
	var full mask
	for i := range ends {
		full = full.or(bit(i))
	}
	ok := make([]mask, K) // the segments allowed for a matching
	for i, m := range Ms {
		f := mask{}
		for a, b := range m {
			if a < b {
				f = f.or(crs[id[a][b]]).or(bit(id[a][b]))
			}
		}
		ok[i] = full.andnot(f)
	}
	var reps []int // the first matching of each orbit
	for i := 0; i < K; i++ {
		r := true
		for g := 0; g < N; g++ {
			if img[g][i] < i {
				r = false
			}
		}
		if r {
			reps = append(reps, i)
		}
	}
	rows := make([][]uint64, len(reps))
	var next int64
	var wg sync.WaitGroup
	for t := 0; t < 2; t++ { // two threads
		wg.Add(1)
		go func() {
			defer wg.Done()
			for {
				r := int(atomic.AddInt64(&next, 1)) - 1
				if r >= len(reps) {
					return
				}
				i := reps[r]
				row := make([]uint64, (K+63)/64)
				for j := 0; j < K; j++ {
					if j == i {
						continue
					}
					if p := hpath(ok[i].and(ok[j])); p != nil {
						verify(p, Ms[i], Ms[j])
						row[j>>6] |= 1 << (j & 63)
					}
				}
				rows[r] = row
			}
		}()
	}
	wg.Wait()
	adj := make([][]uint64, K)
	for r, i := range reps {
		for g := 0; g < N; g++ {
			k := img[g][i]
			if adj[k] == nil {
				adj[k] = make([]uint64, (K+63)/64)
				for j := 0; j < K; j++ {
					if rows[r][j>>6]>>(j&63)&1 == 1 {
						x := img[g][j]
						adj[k][x>>6] |= 1 << (x & 63)
					}
				}
			}
		}
	}
	has := func(i, j int) bool { return adj[i][j>>6]>>(j&63)&1 == 1 }
	for i := 0; i < K; i++ {
		for j := 0; j < i; j++ {
			if has(i, j) != has(j, i) {
				panic("not symmetric")
			}
			if has(i, j) {
				edges++
			}
		}
	}
	for _, i := range reps {
		dist := make([]int, K)
		for j := range dist {
			dist[j] = -1
		}
		dist[i] = 0
		q := []int{i}
		for len(q) > 0 {
			x := q[0]
			q = q[1:]
			for j := 0; j < K; j++ {
				if dist[j] < 0 && has(x, j) {
					dist[j] = dist[x] + 1
					q = append(q, j)
				}
			}
		}
		for _, d := range dist {
			if d < 0 {
				return -1, len(reps), edges
			}
			diam = max(diam, d)
		}
	}
	return diam, len(reps), edges
}

func main() {
	convex, good := false, true
	for _, a := range os.Args[1:] {
		if a == "convex" {
			convex = true
			continue
		}
		var n int
		fmt.Sscan(a, &n)
		if n < 3 || n > 8 {
			panic("n must be between 3 and 8")
		}
		setup(n, convex)
		Ms := matchings()
		d, orbits, edges := diameter(n, Ms)
		fmt.Print("n ", n, " matchings ", len(Ms), " orbits ", orbits, " adjacent pairs ", edges)
		if d < 0 {
			fmt.Println(" DISCONNECTED")
		} else {
			fmt.Println(" connected, diameter", d)
		}
		good = good && d == 2
	}
	if !good {
		fmt.Println("FAIL")
		os.Exit(1)
	}
	fmt.Println("PASS")
}
