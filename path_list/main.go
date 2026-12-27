// Components of the graph DCG_S(P) (plane spanning paths) for the point sets of a file.
// Method: lists ALL spanning paths on n labelled points once, keeps for each set the plane
// ones and joins all matchings to which such a path is disjoint compatible. Exact integers.
//
// usage: go run -C path_list . FILE N K
// All sets of FILE, one per line, have N <= 8 points. The output ends with PASS if exactly K
// of the graphs are connected, and with FAIL otherwise.
package main

import (
	"bufio"
	"fmt"
	"math/bits"
	"os"
	"regexp"
	"strconv"
)

func main() {
	f, err := os.Open(os.Args[1])
	if err != nil {
		panic(err)
	}
	n, _ := strconv.Atoi(os.Args[2])
	want, _ := strconv.Atoi(os.Args[3])
	id := make([][]int, n) // number of the segment ij; a set of segments is a uint32
	var E [][2]int
	for i := range id {
		id[i] = make([]int, n)
	}
	for i := 0; i < n; i++ {
		for j := i + 1; j < n; j++ {
			id[i][j] = len(E)
			id[j][i] = len(E)
			E = append(E, [2]int{i, j})
		}
	}

	var P []uint32 // all spanning paths
	var rec func(last, first int, used, m uint32)
	rec = func(last, first int, used, m uint32) {
		if bits.OnesCount32(used) == n {
			if first < last { // each path once, not in both directions
				P = append(P, m)
			}
			return
		}
		for v := 0; v < n; v++ {
			if used>>v&1 == 0 {
				rec(v, first, used|1<<v, m|1<<id[last][v])
			}
		}
	}
	for v := 0; v < n; v++ {
		rec(v, v, 1<<v, 0)
	}

	type st struct{ sets, conn, iso int }
	R := map[int]*st{} // by number of hull points
	total, all, ok := 0, 0, true
	number := regexp.MustCompile(`-?\d+`)
	sc := bufio.NewScanner(f)
next:
	for sc.Scan() {
		total++
		s := number.FindAllString(sc.Text(), -1)
		if len(s) != 2*n {
			panic("wrong number of points")
		}
		X := make([]int64, n)
		Y := make([]int64, n)
		for i := range X {
			X[i], _ = strconv.ParseInt(s[2*i], 10, 64)
			Y[i], _ = strconv.ParseInt(s[2*i+1], 10, 64)
		}
		area := func(a, b, c int) int64 {
			return (X[b]-X[a])*(Y[c]-Y[a]) - (Y[b]-Y[a])*(X[c]-X[a])
		}
		or := func(a, b, c int) bool { return area(a, b, c) > 0 }
		for a := 0; a < n; a++ {
			for b := 0; b < a; b++ {
				for c := 0; c < b; c++ {
					if area(a, b, c) == 0 {
						fmt.Println("set", total, "has three collinear points")
						ok = false
						continue next
					}
				}
			}
		}
		cr := make([]uint32, len(E)) // segments that cross a segment
		h := map[int]bool{}          // hull points
		for a, e := range E {
			l, r := 0, 0
			for v := 0; v < n; v++ {
				if v != e[0] && v != e[1] {
					if or(e[0], e[1], v) {
						l++
					} else {
						r++
					}
				}
			}
			if l == 0 || r == 0 {
				h[e[0]] = true
				h[e[1]] = true
			}
			for b, g := range E {
				if e[0] == g[0] || e[0] == g[1] || e[1] == g[0] || e[1] == g[1] {
					continue
				}
				if or(e[0], e[1], g[0]) != or(e[0], e[1], g[1]) && or(g[0], g[1], e[0]) != or(g[0], g[1], e[1]) {
					cr[a] |= 1 << b
				}
			}
		}
		var B []uint32 // for each matching its segments and those that cross it
		var pm func(used, m uint32)
		pm = func(used, m uint32) {
			a := bits.TrailingZeros32(^used)
			if a >= n {
				bl := m
				for t := m; t != 0; t &= t - 1 {
					bl |= cr[bits.TrailingZeros32(t)]
				}
				B = append(B, bl)
				return
			}
			for b := a + 1; b < n; b++ {
				if used>>b&1 == 0 && cr[id[a][b]]&m == 0 {
					pm(used|1<<a|1<<b, m|1<<id[a][b])
				}
			}
		}
		pm(0, 0)
		p := make([]int, len(B))
		for i := range p {
			p[i] = i
		}
		find := func(x int) int {
			for p[x] != x {
				x = p[x]
			}
			return x
		}
	paths:
		for _, q := range P {
			for t := q; t != 0; t &= t - 1 {
				if cr[bits.TrailingZeros32(t)]&q != 0 {
					continue paths // the path is not plane
				}
			}
			first := -1
			for i, b := range B {
				if b&q == 0 {
					if first < 0 {
						first = find(i)
					} else {
						p[find(i)] = first
						first = find(first)
					}
				}
			}
		}
		size := make([]int, len(p))
		for i := range p {
			size[find(i)]++
		}
		c, single := 0, false
		for _, k := range size {
			if k > 0 {
				c++
			}
			if k == 1 {
				single = true
			}
		}
		if R[len(h)] == nil {
			R[len(h)] = &st{}
		}
		r := R[len(h)]
		r.sets++
		if c == 1 {
			r.conn++
			all++
		} else if single {
			r.iso++
		}
	}
	fmt.Println("points", n, "spanning paths listed", len(P), "sets", total)
	for k := 3; k <= n; k++ {
		if r := R[k]; r != nil {
			fmt.Printf("hull %d: sets %d connected %d disconnected with an isolated matching %d disconnected without one %d\n", k, r.sets, r.conn, r.iso, r.sets-r.conn-r.iso)
		}
	}
	fmt.Println("connected sets", all, "expected", want)
	if ok && all == want {
		fmt.Println("PASS")
	} else {
		fmt.Println("FAIL")
		os.Exit(1)
	}
}
