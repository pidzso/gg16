# Exact check, independent of the Lean files, of the double circles of `model` for 3 <= n <= 9:
# every clause of IsDoubleCircle, and the crossing rule of the label model on all pairs of segments;
# then the matchings U and V for n = 18, 20, 22, ..., 30 (perfect, plane in the label model).
from fractions import Fraction as F
from itertools import combinations


def orient(a, b, c):
    return (b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0])


def meet(a, b, c, d):
    # common point of the open segments, by solving for the parameters
    ux, uy, vx, vy = b[0]-a[0], b[1]-a[1], d[0]-c[0], d[1]-c[1]
    det = ux*vy - uy*vx
    if det == 0:
        return False
    s = ((c[0]-a[0])*vy - (c[1]-a[1])*vx) / F(det)
    t = ((c[0]-a[0])*uy - (c[1]-a[1])*ux) / F(det)
    return 0 < s < 1 and 0 < t < 1


def model(n):
    P = []
    for j in range(n):
        P.append((F(j), F(j*j)))
        P.append((j+F(1, 2), j*j+j+F(3, 4)) if j < n-1 else (F(n-1, 2), F((n-1)**2, 2)-F(1, 8)))
    return P


def hull(n, a, b):
    return a % 2 == b % 2 == 0 and (b-a) % (2*n) in (2, 2*n-2)


def label(n, a, b, c, d):
    return not hull(n, a, b) and not hull(n, c, d) and (a < c < b) != (a < d < b)


for n in range(3, 10):
    P = model(n)
    N = 2*n
    assert all(orient(P[i], P[j], P[k]) > 0 for i, j, k in combinations(range(0, N, 2), 3))
    for a in range(0, N, 2):
        b, c = a+1, (a+2) % N
        assert all(orient(P[a], P[c], P[z]) > 0 for z in range(1, N, 2))
        assert all(orient(P[a], P[b], P[z]) > 0 < orient(P[b], P[c], P[z]) for z in range(N) if z not in (a, b, c))
    t = 0
    for (a, b), (c, d) in combinations(list(combinations(range(N), 2)), 2):
        if len({a, b, c, d}) == 4:
            t += 1
            assert meet(P[a], P[b], P[c], P[d]) == label(n, a, b, c, d)
    print("n =", n, "double circle: yes; pairs of segments compared:", t)
for n in range(18, 31):
    k, N = n//2, 2*n
    U = [e for i in range(k) for e in ((4*i, 4*i+3), (4*i+1, 4*i+2))] + [(v, v+1) for v in range(4*k, N, 2)]
    V = [e for i in range(k) for e in ((4*i+1, (4*i+4) % N), (4*i+2, 4*i+3))] + [(v, (v+1) % N) for v in range(4*k+1, N, 2)]
    for M in (U, V):
        assert sorted(v for e in M for v in e) == list(range(N))
        assert not any(label(n, *sorted(e), *sorted(f)) for e, f in combinations(M, 2))
print("U and V are plane perfect matchings for n = 18, ..., 30")
