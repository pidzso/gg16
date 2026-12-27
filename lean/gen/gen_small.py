# Certificates for SmallSets.lean, exact integer arithmetic only.
# usage: python gen_small.py <SmallSets.lean>          rewrite the block between the markers BEGIN DATA and END DATA
#        python gen_small.py <SmallSets.lean> check    compare the block with the generated one, change nothing
import sys, itertools


def orient(a, b, c):
    return (b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0])


def cross(P, e, f):
    a, b, c, d = P[e[0]], P[e[1]], P[f[0]], P[f[1]]
    return orient(a, b, c)*orient(a, b, d) < 0 and orient(c, d, a)*orient(c, d, b) < 0


def matchings(P, rem, acc):
    # same order as the function pms of the Lean file
    if not rem:
        return [acc]
    a, rest, out = rem[0], rem[1:], []
    for b in rest:
        if not any(cross(P, e, (a, b)) for e in acc):
            out += matchings(P, [c for c in rest if c != b], [(a, b)]+acc)
    return out


def comp0(n, E):
    par, order, todo = {0: None}, [], [0]
    while todo:
        u = todo.pop(0)
        for a, b in E:
            for s, t in ((a, b), (b, a)):
                if s == u and t not in par:
                    par[t] = u
                    order.append((u, t))
                    todo.append(t)
    return order if len(par) == n else None


def common_tree(P, L, K):
    n = len(P)
    A = [e for e in itertools.combinations(range(n), 2)
         if e not in L and e not in K and not any(cross(P, e, f) for f in L+K)]

    def rec(rest, acc):
        if comp0(n, acc+rest) is None:
            return None
        if not rest:
            return comp0(n, acc)
        e, r = rest[0], rest[1:]
        t = rec([f for f in r if not cross(P, e, f)], [e]+acc)
        if t is None and any(cross(P, e, f) for f in r):
            t = rec(r, acc)
        return t
    T = rec(A, [])
    if T is not None:
        check(P, L, T)
        check(P, K, T)
    return T


def check(P, M, T):
    s = {frozenset(e) for e in T}
    assert len(s) == len(P)-1 and comp0(len(P), T) is not None
    assert not s & {frozenset(e) for e in M}
    assert not any(cross(P, e, f) for e in T for f in T+M)


def spanning(m, adj, root):
    seen, out, todo = {root}, [], [root]
    while todo:
        u = todo.pop(0)
        for v in range(m):
            if v not in seen and (u, v) in adj:
                seen.add(v)
                todo.append(v)
                out.append((v, u, adj[u, v]))
    return sorted(seen), out


def edges(E):
    return "[" + ", ".join("(%d, %d)" % e for e in E) + "]"


def wrap(s):
    out, line = [], ""
    for w in s.split("), "):
        w += "" if w.endswith("]") else "), "
        if len(line+w) > 90:
            out.append(line.rstrip())
            line = ""
        line += w
    return "\n    ".join(out+[line])


def show_mats(name, n, M):
    return "def %s : List (List (Fin %d \u00d7 Fin %d)) := [\n  %s]\n" % (name, n, n, ",\n  ".join(edges(L) for L in M))


def show_cert(name, n, C):
    return "def %s : List (\u2115 \u00d7 \u2115 \u00d7 List (Fin %d \u00d7 Fin %d)) := [\n  %s]\n" % (
        name, n, n, ",\n  ".join("(%d, %d, %s)" % (v, u, edges(T)) for v, u, T in C))


def tree_graph(P):
    M = matchings(P, list(range(len(P))), [])
    adj = {}
    for i, j in itertools.combinations(range(len(M)), 2):
        T = common_tree(P, M[i], M[j])
        if T:
            adj[i, j] = adj[j, i] = T
    return M, adj


def main():
    out = []
    S = [(0, 0), (12, 0), (6, 12), (5, 1), (8, 5), (3, 5)]
    assert all(orient(*t) for t in itertools.combinations(S, 3))
    M = matchings(S, list(range(6)), [])
    adj = {}
    for s in ((0, 1, 2, 4, 3, 5), (0, 1, 3, 4, 2, 5), (3, 0, 2, 1, 4, 5), (3, 5, 2, 0, 1, 4)):
        T = list(zip(s, s[1:]))
        cl = [i for i, L in enumerate(M) if not any(set(e) == set(f) or cross(S, e, f) for e in T for f in L)]
        assert not any(cross(S, e, f) for e in T for f in T)
        print("path", s, "serves", [sorted(M[i]) for i in cl])
        for i, j in itertools.permutations(cl, 2):
            adj.setdefault((i, j), T)
    seen, C = spanning(len(M), adj, 0)
    print("six points: matchings", len(M), "reached", len(seen))
    assert len(M) == len(seen) == 11
    out += [show_mats("matsS", 6, M), show_cert("certS", 6, C)]
    for n in (6, 8, 10):
        P = [(i, i*i) for i in range(n)]
        M, adj = tree_graph(P)
        left, comps, certs = set(range(len(M))), [], []
        while left:
            seen, C = spanning(len(M), adj, min(left))
            left -= set(seen)
            comps.append(seen)
            certs.append(C)
        print("convex", n, "matchings", len(M), "adjacent pairs", len(adj)//2, "components", [len(c) for c in comps])
        out.append(show_mats("mats%d" % n, n, M))
        if n < 10:
            out.append("/-- All pairs. -/\ndef pairs%d : List (Fin %d \u00d7 Fin %d) :=\n  %s\n" % (
                n, n, n, wrap(edges(itertools.combinations(range(n), 2)))))
        if n == 8:
            for k, (c, C) in enumerate(sorted(zip(comps, certs), key=lambda t: -len(t[0]))):
                print("  component", k, c)
                out.append("def cls8_%d : List \u2115 := %s\n" % (k, c))
                out.append(show_cert("cert8_%d" % k, n, C))
        if n == 10:
            assert len(comps) == 1
            out.append(show_cert("cert10", n, certs[0]))
    block = "\n" + "\n".join(out) + "\n"
    name = sys.argv[1]
    s = open(name, encoding="utf-8").read()
    a, b = "/-! BEGIN DATA -/\n", "/-! END DATA -/\n"
    i, j = s.index(a)+len(a), s.index(b)
    if len(sys.argv) > 2:
        print("data block equal:", s[i:j] == block)
        sys.exit(0 if s[i:j] == block else 1)
    open(name, "w", encoding="utf-8", newline="\n").write(s[:i]+block+s[j:])
    print("data block written")


main()
