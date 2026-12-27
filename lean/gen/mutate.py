# Mutation tests. usage: python mutate.py <name> <IN.lean> <OUT.lean>
# Writes a copy with the changes of the mutation <name>; the copy must fail to compile, and only the
# theorems named here may lose their proofs.
import sys
M = {
    # one point moved across a side of the hull; one tree edge of the 10-gon changed;
    # one edge of the first matching of the 8-gon changed
    "small": [
        ("![(0, 0), (12, 0), (6, 12), (5, 1), (8, 5), (3, 5)]", "![(0, 0), (12, 0), (6, 12), (5, -1), (8, 5), (3, 5)]"),
        None, None],
    # 3 replaced by 2 in the counting hypothesis of the general criterion and of its core
    "cut": [("(hV : (3 : \u2124) \u2264", "(hV : (2 : \u2124) \u2264")],
    # one block fewer in the cyclic case; the last inner point farther from its side
    "circle": [("9 \u2264 k", "8 \u2264 k"), ("- 1 / 8", "- 1 / 4")],
}


def first_edge(s, name):
    # change the second end of the first listed edge of the named list
    i = s.index("def %s :" % name)
    i = s.index("[(", s.index(":= [", i) + 4)
    j = s.index(")", i)
    a, b = s[i + 2:j].split(", ")
    c = next(x for x in "3456" if x not in (a, b))
    print("  %s: edge (%s, %s) -> (%s, %s)" % (name, a, b, a, c))
    return s[:i + 2] + a + ", " + c + s[j:]


name, src, dst = sys.argv[1:]
s = open(src, encoding="utf-8").read()
print("mutation", name)
for r in M[name]:
    if r:
        assert s.count(r[0]) > 0
        print(ascii("  %s -> %s (%d places)" % (r[0], r[1], s.count(r[0]))))
        s = s.replace(*r)
if name == "small":
    s = first_edge(first_edge(s, "cert10"), "mats8")
open(dst, "w", encoding="utf-8", newline="\n").write(s)
