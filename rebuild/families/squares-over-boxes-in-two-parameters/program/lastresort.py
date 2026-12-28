"""lastresort.py: one more test (L of squares13) where none of the three coefficients of the equation can be inverted safely, near their common zero s = -|A3 / A2|, v = |A3|."""
import squares13 as E13, squares16 as E, texts16 as X
from plain import size
K8, FK = E.kill8, X.fkx; U = E.UNIT; LIM = 0.1
def rel(c, f):
    """relative variation of f over the box and the square"""
    return (E.boxl(c, f) + E.slot(c, f) + f[2]) / max(1.0, size(E.cv(E.TK.cen(f))) * E.T)
def flat(c, g): return min(rel(c, g[k]) for k in ("E1", "E2", "E3")) > LIM
def kill8(c, j):
    k = K8(c, j)
    if k: return k
    n = c.nums(j); g = E.gtm(c, j)
    return E13.killL(c, n, g, j) if flat(c, g) else None
E.kill8 = kill8; E.V5.kill5 = kill8
def fkx(k):
    if k[1] != "L": return FK(k)
    ps, ns, gp, ex = k[2]; fu = lambda x: str(x // U); fc, fp = X.fcand, X.fpt; assert all(x % U == 0 for x in ns) and all(q[1] % U == 0 for q in ps)
    pq = lambda q: "Tl." + q[0] if len(q) == 1 else "(Tl.f %s)" % fp(q[1]) if q[0] == "f" else "(Tl.h %s %s %s)" % (fp(q[1]), fu(q[2]), fu(q[3])); iv = "Tl.z Tl.z" if ex is None else "%s %s" % (fc(ex[0]), fc(ex[1]))
    return "(Tn.L %s %s %s %s)" % (" ".join("%s %s" % (fc(q[0]), fu(q[1])) for q in ps), " ".join(fu(x) for x in ns), iv, " ".join(pq(q) for q in gp))
X.fkx = fkx
