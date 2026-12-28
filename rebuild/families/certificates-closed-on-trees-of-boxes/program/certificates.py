"""certificates.py: a certificate out of its Lean text, and the polynomials of its unknowns by whole-number arithmetic (the same functions as in the folder checks-of-certificates-by-a-size-test)"""
import sys, os, re
HERE = os.path.dirname(os.path.abspath(__file__)); sys.dont_write_bytecode = True; sys.path.insert(0, HERE)
import forms as F, taylor as T, check as E
S = 64; KITS = {}


def kits(W, n=12):
    if W not in KITS: KITS[W] = [T.mk_kit(g, S, W) for g in range(n + 1)]
    return KITS[W]


def tm(KK, x, s):
    return tuple(T.PM(sum(a << (KK.L.w * T.pexp(KK.L, t)) for a, t in zip(cs, T.monos(KK.L.D))) << s, 0, sum(map(abs, cs)) << s) for cs in x)


ints = lambda s: [int(x) for x in re.findall(r'-?\d+', s)]


def cert(t, i):
    """certificate number i of the text t: centre, half widths, radii, polynomials of the unknowns, degrees"""
    g = lambda n: re.search(r'(?ms)^(?:noncomputable )?def c%d_%s : [^\n]*? := (.*?)(?=^\S)' % (i, n), t).group(1)
    W, cd, b, sx = map(int, re.search(r'\(ctN \(pos (\d+) (\d+) \d+ \d+\) (\d+) (\d+)\)', g('X')).groups()); assert sx == 20
    n = len(T.monos(kits(W)[cd].L.D)); o = 1 << (b - 1); q = (1 << b) - 1; dg = lambda v: [((v >> (b * j)) & q) - o for j in range(n)]
    v = ints(g('Xn')); X = [[dg(v[j]), dg(v[j + 1])] for j in range(0, len(v), 2)]
    k = r'(?:[\w.]*?)K(\d+) ' * 4; c = re.search(r'(?m)^theorem c%d_ok : [\w.]+ %s' % (i, k), t) or re.search(r'(?m)^noncomputable def c%d_ck : Bool := [\w.]+ %s' % (i, k), t)
    return dict(pc=ints(g('pc')), h=ints(g('h')), rad=ints(g('rR')) + ints(g('rI')), X=X, W=W, cfg=list(map(int, c.groups())))


def polys(c, nu):
    """polynomials of degree 4 for the nu unknowns, rounded, each with its distance to the Taylor model of the certificate"""
    gR, gM, cd, yd = c['cfg']; Ks = kits(c['W']); KM, KC, KR = Ks[gM], Ks[cd], Ks[gR]
    XR = [T.csan(KR, T.ccast(KC, KR, tm(KC, x, 20))) for x in c['X']]; g = E.envMof(KR, KM, nu, c['pc'], c['h'], c['rad'][:nu], c['rad'][nu:], XR); P = []
    for j in range(nu):
        q = []; r = []
        for z in g[3 + j]:
            d = T.digits(KM, z); cs = [d[t] if isinstance(d, dict) else d[i] for i, t in enumerate(F.MON4)]
            v = sum(a << (KM.L.w * T.pexp(KM.L, t)) if a >= 0 else -((-a) << (KM.L.w * T.pexp(KM.L, t))) for a, t in zip(cs, F.MON4)); q.append(cs); r.append(T.mag1(KM, T.psub(KM, z, T.mkTM(KM, v, 0))))
        P.append((q[0], q[1], r[0], r[1]))
    return P
