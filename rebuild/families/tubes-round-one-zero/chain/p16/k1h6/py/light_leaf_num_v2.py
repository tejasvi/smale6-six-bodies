import sys, os, json, math, random, time
import numpy as np
_a = list(sys.argv); os.environ.setdefault('DI', '5'); sys.argv = [_a[0], 'x', 'x', '0', '0', 'NONE']
sys.path.insert(0, '@ROOT@/p16/k1h6/py')
import full_lift_v20 as FL
sys.argv = _a
D = FL.DL.D; SZ, EL = D.SZ, D.EL; M125 = D.M125; V9 = FL.PROGS['std'][0]; NV = 64
VV = np.array([[math.cos(2 * math.pi * k / NV), math.sin(2 * math.pi * k / NV)] for k in range(NV)]); MAR = float(os.environ.get('MAR', '.03'))
def lo(z):
    r0, r1, i0, i1 = z.real.min(), z.real.max(), z.imag.min(), z.imag.max(); e = MAR * max(r1 - r0, i1 - i0) + 1e-9 * (abs(r0) + abs(i0)); r0 -= e; r1 += e; i0 -= e; i1 += e; a, b = VV[:, 0], VV[:, 1]
    return np.minimum(a * r0, a * r1) - np.maximum(b * i0, b * i1)
def mono(l, p, q): return np.where(l >= 0, l * p, l * q)
class Row:
    def __init__(s, j, sg, X, Q, A, op, g, S0, S1, S2):
        s.j, s.sg = j, sg; s.raw = (X, Q, A, op, g, S0, S1, S2); s.pvs = {}
        m = max(np.abs(X).max(), 1e-300); s.t0 = np.abs(A.real) / op.real if j == 0 else None; s.sc = 1. if j == 0 else np.abs(A).mean() / np.abs(op).mean(); s.R = {}
        for k in ('R1', 'R1q'):
            if k == 'R1q' and not (np.abs(X).min() > .02 * m and np.abs(X / X[62] - 1).max() < 1.5): continue
            x, q = (X / m, Q / m) if k == 'R1' else (np.ones(len(X), complex), Q / X)
            if j == 0: s.R[k] = (lo(x), lo(-q * s.t0 ** 3 * np.abs(A.real)), lo(q * s.t0 ** 3 * np.abs(A.real)))
            else: s.R[k] = (lo(x), lo(-q * A * s.sc ** 3), lo(-q * op * s.sc ** 4))
    def pivot(s, pv):
        X, Q, A, op, g, S0, S1, S2 = s.raw; d = (None, g, S0, S1, S2)[pv]
        if d is None: d = np.ones(len(g), complex) * max(np.abs(z).max() for z in (g, S0, S1, S2))
        elif np.abs(d).min() == 0 or np.abs(d / d[62] - 1).max() > .95: return False
        g, S0, S1, S2 = [z / d for z in (g, S0, S1, S2)]
        if s.j == 0:
            t0 = s.t0; q = (g / op.real, S0, S1 * t0, S2 * t0 ** 2); n = max(max(np.abs(z).max() for z in q), 1e-300); q = [z / n for z in q]; s.g = lo(q[0]); s.Sm = [lo(-z) for z in q[1:]]; s.Sp = [lo(z) for z in q[1:]]
        else:
            sc = s.sc; q = [-A * S0, (g - op * S0 - A * S1) * sc, (-op * S1 - A * S2) * sc ** 2, -op * S2 * sc ** 3]; n = max(max(np.abs(z).max() for z in q), 1e-300); s.e = [lo(z / n) for z in q]
        return True
    def val(s, k, a, b):
        if s.j == 0:
            if s.sg < 0 and a < 1 < b: return None
            f0, f1 = (a + 1, b + 1) if s.sg > 0 else (1 - b, 1 - a) if b <= 1 else (a - 1, b - 1)
            neg = s.sg < 0 and b <= 1
            if k != 'E': x, qm, qp = s.R[k]; return x + mono(qp if neg else qm, a ** 3 * f0, b ** 3 * f1)
            Z = s.Sp if neg else s.Sm; return mono(s.g, a, b) + mono(Z[0], f0, f1) + mono(Z[1], a * f0, b * f1) + mono(Z[2], a * a * f0, b * b * f1)
        if k != 'E': x, q3, q4 = s.R[k]; return x + mono(q3, a ** 3, b ** 3) + mono(q4, a ** 4, b ** 4)
        return s.e[0] + mono(s.e[1], a, b) + mono(s.e[2], a * a, b * b) + mono(s.e[3], a ** 3, b ** 3)
    def tail(s, a):
        if s.j == 0:
            if s.sg < 0 and a < 1: return False
            f = a + s.sg; Z = s.Sm; h = Z[2].copy(); ok = h >= 0; h = h * a + Z[1]; ok &= h >= 0; h = h * a + Z[0]; ok &= h >= 0; ok &= h + s.g >= 0; return bool((ok & (s.g * a + f * h > 1e-9)).any())
        h = s.e[3].copy(); ok = h >= 0
        for c in (s.e[2], s.e[1]): h = h * a + c; ok &= h >= 0
        return bool((ok & (h * a + s.e[0] > 1e-9)).any())
    def cover(s, nmax=30):
        best = (False, 0, -1., [])
        for pv in range(5):
            if not s.pivot(pv): continue
            r = s.cov1(nmax)
            if r[0]: return r[:3] + (r[3] + ['pv%d' % pv],)
            if r[2] > best[2]: best = r
        return best
    def cov1(s, nmax):
        a = 0.; n = 0; ks = []
        while n < nmax:
            if s.tail(a): return True, n + 1, a, ks + ['tail']
            best = (a, None)
            for k in list(s.R) + ['E']:
                lim = 1. if s.j == 0 and s.sg < 0 and a < 1 else max(a * 1e4, 1e6); x = min(a * 1.002 if a else 1e-9, lim); v = s.val(k, a, x)
                if v is None or not (v > 1e-9).any(): continue
                y = lim; v = s.val(k, a, y)
                if (v > 1e-9).any(): x = y
                else:
                    for _ in range(40):
                        m = math.sqrt(x * y)
                        if (s.val(k, a, m) > 1e-9).any(): x = m
                        else: y = m
                if x > best[0]: best = (x, k)
            if best[1] is None: return False, n, a, ks
            a = best[0]; ks.append(best[1]); n += 1
        return False, n, a, ks
def values(b, sgn):
    P = []
    for z in b.e14: q, e = D.poly(z); P.append(M125 @ q)
    st21 = SZ.steps(sgn)[:21]; vals = []
    for i in range(125):
        v = {k: complex(P[k][i]) for k in range(14)}; EL.run_pt(st21, v)
        if i == 0: fm = V9.choose({n: v[q] for q, n in enumerate(V9.C0 + V9.BASE)}); st, pg = V9.steps(sgn, fm + (1, 1), (0, 0))
        EL.run_pt(st[21:], v); vals.append(v)
    names = {n: q for q, n in enumerate(V9.C0 + V9.BASE)}; ix = lambda n: pg.ix[n] if n in pg.ix else names[n]
    return lambda n: np.array([complex(v[ix(n)]) for v in vals])
def rows(g):
    mu, kap, ell, H, th, Yh, Nk, op, r2, r3, y2, e3, f3_, X2r, a3, r, k_, f3 = [g(n) for n in 'mu kap ell H th Yh Nk op r2 r3 y2 e3 f3 X2r a3 r k f3s'.split()]; y3 = g('y3g') if False else g('y3')
    E5 = 1 + r2 * e3 * y2 + r3 * f3_ * y3; m5h = mu * kap; PP = Yh + kap * E5; PU = PP * kap * (1 + X2r + r3 * a3); FY = kap * (((ell + Yh) + f3) - (r * k_) * ((ell + Yh) - f3)); out = []; mi = (np.abs(m5h).min() / np.abs(m5h).max(), np.abs(H).min() / np.abs(H).max(), np.abs(m5h).max())
    for j in (0, 1, 2):
        Om, FS, al2, al3 = g('Om_%d' % j), g('FS_%d' % j), g('a2_%d' % j), g('a3_%d' % j)
        for sg, t in ((1, 'p'), (-1, 'm')):
            A = sg * al3; G = g('Gp_%d%s' % (j, t)); OFF = Om * (PP - A * Yh); c = 3 * th * ell * Nk ** 2 * al2 ** 3
            out.append(((j, sg), Row(j, sg, (OFF * H) ** 3, (Nk * al2) ** 3 * ell ** 2 * m5h, A, op, OFF ** 2 * Om * G, 3 * th * OFF ** 2 * FS * H ** 2, c * PU, c * FY)))
    return out, mi
def test(rec, path, sgn, W):
    D.setw(int(W)); b = D.Box(FL.DL.full(rec, W), [[int(x), int(y)] for x, y in path], sgn, None, 0)
    if b.kind: return True, [], 'old ' + b.kind
    if b.e14 is None: return False, ['no registers'], b.why
    try: g = values(b, sgn); R, mi = rows(g)
    except Exception as ex: return False, ['run ' + type(ex).__name__], b.why
    op = []; seg = 0
    for q, w in R:
        ok, n, a, ks = w.cover(); seg += n
        if not ok: op.append('%d%+d@%.3g' % (q[0], q[1], a))
    return not op, op, 'm5 %.2g H %.2g |m5| %.1e segs %d' % (mi + (seg,))
if __name__ == '__main__':
    """light_leaf_num_v1.py STUBS.jsonl RECS.jsonl K N OUT DEPTH MAXBOX: one stuck piece of every line K mod N: tree of new leaves inside the record, at most DEPTH deep and MAXBOX boxes"""
    R = {}
    for l in open(_a[2]): r = json.loads(l); R.setdefault(r['id'], r)
    KN = json.load(open('@ROOT@/p16/k1h6/out/scan1/kinds.json')); w = open(_a[5], 'w'); DEP, MB = int(_a[6]), int(_a[7])
    for i, l in enumerate(open(_a[1])):
        if i % int(_a[4]) != int(_a[3]): continue
        d = json.loads(l); r = R.get(d['cert_id']); kn = KN.get('%s %s' % (d['cert_id'], d['lift']))
        if r is None or not kn: continue
        try:
            t0 = time.time(); r = dict(r); r['lifts'] = d['lift']; X = FL.LiftB(dict(r, start=[]), d['lift'], 240, 24); X.t0 = time.time(); X.lim = 1e9; X.do = 24; X.dmax = 60; X.start = []; X.pieces = []; X.pairs = []; X.st = dict(nodes=0, m=0, out=0, ph=0, up=0, ang=0, labs=0, L=0, sz=0, mir=0, certs=0, maxdep=0)
            z = [abs(complex(*[int(v) / 2 ** 64 for v in q])) for q in r['seed']['x0']]; FL.set_prog('far' if z[2] < .1 else 'std')
            C = [p for p in d['open'] if p.get('lab') == 'coarser']
            if not C: m = max(len(p['path']) for p in d['open']); C = [p for p in d['open'] if len(p['path']) == m]
            p = [(int(a), bool(h)) for a, h in C[len(C) // 2]['path']]; f = X.fresh(p)
            if f is None: w.write('\t'.join([d['cert_id'], d['lift'], kn[0], kn[1], 'no record']) + '\n'); w.flush(); continue
            q = [([], 0)]; nb = nl = 0; first = None; bad = ''
            while q and nb < MB:
                path, dep = q.pop(); nb += 1; ok, op, info = test(f[0], path, X.sgn, X.W)
                if first is None: first = (ok, op, info)
                if ok: nl += 1; continue
                if dep >= DEP: bad = str(op) + ' ' + info; break
                ax = dep % 3; q += [(path + [(ax, 0)], dep + 1), (path + [(ax, 1)], dep + 1)]
            w.write('\t'.join(map(str, [d['cert_id'], d['lift'], kn[0], kn[1], len(p), 'whole: ' + ('closed' if first[0] else 'open ' + ' '.join(first[1])), first[2], 'tree: ' + ('closed %d leaves' % nl if not q and not bad else 'open after %d boxes %s' % (nb, bad)), '%.3f' % z[1], '%.3f' % z[2], '%.0f s' % (time.time() - t0)])) + '\n'); w.flush()
        except Exception as ex: w.write('\t'.join([d['cert_id'], d['lift'], kn[0], kn[1], 'ERR ' + type(ex).__name__ + ' ' + str(ex)[:80]]) + '\n'); w.flush()
    w.write('#END\n')
