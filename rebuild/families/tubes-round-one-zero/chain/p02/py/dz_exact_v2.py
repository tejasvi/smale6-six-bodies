import os, sys, json, math, time
A = '@ROOT@/'; ARG = sys.argv[:]; sys.path[:0] = [A + 'p23/creg/py', A + 'p08/py']; sys.argv = ['x', 'dbg0']
import sz_exact_v1 as SZ, numpy as np
from fractions import Fraction as Fr
G, X, T, KC, GR, TW, KG3, C, EL, EM, LW = SZ.G, SZ.X, SZ.T, SZ.KC, SZ.GR, SZ.TW, SZ.KG3, SZ.C, SZ.EL, SZ.EM, SZ.LW; SC = SZ.SC; V = lambda i: ['var', i]; ONE = ['cst', SC, 0]; THREE = ['cst', 3 * SC, 0]; mul = lambda a, b: ['mul', a, b]; add = lambda a, b: ['add', a, b]; sub_ = lambda a, b: ['sub', a, b]; P = SZ.IX
def lab0():
    r, k, PP, m5Y, Yb, QK, kh, kh2, Lz, op, N3, m5, m52, PU, FY5, Nk, Pc, Mc = (V(P[n]) for n in ('r', 'k', 'PP', 'm5Y', 'Yb', 'QK', 'kh', 'kh2', 'Lzk', 'op', 'N3', 'm5', 'm52', 'PU', 'FY5', 'Nk', 'P3c', 'M3c')); s = lambda i: V(224 + i)
    e = [sub_(ONE, mul(r, r)), sub_(Pc, mul(mul(r, k), Mc)), mul(V(9), V(9)), mul(s(2), V(9)), mul(Nk, s(2)), add(mul(mul(s(0), Yb), QK), sub_(mul(mul(mul(THREE, s(0)), Lz), kh), mul(mul(mul(THREE, op), s(1)), kh2))), mul(mul(s(0), m5), N3), mul(mul(THREE, s(2)), kh2), mul(s(7), PU), mul(s(7), FY5),
         mul(mul(mul(THREE, m52), s(1)), s(3)), mul(s(10), kh2), mul(s(4), m5)]
    for sg, i in ((1, 13), (-1, 17)): o = sub_ if sg == 1 else add; e += [mul(s(0), o(PP, mul(s(3), m5Y))), add(mul(s(6), o(ONE, s(3))), s(5)), mul(s(i), kh), mul(m52, s(i + 1))]
    return [dict(slot=224 + i, kind='ce', x=x) for i, x in enumerate(e)]
L0 = lab0(); assert len(L0) == 21
RWS = [(0, 1, dict(X1=239, X2=236, K2=240, K1=235, H0=232, H1=233, a3=227)), (0, -1, dict(X1=243, X2=236, K2=244, K1=235, H0=232, H1=233, a3=227))] + [(j, sg, {n: d[n][0] for n in ('X1', 'X2', 'K2', 'K1', 'H0', 'H1', 'a3')}) for j, sg, d in SZ.LR]; M5, OP = P['m5'], P['op']; NT = 15
dyc = lambda x: int(round(x * 2 ** 80 / 2 ** 50)) * 2 ** 50
def tail(n, d, co, pv):
    s = lambda i: V(n + i); c = [['cst', dyc(x), 0] for x in co]
    st = [dict(kind='ce', x=add(add(add(c[0], mul(c[1], V(0))), mul(c[2], V(1))), mul(c[3], V(2)))), dict(kind='rcp', x=d['X1']), dict(kind='ce', x=mul(mul(V(d['X2']), s(1)), s(0))), dict(kind='ce', x=mul(mul(mul(s(2), s(2)), s(2)), V(M5))), dict(kind='ce', x=mul(s(3), V(d['a3']))), dict(kind='ce', x=mul(mul(s(3), V(OP)), s(0)))]
    if pv < 0: st += [dict(kind='ce', x=['cst', 0, 0])] * 9
    else: st += [dict(kind='ce', x=mul(V(d['H1']), s(0))), dict(kind='ce', x=mul(s(2), s(0))), dict(kind='ce', x=mul(s(7), V(d['K1']))), dict(kind='ce', x=mul(mul(s(7), s(0)), V(d['K2']))), dict(kind='rcp', x=[d['H0'], n + 6, n + 8, n + 9][pv])] + [dict(kind='ce', x=mul(V(q), s(10))) for q in (d['H0'], n + 6, n + 8, n + 9)]
    return [dict(x, slot=n + i) for i, x in enumerate(st)]
ND = 64; VT = [(Fr(round(1024 * math.cos(2 * math.pi * k / ND)), 1024), Fr(round(1024 * math.sin(2 * math.pi * k / ND)), 1024)) for k in range(ND)]; Z4 = (Fr(0),) * 4
def reLo(v, b): return min(v[0] * b[0], v[0] * b[1]) - max(v[1] * b[2], v[1] * b[3])
def seg(l, a, b): return sum(c * ((a if c >= 0 else b) ** k) for k, c in enumerate(l)) > 0
def tl(l, T_):
    h = l[4]
    if h < 0: return False
    for c in (l[3], l[2], l[1]):
        h = h * T_ + c
        if h < 0: return False
    return h * T_ + l[0] > 0
VF = np.array([[float(a), float(b)] for a, b in VT]); pw = lambda t: np.array([t ** k for k in range(5)])
def lowF(Pl):
    out = np.zeros((5, ND))
    for k, b in enumerate(Pl): rl, rh, il, ih = (float(x) for x in b); out[k] = np.minimum(VF[:, 0] * rl, VF[:, 0] * rh) - np.maximum(VF[:, 1] * il, VF[:, 1] * ih)
    return out
def cover(PL, nmax=40):
    L = [lowF(p) for p in PL]; a = 0.; aF = Fr(0); segs = []
    while len(segs) < nmax:
        for i, l in enumerate(L):
            h = l[4].copy(); ok = h >= 0
            for c in (l[3], l[2], l[1]): h = h * a + c; ok &= h >= 0
            ok &= h * a + l[0] > 1e-9
            for k in np.nonzero(ok)[0][:2]:
                if tl([reLo(VT[k], b) for b in PL[i]], aF): return segs, (i, int(k))
        best = (a, 0, 0)
        for i, l in enumerate(L):
            val = lambda b: (np.where(l >= 0, l * pw(a)[:, None], l * pw(b)[:, None])).sum(0) - 1e-9; x, y = (a or 1e-9), max(a * 1e4, 1e7)
            if (val(x * (1 + 1e-6)) <= 0).all(): continue
            for _ in range(45):
                m = math.sqrt(x * y)
                if (val(m) > 0).any(): x = m
                else: y = m
            if x > best[0]: best = (x, i, int(np.argmax(val(x))))
        if best[0] <= a * 1.004: return None, a
        b, i, k = best; done = False
        for sh in (1e-3, 1e-2, .05):
            bF = Fr(int((a + (b - a) * (1 - sh)) * 2 ** 20), 2 ** 20)
            if bF > aF and seg([reLo(VT[k], z) for z in PL[i]], aF, bF): done = True; break
        if not done: return None, a
        segs.append((bF, i, k)); a, aF = float(bF), bF
    return None, a
def leaf(KM, K, O, env, path, sgn, rows):
    e = env
    for ax, k in path: e = [G.RT.cres(KM, ax, bool(k), z) for z in e]
    t0 = time.time(); e5 = [T.ccast(KM, K, z) for z in e[:9]]; rg = SZ.regs(K, O, e5)
    if rg is None: return False, 'registers', time.time() - t0
    ex, rtx = rg; e14 = e5 + ex; st = SZ.steps(sgn) + L0; n = 245
    for j, sg, d in RWS: co, pv = rows[(j, sg)]; st = st + tail(n, d, co, pv); n += NT
    ref = {i: SZ.cen(K, z) for i, z in enumerate(e14)}
    try: EL.run_pt(st, ref); gr = GR.grade_lean(st, 14, ref, ix={i: 0 for i in range(14)}); kins, regof = KC.compile_prog(gr['gsteps'], 14); rgs, f, ff = TW.run_kins(K, O, list(e14), [tuple(x) for x in kins])
    except Exception as x: return False, 'run %s %s' % (type(x).__name__, str(x)[:60]), time.time() - t0
    if not f: return False, 'flag %s' % (ff,), time.time() - t0
    exl = gr['exlist']; W = lambda k: SZ.rcb(K, exl[k] if k < len(exl) else 0, KG3.hd_of(K, O, rgs, regof, k))
    for k in SZ.LOW:
        if SZ.lB(W(k)) <= 0: return False, 'slot %d holds 0' % k, time.time() - t0
    n = 245; tot = 0; cv = []
    for j, sg, d in RWS:
        co, pv = rows[(j, sg)]; b = lambda i: W(n + i); neg = SZ.cN; s_ = b(0)
        if s_[0] <= 0 or SZ.lB(W(d['X1'])) <= 0: return False, 'sigma or X1 (%d,%+d)' % (j, sg), time.time() - t0
        A3, A4 = b(4), b(5); PA = [(Fr(-1), Fr(-1), Fr(0), Fr(0)), Z4, Z4, A3 if sg > 0 else neg(A3), A4]; PL = [PA]
        if pv >= 0:
            if SZ.lB(W([d['H0'], n + 6, n + 8, n + 9][pv])) <= 0: return False, 'pivot (%d,%+d)' % (j, sg), time.time() - t0
            PL.append([neg(b(11)), neg(b(12)), neg(b(13)) if sg > 0 else b(13), b(14), Z4])
        c, x = cover(PL)
        if c is None: return False, 'cover (%d,%+d) open at %.3g pv %d' % (j, sg, x, pv), time.time() - t0
        tot += len(c) + 1; cv.append((c, x)); n += NT
    r = W(38); sl, sh = EM.sqrt_lo(r[0] - 1), EM.sqrt_hi(r[1] - 1)
    if not EM.s_ok(r, sl, sh): return False, 's bounds', time.time() - t0
    rX = W(39); lab = [int(x) for x in LW.lawLbl(rX, EM.ryof(rX, sl, sh), LW.uMix1(sl, sh), sl, sh)]
    if any(ch != 18 for ch in lab): return False, 'law leaves %s' % lab, time.time() - t0
    return True, 'segments %d' % tot, time.time() - t0
def one(a):
    l, r12, r0 = a; o = json.loads(l); lf = o['mylift']; sgn = 1 if lf == 'A' else -1; ks = G.kits(64, 192); K = ks[5]; O = G.C.rops(K); t0 = time.time(); hd = dict(constant=o['lean'][1] + '.' + o['lean'][2], lift=lf, cls=o['stop'][2])
    if not r12 or not r0 or r12['open'] or r0['open']: return dict(hd, ok=False, why='no float tree')
    c = dict(pc=[int(x) for x in o['box']['pc']], h=[int(x) for x in o['box']['h']], x0=o['seed']['x0'], y0=o['seed']['Y0'], rR=o['radii']['rR'], rI=o['radii']['rI']); KM, OM, env = G.root_env(c, ks)
    m12 = {json.dumps(x[1]): x for x in r12['leaves']}; m0 = {json.dumps(x[1]): x for x in r0['leaves']}
    def find(m, p):
        for i in range(len(p), -1, -1):
            if json.dumps(p[:i]) in m: return m[json.dumps(p[:i])]
        return None
    ps = [x[1] for x in r12['leaves']] + [x[1] for x in r0['leaves']]; js = {json.dumps(p) for p in ps}; leaves = [json.loads(q) for q in js if not any(json.dumps(p) != q and json.loads(q) == p[:len(json.loads(q))] and len(p) > len(json.loads(q)) for p in ps)]; res = []; nz = nm = 0
    for p in leaves:
        a12, a0 = find(m12, p), find(m0, p)
        if a12 is None or a0 is None: res.append((p, False, 'tree', 0)); continue
        if 'm' in (a12[0], a0[0]):
            e = env
            for ax, k in p: e = [G.RT.cres(KM, ax, bool(k), z) for z in e]
            t1 = time.time(); mt = G.try_m(K, O, [T.ccast(KM, K, z) for z in e[:9]], p, sgn); nm += 1; res.append((p, bool(mt), 'mass', time.time() - t1)); continue
        rows = {(q[0], q[1]): (q[4], q[3]) for q in a12[2] + a0[2]}; ok, w, dt = leaf(KM, K, O, env, p, sgn, rows); nz += 1; res.append((p, ok, w, dt))
        if time.time() - t0 > float(ARG[5]): break
    bad = [(len(x[0]), x[2]) for x in res if not x[1]]
    return dict(hd, ok=not bad and len(res) == len(leaves), nz=nz, nm=nm, leaves=len(leaves), run=len(res), bad=bad[:6], nbad=len(bad), sec=round(time.time() - t0, 1), sec_z=round(np.mean([x[3] for x in res if x[2] != 'mass'] or [0]), 2))
if __name__ == '__main__':
    from multiprocessing import get_context
    key = lambda r: (r['constant'], r['lift']); R12 = {key(r): r for r in map(json.loads, open(ARG[2]))}; R0 = {key(r): r for r in map(json.loads, open(ARG[3]))}; J = []
    for l in open(ARG[1]):
        o = json.loads(l); k = (o['lean'][1] + '.' + o['lean'][2], o['mylift']); J.append((l, R12.get(k), R0.get(k)))
    J.sort(key=lambda a: len((a[1] or {}).get('leaves') or [0] * 9999) + len((a[2] or {}).get('leaves') or [0] * 9999))
    with get_context('fork').Pool(int(ARG[6])) as p, open(ARG[4], 'w') as g:
        for r in p.imap_unordered(one, J): g.write(json.dumps(r) + '\n'); g.flush(); print(r['constant'], r['lift'], 'class', r['cls'], 'OK' if r['ok'] else 'OPEN', {k: r.get(k) for k in ('nz', 'nm', 'leaves', 'run', 'nbad', 'sec', 'sec_z')}, r.get('bad', r.get('why')), flush=True)
