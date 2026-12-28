#!/usr/bin/env python3
"""an earlier package regM_certmix_v1: mixed class-census certificates for RegMhR1.Mix.certOKMix (2+2 regime).
One box: B params (c, r, e) centre pcB / half-widths hB (scale SC = 2^80; param 3 = s = sqrt 3); A params (m0, m1, m2) =
(c, r e, e) box pcA / hA covering the image.  Per class: 12 family-A records (standard P1CN.B4.Cert system sysF on the A box,
plus a lower bound |x0|^2 > b2 / SC) and 3 family-B records (scaled system FB on the B box, upper bound |Y0|^2 < K2 / SC),
all g-killed; pairwise disjA within each kind.  CE trees are IDENTICAL to RegMhR1.CertMixV1 / P1CN.B4.Cert.
Engine: the gk_aa_v1 mirror (copy gk_aa_v1_copy.py, sha16 c1df1ae9bd235f27).
usage: regM_certmix_v1.py NAME c0 r0 e0 hc hr he OUTDIR [classes]   (reals; e0 = he covers e in [0, 2 he])
"""
import sys, json, math, cmath, itertools, importlib.util, os
# (numpy was imported here and never used)
import mpmath as mp
HERE = __import__('os').path.normpath(__import__('os').path.dirname(__import__('os').path.abspath(__file__)) + '/.')
spec = importlib.util.spec_from_file_location('gk', HERE + '/gk_aa_v1_copy.py')
gk = importlib.util.module_from_spec(spec); spec.loader.exec_module(gk)
SC = gk.SC; HALF = SC // 2
mp.mp.dps = 60
S3C = int(mp.nint(mp.sqrt(3) * SC)); S3H = 1
def cst(a, b): return ('cst', a, b)
def var(i): return ('var', i)
def add(a, b): return ('add', a, b)
def sub(a, b): return ('sub', a, b)
def mul(a, b): return ('mul', a, b)
def conj(a): return ('conj', a)
cOne = cst(SC, 0)
cOm = add(cst(-HALF, 0), mul(cst(0, HALF), var(3)))
cOm2 = add(cst(-HALF, 0), mul(cst(0, -HALF), var(3)))
def yv(j): return var(4 + j)
def mv(t): return var(t)
pv = mv
def cube(e): return mul(e, mul(e, e))
def nsq(j): return mul(yv(j), conj(yv(j)))
def sysF(A, B):   # P1CN.B4.Cert.sysF
    return [sub(mul(yv(0), yv(0)), add(add(mul(mv(0), yv(1)), mul(mv(1), yv(2))), mul(mv(2), yv(3)))),
            sub(mul(yv(1), yv(1)), add(add(yv(0), mul(mv(1), yv(2))), mul(mul(A, mv(2)), yv(3)))),
            sub(mul(yv(2), yv(2)), add(add(yv(0), mul(mv(0), yv(1))), mul(mul(B, mv(2)), yv(3)))),
            sub(mul(yv(3), yv(3)), add(add(yv(0), mul(mul(A, mv(0)), yv(1))), mul(mul(B, mv(1)), yv(2))))]
gCE = add(add(add(cube(yv(0)), mul(mv(0), cube(yv(1)))), mul(mv(1), cube(yv(2)))), mul(mv(2), cube(yv(3))))
def FB(A, B):     # RegMhR1.Mix.FB
    return [sub(mul(mul(pv(2), pv(2)), mul(yv(0), yv(0))), add(add(mul(pv(0), yv(1)), mul(pv(1), yv(2))), yv(3))),
            sub(mul(mul(pv(2), pv(2)), mul(yv(1), yv(1))), add(add(yv(0), mul(pv(1), yv(2))), mul(A, yv(3)))),
            sub(mul(yv(2), yv(2)), add(add(yv(0), mul(pv(0), yv(1))), mul(B, yv(3)))),
            sub(mul(yv(3), yv(3)), add(add(yv(0), mul(mul(A, pv(0)), yv(1))), mul(mul(B, pv(1)), yv(2))))]
gBCE = add(add(mul(mul(pv(2), pv(2)), add(cube(yv(0)), mul(pv(0), cube(yv(1))))), mul(pv(1), cube(yv(2)))), cube(yv(3)))
def lbCE(b2): return sub(nsq(0), cst(b2, 0))
def ubCE(K2): return sub(cst(K2, 0), nsq(0))
CLASSES = {'11': (cOne, cOne, 'cOne', 'cOne', False), '1w': (cOne, cOm, 'cOne', 'cOm', False),
           'w1': (cOm, cOne, 'cOm', 'cOne', False), 'ww': (cOm, cOm, 'cOm', 'cOm', False),
           'ww2': (cOm, cOm2, 'cOm', 'cOm2', True)}
def coef(name, s):
    w = mp.mpc(-0.5, s / 2); w2 = mp.mpc(-0.5, -s / 2)
    A, B = {'11': (1, 1), '1w': (1, w), 'w1': (w, 1), 'ww': (w, w), 'ww2': (w, w2)}[name]
    dA = {'11': 0, '1w': 0, 'w1': mp.mpc(0, .5), 'ww': mp.mpc(0, .5), 'ww2': mp.mpc(0, .5)}[name]
    dB = {'11': 0, '1w': mp.mpc(0, .5), 'w1': 0, 'ww': mp.mpc(0, .5), 'ww2': mp.mpc(0, -.5)}[name]
    return A, B, dA, dB
def realify(Jc):
    n = Jc.rows; M = mp.matrix(2 * n, 2 * n)
    for i in range(n):
        for j in range(n):
            M[i, j] = mp.re(Jc[i, j]); M[i, n + j] = -mp.im(Jc[i, j])
            M[n + i, j] = mp.im(Jc[i, j]); M[n + i, n + j] = mp.re(Jc[i, j])
    return M
def sepA(a, b, h):
    d = gk.asub(a, b); return gk.arad(d, h) < abs(a[0] - b[0])
def form(D, j, im):
    n, k = D['n'], D['k']
    return (D['cR'][j], list(D['V'][j][:k]), D['rR'][j]) if not im else (D['cI'][j], list(D['V'][n + j][:k]), D['rI'][j])
def disjA(D, E): return any(sepA(form(D, j, im), form(E, j, im), D['h']) for j in range(4) for im in (False, True))
def nzA(D, j):
    z = (0, [0] * D['k'], 0); return sepA(form(D, j, False), z, D['h']) or sepA(form(D, j, True), z, D['h'])
def newton(Ffun, Jfun, y, iters=80):
    y = mp.matrix([mp.mpc(v) for v in y])
    for _ in range(iters):
        st = mp.lu_solve(Jfun(y), -Ffun(y)); y = y + st
        if mp.norm(st) < mp.mpf(10) ** (-50) * (1 + mp.norm(y)): break
    return y
def record(D, y, Jc, Fp, slopes, killce_fn, extra):
    Ji = mp.inverse(Jc); dy = -(Ji * Fp)
    D['V'] = [[int(mp.nint(SC * mp.re(dy[j, t]))) for t in range(4)] for j in range(4)] + \
             [[int(mp.nint(SC * mp.im(dy[j, t]))) for t in range(4)] for j in range(4)]
    Mi = mp.inverse(realify(Jc))
    D['Y'] = [[int(mp.nint(SC * Mi[a_, c_])) for c_ in range(8)] for a_ in range(8)]
    D['cR'] = [int(mp.nint(SC * mp.re(y[j]))) for j in range(4)]
    D['cI'] = [int(mp.nint(SC * mp.im(y[j]))) for j in range(4)]
    D['rR'] = [1] * 4; D['rI'] = [1] * 4
    okt, worst, r = gk.tune(D, slopes=slopes)
    D['rR'], D['rI'] = r[:4], r[4:]
    okk, wk, _ = gk.kcheckA(D, slopes=slopes)
    Z = gk.zinv(D); okz, wz = gk.zinvOK(D, Z)
    ay = [abs(complex(y[j])) for j in range(4)]
    jn = max(range(4), key=lambda j: ay[j])
    oknz = nzA(D, jn)
    kce, kd = killce_fn(y)
    okp, mg = gk.posA(D, kce)
    oke = [gk.posA(D, e)[0] for e in extra]
    D['Z'] = Z; D['jn'] = jn; D['kill'] = kd
    return {'tune': okt, 'kcheckA': okk, 'zinvOK': okz, 'nzA': oknz, 'kill': okp, 'extra': oke, 'rmax': max(r),
            'y': [[float(mp.re(v)), float(mp.im(v))] for v in y]}
def famA_start(c, A, B):
    out = []
    for k in range(3):
        x0 = mp.cbrt(c * c) * mp.expjpi(mp.mpf(2) * k / 3); x1 = x0 * x0 / c
        for s2 in (1, -1):
            for s3 in (1, -1):
                out.append([x0, x1, s2 * mp.sqrt(x0 + c * x1), s3 * mp.sqrt(x0 + A * c * x1)])
    return out
def famB_start(c, r, A, B):
    k = 1 + A - B
    roots = mp.polyroots([1, 4 * r, 4 * r * r - 2 * A * k, r * k ** 3 - 4 * A * k * r], maxsteps=200, extraprec=200)
    out = []
    for Y2 in roots:
        Y3 = -(Y2 * Y2 + 2 * r * Y2) / k; Y1 = -(r * Y2 + Y3) / c; Y0 = -(r * Y2 + A * Y3)
        if abs(Y2) + abs(Y3) > mp.mpf(10) ** (-20):
            out.append([Y0, Y1, Y2, Y3])
    return out
def lean_li(xs): return '[' + ', '.join('(%d)' % x for x in xs) + ']'
def lean_lli(rows): return '[' + ', '.join(lean_li(rw) for rw in rows) + ']'
def lean_rec(D):
    kill = D['kill']
    return ('  { cR := %s, cI := %s,\n    V := %s,\n    rR := %s, rI := %s,\n    Y := %s,\n    Z := %s,\n    jn := %d, kill := .g (%d) (%d) }' %
            (lean_li(D['cR']), lean_li(D['cI']), lean_lli([rw[:4] for rw in D['V']]), lean_li(D['rR']), lean_li(D['rI']),
             lean_lli(D['Y']), lean_lli(D['Z']), D['jn'], kill[1], kill[2]))
def build(cname, pcA, hA, pcB, hB):
    A_ce, B_ce, lA, lB, singular = CLASSES[cname]
    s = mp.mpf(S3C) / SC
    A, B, dA, dB = coef(cname, s)
    info = {'class': cname, 'ok': True, 'msg': []}
    # ---------- family A (std system, masses m = (m0, m1, m2) = A box centre)
    m = [mp.mpf(pcA[t]) / SC for t in range(3)]
    FA = sysF(A_ce, B_ce); slA = [[gk.slope3(FA[i], 4 + j, 8) for j in range(4)] for i in range(4)]
    def Fa(y):
        return mp.matrix([y[0]**2 - (m[0]*y[1] + m[1]*y[2] + m[2]*y[3]), y[1]**2 - (y[0] + m[1]*y[2] + A*m[2]*y[3]),
                          y[2]**2 - (y[0] + m[0]*y[1] + B*m[2]*y[3]), y[3]**2 - (y[0] + A*m[0]*y[1] + B*m[1]*y[2])])
    def Ja(y):
        return mp.matrix([[2*y[0], -m[0], -m[1], -m[2]], [-1, 2*y[1], -m[1], -A*m[2]], [-1, -m[0], 2*y[2], -B*m[2]],
                          [-1, -A*m[0], -B*m[1], 2*y[3]]])
    solsA = [newton(Fa, Ja, y) for y in famA_start(m[0], A, B)]
    minx0 = min(abs(y[0]) for y in solsA)
    b2 = int(mp.nint(SC * (minx0 ** 2) / 4))
    DsA, recsA = [], []
    for y in solsA:
        Fp = mp.matrix(4, 4)
        Fp[0, 0], Fp[0, 1], Fp[0, 2] = -y[1], -y[2], -y[3]
        Fp[1, 1], Fp[1, 2], Fp[1, 3] = -y[2], -A*y[3], -dA*m[2]*y[3]
        Fp[2, 0], Fp[2, 2], Fp[2, 3] = -y[1], -B*y[3], -dB*m[2]*y[3]
        Fp[3, 0], Fp[3, 1], Fp[3, 3] = -A*y[1], -B*y[2], -(dA*m[0]*y[1] + dB*m[1]*y[2])
        D = {'k': 4, 'n': 4, 'F': FA, 'pc': list(pcA), 'h': list(hA)}
        def kfA(y):
            g = y[0]**3 + m[0]*y[1]**3 + m[1]*y[2]**3 + m[2]*y[3]**3; cc = mp.conj(g) / abs(g)
            cr, ci = int(mp.nint(SC * mp.re(cc))), int(mp.nint(SC * mp.im(cc)))
            return mul(cst(cr, ci), gCE), ('g', cr, ci)
        rec = record(D, y, Ja(y), Fp, slA, kfA, [lbCE(b2)])
        DsA.append(D); recsA.append(rec)
    # ---------- family B (scaled system, params (c, r, e) = B box centre)
    c, r, e = [mp.mpf(pcB[t]) / SC for t in range(3)]
    FBs = FB(A_ce, B_ce); slB = [[gk.slope3(FBs[i], 4 + j, 8) for j in range(4)] for i in range(4)]
    def Fb(Y):
        return mp.matrix([e*e*Y[0]**2 - (c*Y[1] + r*Y[2] + Y[3]), e*e*Y[1]**2 - (Y[0] + r*Y[2] + A*Y[3]),
                          Y[2]**2 - (Y[0] + c*Y[1] + B*Y[3]), Y[3]**2 - (Y[0] + A*c*Y[1] + B*r*Y[2])])
    def Jb(Y):
        return mp.matrix([[2*e*e*Y[0], -c, -r, -1], [-1, 2*e*e*Y[1], -r, -A], [-1, -c, 2*Y[2], -B],
                          [-1, -A*c, -B*r, 2*Y[3]]])
    solsB = [newton(Fb, Jb, Y) for Y in famB_start(c, r, A, B)]
    solsB = [Y for Y in solsB if mp.norm(Y) > mp.mpf(10) ** (-20)]
    maxY0 = max(abs(Y[0]) for Y in solsB) if solsB else mp.mpf(1)
    K2 = int(mp.nint(SC * 4 * (maxY0 ** 2 + 1)))
    DsB, recsB = [], []
    for Y in solsB:
        Fp = mp.matrix(4, 4)   # columns c, r, e, s
        Fp[0, 0], Fp[0, 1], Fp[0, 2] = -Y[1], -Y[2], 2*e*Y[0]**2
        Fp[1, 1], Fp[1, 2], Fp[1, 3] = -Y[2], 2*e*Y[1]**2, -dA*Y[3]
        Fp[2, 0], Fp[2, 3] = -Y[1], -dB*Y[3]
        Fp[3, 0], Fp[3, 1], Fp[3, 3] = -A*Y[1], -B*Y[2], -(dA*c*Y[1] + dB*r*Y[2])
        D = {'k': 4, 'n': 4, 'F': FBs, 'pc': list(pcB), 'h': list(hB)}
        def kfB(Y):
            g = e*e*(Y[0]**3 + c*Y[1]**3) + r*Y[2]**3 + Y[3]**3; cc = mp.conj(g) / abs(g)
            cr, ci = int(mp.nint(SC * mp.re(cc))), int(mp.nint(SC * mp.im(cc)))
            return mul(cst(cr, ci), gBCE), ('g', cr, ci)
        rec = record(D, Y, Jb(Y), Fp, slB, kfB, [ubCE(K2)])
        DsB.append(D); recsB.append(rec)
    want = 14 if singular else 15
    if len(DsA) + len(DsB) != want:
        info['ok'] = False; info['msg'].append('count %d + %d != %d' % (len(DsA), len(DsB), want))
    for kind, recs in (('A', recsA), ('B', recsB)):
        for i, rc in enumerate(recs):
            if not (rc['kcheckA'] and rc['zinvOK'] and rc['nzA'] and rc['kill'] and all(rc['extra'])):
                info['ok'] = False
                info['msg'].append('%s%d fails %s' % (kind, i, json.dumps({k: rc[k] for k in ('tune', 'kcheckA', 'zinvOK', 'nzA', 'kill', 'extra', 'rmax')})))
    for kind, Ds in (('A', DsA), ('B', DsB)):
        for i1 in range(len(Ds)):
            for i2 in range(i1 + 1, len(Ds)):
                if not disjA(Ds[i1], Ds[i2]):
                    info['ok'] = False; info['msg'].append('disjA %s %d %d' % (kind, i1, i2))
    eh = (mp.mpf(pcB[2]) + hB[2]) / SC
    sep_ok = eh ** 4 * K2 <= b2
    if not sep_ok:
        info['ok'] = False; info['msg'].append('separation fails')
    info.update({'nA': len(DsA), 'nB': len(DsB), 'b2': b2, 'K2': K2, 'sep_ok': bool(sep_ok), 'minx0': float(minx0),
                 'maxY0': float(maxY0)})
    return info, DsA, DsB, b2, K2
def lean_module(modname, cname, pcA, hA, pcB, hB, DsA, DsB, b2, K2):
    A_ce, B_ce, lA, lB, singular = CLASSES[cname]
    L = ['import RegMhR1.CertMixV1', '', 'set_option autoImplicit false', 'set_option maxRecDepth 100000', '',
         '/-! # %s (regMhR1 regM_certmix_v1): mixed census certificate, class %s. B box pc = %s, h = %s; A box pc = %s, h = %s (scale 2^80). -/' %
         (modname, cname, pcB[:3], hB[:3], pcA[:3], hA[:3]), '', 'namespace %s' % modname, '',
         'open RegMhR1.Mix P1CN.B4 P1CN.B4.Cert HA1.GK P1CN2B3', '',
         'noncomputable def pcA : List Int := %s' % lean_li(pcA), 'noncomputable def hA : List Int := %s' % lean_li(hA),
         'noncomputable def pcB : List Int := %s' % lean_li(pcB), 'noncomputable def hB : List Int := %s' % lean_li(hB),
         'noncomputable def b2 : Int := %d' % b2, 'noncomputable def K2 : Int := %d' % K2, '',
         'noncomputable def recsA : List Rec := [', ',\n'.join(lean_rec(D) for D in DsA), '  ]', '',
         'noncomputable def recsB : List Rec := [', ',\n'.join(lean_rec(D) for D in DsB), '  ]', '',
         'theorem ok : certOKMix %s %s pcA hA recsA pcB hB recsB K2 b2 = true := by decide +kernel' % (lA, lB),
         'theorem gA : allG recsA = true := by decide +kernel', 'theorem gB : allG recsB = true := by decide +kernel', '',
         'end %s' % modname, '', '#print axioms %s.ok' % modname, '#print axioms %s.gA' % modname, '#print axioms %s.gB' % modname]
    return '\n'.join(L) + '\n'
def main():
    name = sys.argv[1]
    c0, r0, e0, hc, hr, he = [mp.mpf(x) for x in sys.argv[2:8]]
    outdir = sys.argv[8]
    cls = sys.argv[9].split(',') if len(sys.argv) > 9 else list(CLASSES)
    # (the output folder is free)
    os.makedirs(outdir, exist_ok=True)
    def I(x): return int(mp.nint(x * SC))
    def Iu(x): return int(mp.ceil(x * SC))
    pcB = [I(c0), I(r0), I(e0), S3C]; hB = [Iu(hc), Iu(hr), Iu(he), S3H]
    # A box: m0 = c, m1 = r e in [(r0-hr)(e0-he), (r0+hr)(e0+he)], m2 = e in [e0-he, e0+he]
    m1lo = (r0 - hr) * (e0 - he); m1hi = (r0 + hr) * (e0 + he)
    pcA = [I(c0), I((m1lo + m1hi) / 2), I(e0), S3C]
    hA = [Iu(hc) + 1, Iu((m1hi - m1lo) / 2) + 1, Iu(he) + 1, S3H]
    summary = {'name': name, 'pcA': pcA, 'hA': hA, 'pcB': pcB, 'hB': hB, 'classes': {}}
    for cn in cls:
        info, DsA, DsB, b2, K2 = build(cn, pcA, hA, pcB, hB)
        summary['classes'][cn] = info
        mod = 'RegMhR1.MixD.%s_%s' % (name, cn)
        with open(os.path.join(outdir, '%s_%s.lean' % (name, cn)), 'w') as f:
            f.write(lean_module(mod, cn, pcA, hA, pcB, hB, DsA, DsB, b2, K2))
        print('class %s: nA %d nB %d ok %s sep %s b2 %.3g K2 %.3g msgs %d' % (cn, info['nA'], info['nB'], info['ok'], info['sep_ok'],
              b2 / SC, K2 / SC, len(info['msg'])), flush=True)
        for mm in info['msg'][:6]: print('   ', mm, flush=True)
    with open(os.path.join(outdir, name + '_summary.json'), 'w') as f:
        json.dump(summary, f, indent=1, default=str)
if __name__ == '__main__':
    main()
