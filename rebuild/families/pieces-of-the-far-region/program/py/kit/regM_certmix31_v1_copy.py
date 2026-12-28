#!/usr/bin/env python3
"""an earlier package regM_certmix31_v1: mixed class-census certificates in the 3+1 regime (one light body), for
RegMhR1.Mix31.certOKMix31.  Masses heavy-first (m0, m1, m2) = (c, a, eps) with eps << a (rho0 = a / eps >= 8).
One box (c, a, eps, s) centre pc / half-widths h (scale SC = 2^80; slot 3 = s = sqrt 3) serves BOTH kinds:
 * family A (14 records): the standard P1CN.B4.Cert system sysF at masses (c, a, eps) - the 7 nonzero heavy-triple solutions
   (y0, y1, y2) of y0^2 = c y1 + a y2, y1^2 = y0 + a y2, y2^2 = y0 + c y1 times the two signs y3 = +-sqrt(y0 + A c y1 + B a y2);
   lower bound |x0|^2 > b2 / SC;
 * family B (1 record; none for class ww2 where kappa = (A+B-1)^2 - 4AB = 0): the scaled system FB31 for
   x = (eps^2 Y0, eps^2 Y1, eps^2 Y2, eps Y3) (every sysF row = eps^2 x the FB31 row), upper bound |Y0|^2 < K2 / SC;
   leading solution Y3 = kappa / 2, Y1 = (A-B-1) Y3 / (2c), Y2 = -(A-B+1) Y3 / (2a), Y0 = (1-A-B) Y3 / 2.
All records g-killed (family B through gB31 = eps^2 (Y0^3 + c Y1^3 + a Y2^3) + Y3^3, g = eps^4 gB31); pairwise disjA in each kind;
separation eps_hi^4 K2 <= b2.  Shares the CE constructors / engine with regM_certmix_v1 (cm)."""
import json, importlib.util
import mpmath as mp
HERE = __import__('os').path.normpath(__import__('os').path.dirname(__import__('os').path.abspath(__file__)) + '/.')
spec = importlib.util.spec_from_file_location('cm', HERE + '/regM_certmix_v1_copy.py')
cm = importlib.util.module_from_spec(spec); spec.loader.exec_module(cm)
gk = cm.gk; SC = cm.SC; S3C = cm.S3C; S3H = cm.S3H
cst, var, add, sub, mul = cm.cst, cm.var, cm.add, cm.sub, cm.mul
yv, pv, cube = cm.yv, cm.pv, cm.cube
CLASSES = cm.CLASSES; coef = cm.coef
def FB31(A, B):   # RegMhR1.Mix31.FB31
    e2 = mul(pv(2), pv(2))
    return [sub(mul(e2, mul(yv(0), yv(0))), add(add(mul(pv(0), yv(1)), mul(pv(1), yv(2))), yv(3))),
            sub(mul(e2, mul(yv(1), yv(1))), add(add(yv(0), mul(pv(1), yv(2))), mul(A, yv(3)))),
            sub(mul(e2, mul(yv(2), yv(2))), add(add(yv(0), mul(pv(0), yv(1))), mul(B, yv(3)))),
            sub(mul(yv(3), yv(3)), add(add(yv(0), mul(mul(A, pv(0)), yv(1))), mul(mul(B, pv(1)), yv(2))))]
gB31CE = add(mul(mul(pv(2), pv(2)), add(add(cube(yv(0)), mul(pv(0), cube(yv(1)))), mul(pv(1), cube(yv(2))))), cube(yv(3)))
def pmul(p, q):
    r = [mp.mpc(0)] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q): r[i + j] += x * y
    return r
def padd(p, q):
    n = max(len(p), len(q)); return [(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(n)]
def pscale(p, s): return [s * x for x in p]
def peval(p, x):
    v = mp.mpc(0)
    for cf in reversed(p): v = v * x + cf
    return v
def heavy_sols(c, a):
    """the 7 nonzero solutions (y0, y1, y2) of the heavy-triple system (masses 1, c, a)."""
    N = [0, (a * a - 1) * c, a * a, 0, 1]
    D = [a * (a * a + 1), 0, 2 * a]
    Q = [0, c, 1]
    P = padd(padd(pmul(N, N), pscale(pmul(N, D), a)), pscale(pmul(Q, pmul(D, D)), -1))
    while abs(P[-1]) == 0: P.pop()
    roots = mp.polyroots(list(reversed(P)), maxsteps=400, extraprec=400)
    out = []
    for y1 in roots:
        if abs(y1) < mp.mpf(10) ** (-30): continue
        y2 = peval(N, y1) / peval(D, y1); y0 = y1 * y1 - a * y2
        F = lambda y: mp.matrix([y[0]**2 - (c*y[1] + a*y[2]), y[1]**2 - (y[0] + a*y[2]), y[2]**2 - (y[0] + c*y[1])])
        J = lambda y: mp.matrix([[2*y[0], -c, -a], [-1, 2*y[1], -a], [-1, -c, 2*y[2]]])
        y = cm.newton(F, J, [y0, y1, y2])
        out.append([y[0], y[1], y[2]])
    return out
def famA31_start(c, a, A, B):
    out = []
    for (y0, y1, y2) in heavy_sols(c, a):
        q = mp.sqrt(y0 + A * c * y1 + B * a * y2)
        out.append([y0, y1, y2, q]); out.append([y0, y1, y2, -q])
    return out
def famB31_start(c, a, A, B):
    kap = (A + B - 1) ** 2 - 4 * A * B
    if abs(kap) < mp.mpf(10) ** (-20): return []
    Y3 = kap / 2
    return [[(1 - A - B) * Y3 / 2, (A - B - 1) * Y3 / (2 * c), -(A - B + 1) * Y3 / (2 * a), Y3]]
def build31(cname, pc, h):
    A_ce, B_ce, lA, lB, singular = CLASSES[cname]
    s = mp.mpf(S3C) / SC
    A, B, dA, dB = coef(cname, s)
    info = {'class': cname, 'ok': True, 'msg': []}
    c, a, e = [mp.mpf(pc[t]) / SC for t in range(3)]
    # ---------- family A: sysF at masses (c, a, e)
    FA = cm.sysF(A_ce, B_ce); slA = [[gk.slope3(FA[i], 4 + j, 8) for j in range(4)] for i in range(4)]
    m = [c, a, e]
    def Fa(y):
        return mp.matrix([y[0]**2 - (m[0]*y[1] + m[1]*y[2] + m[2]*y[3]), y[1]**2 - (y[0] + m[1]*y[2] + A*m[2]*y[3]),
                          y[2]**2 - (y[0] + m[0]*y[1] + B*m[2]*y[3]), y[3]**2 - (y[0] + A*m[0]*y[1] + B*m[1]*y[2])])
    def Ja(y):
        return mp.matrix([[2*y[0], -m[0], -m[1], -m[2]], [-1, 2*y[1], -m[1], -A*m[2]], [-1, -m[0], 2*y[2], -B*m[2]],
                          [-1, -A*m[0], -B*m[1], 2*y[3]]])
    try:
        solsA = [cm.newton(Fa, Ja, y) for y in famA31_start(c, a, A, B)]
    except Exception as ex:
        info['ok'] = False; info['msg'].append('famA newton %s' % ex); return info, [], [], 0, 0
    minx0 = min(abs(y[0]) for y in solsA) if solsA else mp.mpf(0)
    b2 = int(mp.nint(SC * (minx0 ** 2) / 4))
    DsA, recsA = [], []
    for y in solsA:
        Fp = mp.matrix(4, 4)   # columns m0, m1, m2, s
        Fp[0, 0], Fp[0, 1], Fp[0, 2] = -y[1], -y[2], -y[3]
        Fp[1, 1], Fp[1, 2], Fp[1, 3] = -y[2], -A*y[3], -dA*m[2]*y[3]
        Fp[2, 0], Fp[2, 2], Fp[2, 3] = -y[1], -B*y[3], -dB*m[2]*y[3]
        Fp[3, 0], Fp[3, 1], Fp[3, 3] = -A*y[1], -B*y[2], -(dA*m[0]*y[1] + dB*m[1]*y[2])
        D = {'k': 4, 'n': 4, 'F': FA, 'pc': list(pc), 'h': list(h)}
        def kfA(y):
            g = y[0]**3 + m[0]*y[1]**3 + m[1]*y[2]**3 + m[2]*y[3]**3; cc = mp.conj(g) / abs(g)
            cr, ci = int(mp.nint(SC * mp.re(cc))), int(mp.nint(SC * mp.im(cc)))
            return mul(cst(cr, ci), cm.gCE), ('g', cr, ci)
        try:
            rec = cm.record(D, y, Ja(y), Fp, slA, kfA, [cm.lbCE(b2)])
        except Exception as ex:
            info["ok"] = False; info["msg"].append("A record exception %s" % ex); return info, [], [], 0, 0
        DsA.append(D); recsA.append(rec)
    # ---------- family B: FB31 at params (c, a, e)
    FBs = FB31(A_ce, B_ce); slB = [[gk.slope3(FBs[i], 4 + j, 8) for j in range(4)] for i in range(4)]
    def Fb(Y):
        return mp.matrix([e*e*Y[0]**2 - (c*Y[1] + a*Y[2] + Y[3]), e*e*Y[1]**2 - (Y[0] + a*Y[2] + A*Y[3]),
                          e*e*Y[2]**2 - (Y[0] + c*Y[1] + B*Y[3]), Y[3]**2 - (Y[0] + A*c*Y[1] + B*a*Y[2])])
    def Jb(Y):
        return mp.matrix([[2*e*e*Y[0], -c, -a, -1], [-1, 2*e*e*Y[1], -a, -A], [-1, -c, 2*e*e*Y[2], -B],
                          [-1, -A*c, -B*a, 2*Y[3]]])
    solsB = [cm.newton(Fb, Jb, Y) for Y in famB31_start(c, a, A, B)]
    solsB = [Y for Y in solsB if mp.norm(Y) > mp.mpf(10) ** (-20)]
    maxY0 = max(abs(Y[0]) for Y in solsB) if solsB else mp.mpf(1)
    K2 = int(mp.nint(SC * 4 * (maxY0 ** 2 + 1)))
    DsB, recsB = [], []
    for Y in solsB:
        Fp = mp.matrix(4, 4)   # columns c, a, e, s
        Fp[0, 0], Fp[0, 1], Fp[0, 2] = -Y[1], -Y[2], 2*e*Y[0]**2
        Fp[1, 1], Fp[1, 2], Fp[1, 3] = -Y[2], 2*e*Y[1]**2, -dA*Y[3]
        Fp[2, 0], Fp[2, 2], Fp[2, 3] = -Y[1], 2*e*Y[2]**2, -dB*Y[3]
        Fp[3, 0], Fp[3, 1], Fp[3, 3] = -A*Y[1], -B*Y[2], -(dA*c*Y[1] + dB*a*Y[2])
        D = {'k': 4, 'n': 4, 'F': FBs, 'pc': list(pc), 'h': list(h)}
        def kfB(Y):
            g = e*e*(Y[0]**3 + c*Y[1]**3 + a*Y[2]**3) + Y[3]**3; cc = mp.conj(g) / abs(g)
            cr, ci = int(mp.nint(SC * mp.re(cc))), int(mp.nint(SC * mp.im(cc)))
            return mul(cst(cr, ci), gB31CE), ('g', cr, ci)
        try:
            rec = cm.record(D, Y, Jb(Y), Fp, slB, kfB, [cm.ubCE(K2)])
        except Exception as ex:
            info["ok"] = False; info["msg"].append("B record exception %s" % ex); return info, [], [], 0, 0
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
                if not cm.disjA(Ds[i1], Ds[i2]):
                    info['ok'] = False; info['msg'].append('disjA %s %d %d' % (kind, i1, i2))
    eh = (mp.mpf(pc[2]) + h[2]) / SC
    sep_ok = eh ** 4 * K2 <= b2
    if not sep_ok:
        info['ok'] = False; info['msg'].append('separation fails')
    info.update({'nA': len(DsA), 'nB': len(DsB), 'b2': b2, 'K2': K2, 'sep_ok': bool(sep_ok), 'minx0': float(minx0),
                 'maxY0': float(maxY0)})
    return info, DsA, DsB, b2, K2
def lean_module31(modname, cname, pc, h, DsA, DsB, b2, K2):
    A_ce, B_ce, lA, lB, singular = CLASSES[cname]
    L = ['import RegMhR1.CertMix31DefsV1', '', 'set_option autoImplicit false', 'set_option maxRecDepth 100000', '',
         '/-! # %s (regMhR1 regM_certmix31_v1): 3+1 mixed census certificate, class %s. Box (c, a, eps) pc = %s, h = %s (scale 2^80). -/' %
         (modname, cname, pc[:3], h[:3]), '', 'namespace %s' % modname, '',
         'open RegMhR1.Mix RegMhR1.Mix31 P1CN.B4 P1CN.B4.Cert HA1.GK', '',
         'noncomputable def pc : List Int := %s' % cm.lean_li(pc), 'noncomputable def h : List Int := %s' % cm.lean_li(h),
         'noncomputable def b2 : Int := %d' % b2, 'noncomputable def K2 : Int := %d' % K2, '',
         'noncomputable def recsA : List Rec := [', ',\n'.join(cm.lean_rec(D) for D in DsA), '  ]', '',
         'noncomputable def recsB : List Rec := [', ',\n'.join(cm.lean_rec(D) for D in DsB), '  ]', '',
         'theorem ok : certOKMix31 %s %s pc h recsA recsB K2 b2 = true := by decide +kernel' % (lA, lB),
         'theorem gA : allGM recsA = true := by decide +kernel', 'theorem gB : allGM recsB = true := by decide +kernel', '',
         'end %s' % modname, '', '#print axioms %s.ok' % modname, '#print axioms %s.gA' % modname, '#print axioms %s.gB' % modname]
    return '\n'.join(L) + '\n'
