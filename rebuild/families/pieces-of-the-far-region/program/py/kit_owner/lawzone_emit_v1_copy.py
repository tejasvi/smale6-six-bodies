#!/usr/bin/env python3
"""lawzone_emit_v1: emit Lean certificate modules for ONE law-zone sigma-chart box (all 5 classes).
CE trees are IDENTICAL to FarS0W1.LawCertDefsV1 (FL, gLCE, xL, lbLCE, psiL / ubPsiCE, phiA / sepPhiCE, bigX3CE); families A / B31
use an earlier package's trees (cm.sysF / cm.gCE / cm.lbCE, c31.FB31 / c31.gB31CE / cm.ubCE).  Class 11 may carry ONE unkilled escaper L
record (module proves certOKLawEsc), the other classes all-killed (certOKLaw).
usage: lawzone_emit_v1.py NAME p0 p1 s0 s1 e0 e1 OUTDIR [classes]      (writes OUTDIR/<NAME>_<cls>.lean + <NAME>.json)"""
import importlib.util, json, os, sys, time
import mpmath as mp
mp.mp.dps = 50
KIT = __import__('os').path.normpath(__import__('os').path.dirname(__import__('os').path.abspath(__file__)) + '/../kit')
def load(name, fn):
    spec = importlib.util.spec_from_file_location(name, KIT + '/' + fn); m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m); return m
c31 = load('c31', 'regM_certmix31_v1_copy.py')
cm = c31.cm; gk = cm.gk; SC = cm.SC; S3C, S3H = cm.S3C, cm.S3H
cst, var, add, sub, mul, conj = cm.cst, cm.var, cm.add, cm.sub, cm.mul, cm.conj
def neg(a): return ('neg', a)
def cube(e): return mul(e, mul(e, e))
# ---- FarS0W1.LawCertDefsV1 trees (identical constructor order) ----
def lp(t): return var(t)
def lu(j): return var(5 + j)
def ci(n): return cst(n * SC, 0)
pqE = mul(lp(0), lp(1)); p2E = mul(lp(0), lp(0)); q2E = mul(lp(1), lp(1))
def FL(A, B):
    f0 = add(sub(sub(sub(add(mul(pqE, lp(4)), mul(ci(2), mul(pqE, lu(0)))), mul(p2E, lu(1))), mul(q2E, lu(2))), lu(3)),
             mul(lp(2), mul(lu(0), lu(0))))
    f1 = add(sub(sub(sub(add(mul(lp(1), lp(4)), mul(ci(2), mul(lp(1), lu(1)))), lu(0)), mul(q2E, lu(2))), mul(A, lu(3))),
             mul(lp(2), mul(lu(1), lu(1))))
    f2 = add(sub(sub(sub(sub(neg(mul(lp(0), lp(4))), mul(ci(2), mul(lp(0), lu(2)))), lu(0)), mul(p2E, lu(1))), mul(B, lu(3))),
             mul(lp(2), mul(lu(2), lu(2))))
    f3 = sub(sub(mul(lu(3), lu(3)), mul(pqE, sub(add(ci(1), mul(A, lp(0))), mul(B, lp(1))))),
             mul(lp(2), add(add(lu(0), mul(A, mul(p2E, lu(1)))), mul(B, mul(q2E, lu(2))))))
    return [f0, f1, f2, f3]
gLCE = add(add(add(mul(mul(p2E, q2E), add(lp(4), mul(ci(3), add(add(lu(0), lu(1)), lu(2))))), cube(lu(3))),
               mul(mul(ci(3), mul(lp(2), pqE)), sub(add(mul(lu(0), lu(0)), mul(lp(0), mul(lu(1), lu(1)))), mul(lp(1), mul(lu(2), lu(2)))))),
           mul(mul(lp(2), lp(2)), add(add(cube(lu(0)), mul(p2E, cube(lu(1)))), mul(q2E, cube(lu(2))))))
xL = [add(pqE, mul(lp(2), lu(0))), add(lp(1), mul(lp(2), lu(1))), add(neg(lp(0)), mul(lp(2), lu(2))), lu(3)]
def lbLCE(b2): return sub(mul(xL[0], conj(xL[0])), cst(b2, 0))
psiL = [add(sub(add(lu(0), mul(lp(1), lu(2))), mul(lp(0), lu(1))), mul(lp(2), mul(lu(1), lu(2)))),
        add(mul(mul(ci(2), lp(1)), lu(1)), mul(lp(2), mul(lu(1), lu(1)))),
        add(neg(mul(mul(ci(2), lp(0)), lu(2))), mul(lp(2), mul(lu(2), lu(2))))]
def ubPsiCE(i, K): return sub(cst(K, 0), mul(psiL[i], conj(psiL[i])))
yvA = cm.yv; pvA = cm.pv
phiA = [add(yvA(0), mul(yvA(1), yvA(2))), sub(mul(yvA(1), yvA(1)), pvA(1)), sub(mul(yvA(2), yvA(2)), pvA(0))]
def sepPhiCE(i, thr): return sub(mul(phiA[i], conj(phiA[i])), cst(thr, 0))
def bigX3CE(j): return sub(mul(ci(256), cube(mul(xL[3], conj(xL[3])))), cube(mul(xL[j], conj(xL[j]))))
def ce_eval(e, env):
    t = e[0]
    if t == 'cst': return mp.mpc(e[1], e[2]) / SC
    if t == 'var': return env[e[1]]
    if t == 'add': return ce_eval(e[1], env) + ce_eval(e[2], env)
    if t == 'sub': return ce_eval(e[1], env) - ce_eval(e[2], env)
    if t == 'mul': return ce_eval(e[1], env) * ce_eval(e[2], env)
    if t == 'conj': return mp.conj(ce_eval(e[1], env))
    if t == 'neg': return -ce_eval(e[1], env)
    raise ValueError(t)
def num_jac(fun, z, h=mp.mpf(10) ** -22):
    n = len(z); base = fun(z); J = mp.matrix(len(base), n)
    for j in range(n):
        zp = list(z); zm = list(z); zp[j] += h; zm[j] -= h
        fp, fm = fun(zp), fun(zm)
        for i in range(len(base)): J[i, j] = (fp[i] - fm[i]) / (2 * h)
    return J
def recordK(D, y, Jc, Fp, slopes, killce, extra):
    k, n = D['k'], D['n']
    Ji = mp.inverse(Jc); dy = -(Ji * Fp)
    D['V'] = [[int(mp.nint(SC * mp.re(dy[j, t]))) for t in range(k)] for j in range(n)] + \
             [[int(mp.nint(SC * mp.im(dy[j, t]))) for t in range(k)] for j in range(n)]
    Mi = mp.inverse(cm.realify(Jc))
    D['Y'] = [[int(mp.nint(SC * Mi[a_, c_])) for c_ in range(2 * n)] for a_ in range(2 * n)]
    D['cR'] = [int(mp.nint(SC * mp.re(y[j]))) for j in range(n)]; D['cI'] = [int(mp.nint(SC * mp.im(y[j]))) for j in range(n)]
    D['rR'] = [1] * n; D['rI'] = [1] * n
    okt, worst, r = gk.tune(D, slopes=slopes); D['rR'], D['rI'] = r[:n], r[n:]
    okk, wk, _ = gk.kcheckA(D, slopes=slopes)
    Z = gk.zinv(D); okz, wz = gk.zinvOK(D, Z)
    jn = max(range(n), key=lambda j: abs(complex(y[j]))); oknz = cm.nzA(D, jn)
    okp = gk.posA(D, killce)[0] if killce is not None else None
    oke = [gk.posA(D, e_)[0] for e_ in extra]
    D['Z'] = Z; D['jn'] = jn
    return {'tune': okt, 'kcheckA': okk, 'zinvOK': okz, 'nzA': oknz, 'kill': okp, 'extra': oke, 'rmax': max(r)}
def absbound2(D, e_):
    z = gk.caeval(e_, gk.envX_fn(D), D['h'], D['k'], gk.hsum(D['h']), {})
    br = abs(z[0][0]) + gk.arad(z[0], D['h']); bi = abs(z[1][0]) + gk.arad(z[1], D['h'])
    return (mp.mpf(br) ** 2 + mp.mpf(bi) ** 2) / SC ** 2
def pcm(lo, hi): return (int(mp.nint(SC * (lo + hi) / 2)), int(mp.ceil(SC * (hi - lo) / 2)) + 1)
def lean_li(xs): return '[' + ', '.join('(%d)' % x for x in xs) + ']'
def lean_lli(rows): return '[' + ', '.join(lean_li(rw) for rw in rows) + ']'
def lean_recK(D, kill):
    k = D['k']
    kl = ('.g (%d) (%d)' % (kill[1], kill[2])) if kill[0] == 'g' else '.g 0 0'
    return ('  { cR := %s, cI := %s,\n    V := %s,\n    rR := %s, rI := %s,\n    Y := %s,\n    Z := %s,\n    jn := %d, kill := %s }' %
            (lean_li(D['cR']), lean_li(D['cI']), lean_lli([rw[:k] for rw in D['V']]), lean_li(D['rR']), lean_li(D['rI']),
             lean_lli(D['Y']), lean_lli(D['Z']), D['jn'], kl))
def build_class(cn, pcA, hA, pcL, hL, ehi):
    A_ce, B_ce, lA, lB, singular = cm.CLASSES[cn]
    s3 = mp.mpf(S3C) / SC
    A, B, dA, dB = cm.coef(cn, s3)
    c, d, e = [mp.mpf(pcA[t]) / SC for t in range(3)]
    prmL = [mp.mpf(pcL[t]) / SC for t in range(5)]
    pc_, qc_ = prmL[0], prmL[1]
    msgs = []
    # family A (12)
    FA = cm.sysF(A_ce, B_ce); slA = [[gk.slope3(FA[i], 4 + j, 8) for j in range(4)] for i in range(4)]
    m = [c, d, e]
    def Fa(y):
        return mp.matrix([y[0]**2 - (m[0]*y[1] + m[1]*y[2] + m[2]*y[3]), y[1]**2 - (y[0] + m[1]*y[2] + A*m[2]*y[3]),
                          y[2]**2 - (y[0] + m[0]*y[1] + B*m[2]*y[3]), y[3]**2 - (y[0] + A*m[0]*y[1] + B*m[1]*y[2])])
    def Ja(y):
        return mp.matrix([[2*y[0], -m[0], -m[1], -m[2]], [-1, 2*y[1], -m[1], -A*m[2]], [-1, -m[0], 2*y[2], -B*m[2]],
                          [-1, -A*m[0], -B*m[1], 2*y[3]]])
    hs = c31.heavy_sols(c, d)
    T0c = [pc_ * qc_, qc_, -pc_]
    ilaw = min(range(len(hs)), key=lambda i: sum(abs(hs[i][j] - T0c[j]) for j in range(3)))
    starts = []
    for i, (y0, y1, y2) in enumerate(hs):
        if i == ilaw: continue
        qq = mp.sqrt(y0 + A * c * y1 + B * d * y2); starts += [[y0, y1, y2, qq], [y0, y1, y2, -qq]]
    solsA = [cm.newton(Fa, Ja, y) for y in starts]
    b2 = int(mp.nint(SC * (min([abs(y[0]) for y in solsA] + [abs(T0c[0])]) ** 2) / 4))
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
            cr, ci_ = int(mp.nint(SC * mp.re(cc))), int(mp.nint(SC * mp.im(cc)))
            return mul(cst(cr, ci_), cm.gCE), ('g', cr, ci_)
        rec = cm.record(D, y, Ja(y), Fp, slA, kfA, [cm.lbCE(b2)])
        DsA.append(D); recsA.append(rec)
    # family B31
    FBs = c31.FB31(A_ce, B_ce); slB = [[gk.slope3(FBs[i], 4 + j, 8) for j in range(4)] for i in range(4)]
    def Fb(Y):
        return mp.matrix([e*e*Y[0]**2 - (c*Y[1] + d*Y[2] + Y[3]), e*e*Y[1]**2 - (Y[0] + d*Y[2] + A*Y[3]),
                          e*e*Y[2]**2 - (Y[0] + c*Y[1] + B*Y[3]), Y[3]**2 - (Y[0] + A*c*Y[1] + B*d*Y[2])])
    def Jb(Y):
        return mp.matrix([[2*e*e*Y[0], -c, -d, -1], [-1, 2*e*e*Y[1], -d, -A], [-1, -c, 2*e*e*Y[2], -B], [-1, -A*c, -B*d, 2*Y[3]]])
    solsB = [cm.newton(Fb, Jb, Y) for Y in c31.famB31_start(c, d, A, B)]
    maxY0 = max((abs(Y[0]) for Y in solsB), default=mp.mpf(1))
    K2 = int(mp.nint(SC * 4 * (maxY0 ** 2 + 1)))
    DsB, recsB = [], []
    for Y in solsB:
        Fp = mp.matrix(4, 4)
        Fp[0, 0], Fp[0, 1], Fp[0, 2] = -Y[1], -Y[2], 2*e*Y[0]**2
        Fp[1, 1], Fp[1, 2], Fp[1, 3] = -Y[2], 2*e*Y[1]**2, -dA*Y[3]
        Fp[2, 0], Fp[2, 2], Fp[2, 3] = -Y[1], 2*e*Y[2]**2, -dB*Y[3]
        Fp[3, 0], Fp[3, 1], Fp[3, 3] = -A*Y[1], -B*Y[2], -(dA*c*Y[1] + dB*d*Y[2])
        D = {'k': 4, 'n': 4, 'F': FBs, 'pc': list(pcA), 'h': list(hA)}
        def kfB(Y):
            g = e*e*(Y[0]**3 + c*Y[1]**3 + d*Y[2]**3) + Y[3]**3; cc = mp.conj(g) / abs(g)
            cr, ci_ = int(mp.nint(SC * mp.re(cc))), int(mp.nint(SC * mp.im(cc)))
            return mul(cst(cr, ci_), c31.gB31CE), ('g', cr, ci_)
        rec = cm.record(D, Y, Jb(Y), Fp, slB, kfB, [cm.ubCE(K2)])
        DsB.append(D); recsB.append(rec)
    # family L (2)
    FLs = FL(A_ce, B_ce); slL = [[gk.slope3(FLs[i], 5 + j, 9) for j in range(4)] for i in range(4)]
    env0 = {t: prmL[t] for t in range(5)}; env0[3] = mp.sqrt(3)
    def FLn(z, prm=None):
        env = dict(env0 if prm is None else prm); env.update({5 + j: z[j] for j in range(4)})
        return [ce_eval(FLs[i], env) for i in range(4)]
    def gLn(z):
        env = dict(env0); env.update({5 + j: z[j] for j in range(4)}); return ce_eval(gLCE, env)
    R = pc_ * qc_ * (1 + A * pc_ - B * qc_)
    J3 = mp.matrix([[2*pc_*qc_, -pc_**2, -qc_**2], [-1, 2*qc_, -qc_**2], [-1, -pc_**2, -2*pc_]])
    pre = []
    for sg3 in (1, -1):
        x3 = sg3 * mp.sqrt(R)
        f0 = FLn([mp.mpc(0)] * 3 + [x3])
        dz = mp.lu_solve(J3, mp.matrix([-f0[0], -f0[1], -f0[2]]))
        z = [dz[0], dz[1], dz[2], x3]
        for _ in range(80):
            st = mp.lu_solve(num_jac(FLn, z), -mp.matrix(FLn(z))); z = [z[j] + st[j] for j in range(4)]
            if mp.norm(st) < mp.mpf(10) ** -40 * (1 + mp.norm(mp.matrix(z))): break
        pre.append(z)
    # psi bounds need provisional records: first pass without extras to get boxes
    DsL, recsL, kills = [], [], []
    for z in pre:
        Jz = num_jac(FLn, z)
        def Fprm(pv_):
            prm = dict(env0); prm.update({t: pv_[t] for t in range(5)}); return FLn(z, prm)
        Fp = num_jac(Fprm, [env0[t] for t in range(5)])
        D = {'k': 5, 'n': 4, 'F': FLs, 'pc': list(pcL), 'h': list(hL)}
        gl = gLn(z); cc = mp.conj(gl) / abs(gl); cr, ci_ = int(mp.nint(SC * mp.re(cc))), int(mp.nint(SC * mp.im(cc)))
        rec = recordK(D, z, Jz, Fp, slL, mul(cst(cr, ci_), gLCE), [lbLCE(b2)])
        DsL.append(D); recsL.append(rec); kills.append(('g', cr, ci_))
    Ks = []
    for i in range(3):
        bnd = max(absbound2(D, psiL[i]) for D in DsL)
        Ks.append(int(mp.ceil(SC * bnd * mp.mpf('1.0001'))) + 1)
    thrs = [int(mp.ceil(mp.mpf(ehi) ** 2 * K / mp.mpf(SC) ** 2)) + 1 for K in Ks]
    esc = []
    for il, (D, rec) in enumerate(zip(DsL, recsL)):
        rec['extra'] += [gk.posA(D, ubPsiCE(i, Ks[i]))[0] for i in range(3)]
        if not rec['kill']:
            if cn == '11' and rec['kcheckA']:
                esc.append(il); rec['kill'] = 'ESCAPER'
                rec['extra'] += [gk.posA(D, bigX3CE(j))[0] for j in range(3)]
    sepA = [any(gk.posA(D, sepPhiCE(i, thrs[i]))[0] for i in range(3)) for D in DsA]
    ok = True
    for kind, recs in (('A', recsA), ('B', recsB), ('L', recsL)):
        for i, rc in enumerate(recs):
            kil = rc['kill'] in (True, 'ESCAPER')
            if not (rc['kcheckA'] and rc['zinvOK'] and rc['nzA'] and kil and all(rc['extra'])):
                ok = False; msgs.append('%s%d fails %s' % (kind, i, {k_: rc[k_] for k_ in ('kcheckA', 'zinvOK', 'nzA', 'kill', 'extra')}))
    for kind, Ds in (('A', DsA), ('B', DsB), ('L', DsL)):
        for i1 in range(len(Ds)):
            for i2 in range(i1 + 1, len(Ds)):
                if not cm.disjA(Ds[i1], Ds[i2]): ok = False; msgs.append('disjA %s %d %d' % (kind, i1, i2))
    if not all(sepA): ok = False; msgs.append('sepA fails %s' % sepA)
    if not ((mp.mpf(ehi) / SC) ** 4 * K2 <= b2 * SC ** 0): pass
    eh = mp.mpf(ehi) / SC
    if not (eh ** 4 * mp.mpf(K2) / SC <= mp.mpf(b2) / SC): ok = False; msgs.append('sep e^4 K2 <= b2 fails')
    if b2 <= 0: ok = False; msgs.append('b2 <= 0')
    if len(esc) > 1: ok = False; msgs.append('two escapers')
    return {'ok': ok, 'msgs': msgs, 'esc': esc, 'DsA': DsA, 'recsA': recsA, 'DsB': DsB, 'DsL': DsL, 'kills': kills, 'b2': b2, 'K2': K2,
            'Ks': Ks, 'thrs': thrs, 'lA': lA, 'lB': lB, 'singular': singular}
def lean_module(modname, cn, R, pcA, hA, pcL, hL, box):
    L = ['import FarS0W1.LawCertDefsV1', '', 'set_option autoImplicit false', 'set_option maxRecDepth 100000',
         'set_option maxHeartbeats 0', '',
         '/-! # %s (farS0w1 lawzone_emit_v1): law-zone sigma-chart census certificate, class %s.' % (modname, cn),
         'Box p [%s, %s] x sigma [%s, %s] x e [%s, %s] (scale 2^80). -/' % tuple(box), '', 'namespace %s' % modname, '',
         'open HA1.GK L8B.F1.Iv P1CN.B4 P1CN.B4.Cert RegMhR1.Mix RegMhR1.Mix31 FarS0W1.Law', '',
         'noncomputable def pcA : List Int := %s' % lean_li(pcA), 'noncomputable def hA : List Int := %s' % lean_li(hA),
         'noncomputable def pcL : List Int := %s' % lean_li(pcL), 'noncomputable def hL : List Int := %s' % lean_li(hL),
         'noncomputable def b2 : Int := %d' % R['b2'], 'noncomputable def K2 : Int := %d' % R['K2'],
         'noncomputable def K0 : Int := %d' % R['Ks'][0], 'noncomputable def K1 : Int := %d' % R['Ks'][1],
         'noncomputable def K2p : Int := %d' % R['Ks'][2],
         'noncomputable def t0 : Int := %d' % R['thrs'][0], 'noncomputable def t1 : Int := %d' % R['thrs'][1],
         'noncomputable def t2 : Int := %d' % R['thrs'][2], '',
         'noncomputable def recsA : List Rec := [', ',\n'.join(cm.lean_rec(D) for D in R['DsA']), '  ]', '',
         'noncomputable def recsB : List Rec := [', ',\n'.join(cm.lean_rec(D) for D in R['DsB']), '  ]', '']
    if R['esc']:
        ie = R['esc'][0]
        others = [il for il in range(len(R['DsL'])) if il != ie]
        L += ['noncomputable def resc : Rec :=', lean_recK(R['DsL'][ie], ('esc',)), '',
              'noncomputable def recsL : List Rec := [', ',\n'.join(lean_recK(R['DsL'][il], R['kills'][il]) for il in others), '  ]', '',
              'theorem ok : certOKLawEsc %s %s pcA hA recsA recsB K2 b2 pcL hL resc recsL K0 K1 K2p t0 t1 t2 = true := by decide +kernel' % (R['lA'], R['lB'])]
    else:
        L += ['noncomputable def recsL : List Rec := [', ',\n'.join(lean_recK(D, k_) for D, k_ in zip(R['DsL'], R['kills'])), '  ]', '',
              'theorem ok : certOKLaw %s %s pcA hA recsA recsB K2 b2 pcL hL recsL K0 K1 K2p t0 t1 t2 = true := by decide +kernel' % (R['lA'], R['lB'])]
    L += ['theorem gA : allGM recsA = true := by decide +kernel', 'theorem gB : allGM recsB = true := by decide +kernel',
          'theorem gL : allGM recsL = true := by decide +kernel', 'theorem hb2 : 0 < b2 := by decide +kernel', '',
          'end %s' % modname, '', '#print axioms %s.ok' % modname, '#print axioms %s.gA' % modname,
          '#print axioms %s.gL' % modname]
    return '\n'.join(L) + '\n'
def main():
    name = sys.argv[1]; p0, p1, s0, s1, e0, e1 = [mp.mpf(v) for v in sys.argv[2:8]]; outd = sys.argv[8]
    classes = sys.argv[9].split(',') if len(sys.argv) > 9 else ['11', '1w', 'w1', 'ww', 'ww2']
    os.makedirs(outd, exist_ok=True)
    qs = [(pp + ee * ss) / (1 + pp) for pp in (p0, p1) for ss in (s0, s1) for ee in (e0, e1)]
    q0, q1 = min(qs), max(qs)
    pcL, hL = map(list, zip(pcm(p0, p1), pcm(q0, q1), pcm(e0, e1), (S3C, S3H), pcm(s0, s1)))
    pcA = [pcm(p0 * p0, p1 * p1)[0], pcm(q0 * q0, q1 * q1)[0], pcm(e0, e1)[0], S3C]
    hA = [pcm(p0 * p0, p1 * p1)[1], pcm(q0 * q0, q1 * q1)[1], pcm(e0, e1)[1], S3H]
    ehi = pcA[2] + hA[2]
    summary = {'name': name, 'box': [str(v) for v in (p0, p1, s0, s1, e0, e1)], 'classes': {}}
    for cn in classes:
        t0 = time.process_time()
        R = build_class(cn, pcA, hA, pcL, hL, ehi)
        mod = 'FarS0W1.LawD.%s_%s' % (name, cn)
        if R['ok']:
            with open(os.path.join(outd, '%s_%s.lean' % (name, cn)), 'w') as f:
                f.write(lean_module(mod, cn, R, pcA, hA, pcL, hL, [mp.nstr(v, 12) for v in (p0, p1, s0, s1, e0, e1)]))
        dt = time.process_time() - t0
        summary['classes'][cn] = {'ok': R['ok'], 'esc': R['esc'], 'msgs': R['msgs'][:6], 'cpu_s': dt, 'Ks': R['Ks'], 'thrs': R['thrs']}
        print('class %-3s ok %s esc %s cpu %.1f s msgs %s' % (cn, R['ok'], R['esc'], dt, R['msgs'][:3]), flush=True)
    with open(os.path.join(outd, '%s.json' % name), 'w') as f: json.dump(summary, f, indent=1, default=str)
if __name__ == '__main__':
    main()
