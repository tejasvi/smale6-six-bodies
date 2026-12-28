#!/usr/bin/env python3
"""fold_cert_nu_v1: NON-UNIFORM (NU) variant of the V2 fold certificate, python mirror.

Target per class at the heaviest-first point: (U) RegY leading solutions have g != 0 and (LS) light-small leading solutions
(exists j, 16 |y3|^3 <= |y_j|^3) have g != 0.  So a record needs the g-kill ONLY if its solution could be uniform or light-small:
each family-A record carries EITHER the g-kill OR the two shape checks on its Krawczyk box
   regCE i j = |y_j|^6 - 256 |y_i|^6 > 0 (non-uniform: not RegY)  AND  lbigCE j' = 256 |y_3|^6 - |y_j'|^6 > 0 for j' < 3 (light body not small);
clusters carry the pair kill OR the same shape checks on the cluster box; B31 records keep the g-kill.
PAIR MODES: 'split' = the 4 lifted fold-pair solutions as ordinary A records (no clusters; good when the pair is far apart, sigma not small);
'cluster' = the two V2 cluster records.  build_fold_nu tries split first, then cluster.  Returns (info, data) like fold_cert_v3.build_fold,
data = (DsA, DsB, DsCl, b2, K2, Kc, bc); shape records have D['kill'] = ('r', i, j) and D['shape'] = True, shape clusters D['shape'] = (i, j).
"""
import json, importlib.util
import mpmath as mp

HERE = __import__('os').path.normpath(__import__('os').path.dirname(__import__('os').path.abspath(__file__)) + '/..')
import os
# shape checks allowed (NU certificate) unless FOLD_NU_SHAPE=0 (then only g-kills: the full ClassCensusAllM certificate, e.g. the Mix31 strip)
ALLOW_SHAPE = os.environ.get('FOLD_NU_SHAPE', '1') != '0'
spec = importlib.util.spec_from_file_location('fc3', HERE + '/py/fold_cert_v3.py')
fc3 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(fc3)
m31, cm, gk, SC, S3C = fc3.m31, fc3.cm, fc3.gk, fc3.SC, fc3.S3C
cst, sub, mul = fc3.cst, fc3.sub, fc3.mul
CLASSES, coef = fc3.CLASSES, fc3.coef


def regCE(i, j):
    """|y_j|^6 - 256 |y_i|^6 (P1CN.B4.Cert.regCE i j)"""
    return sub(fc3.cube(cm.nsq(j)), mul(cst(256 * SC, 0), fc3.cube(cm.nsq(i))))


def lbigCE(j):
    """256 |y_3|^6 - |y_j|^6 (the light body is not small)"""
    return sub(mul(cst(256 * SC, 0), fc3.cube(cm.nsq(3))), fc3.cube(cm.nsq(j)))


def shape_ok(D, y):
    a = [abs(complex(v)) for v in y]
    i0 = min(range(4), key=lambda j: a[j])
    j1 = max(range(4), key=lambda j: a[j])
    okr = gk.posA(D, regCE(i0, j1))[0]
    okl = all(gk.posA(D, lbigCE(j))[0] for j in range(3))
    return okr and okl, i0, j1


def build_fold_nu(cname, pc, h, ehi, pairmode=None):
    if pairmode is None:
        info, data = build_fold_nu(cname, pc, h, ehi, 'split')
        if info['ok'] and data is not None:
            return info, data
        info2, data2 = build_fold_nu(cname, pc, h, ehi, 'cluster')
        if info2['ok'] and data2 is not None:
            return info2, data2
        info3, data3 = build_fold_nu(cname, pc, h, ehi, 'lift')
        if info3['ok'] and data3 is not None:
            return info3, data3
        info['msg'] = info['msg'][:4] + ['--- cluster mode:'] + info2['msg'][:4] + ['--- lift mode:'] + info3['msg'][:4]
        return info, data
    A_ce, B_ce, lA, lB, singular = CLASSES[cname]
    s3 = mp.mpf(S3C) / SC
    A, B, dA, dB = coef(cname, s3)
    info = {'class': cname, 'ok': True, 'msg': [], 'pairmode': pairmode, 'nshape': 0}
    c, d, e = [mp.mpf(pc[t]) / SC for t in range(3)]
    m = [c, d, e]
    FA = cm.sysF(A_ce, B_ce)
    slA = [[gk.slope3(FA[i], 4 + j, 8) for j in range(4)] for i in range(4)]

    def Fa(y):
        return mp.matrix([y[0]**2 - (m[0]*y[1] + m[1]*y[2] + m[2]*y[3]), y[1]**2 - (y[0] + m[1]*y[2] + A*m[2]*y[3]),
                          y[2]**2 - (y[0] + m[0]*y[1] + B*m[2]*y[3]), y[3]**2 - (y[0] + A*m[0]*y[1] + B*m[1]*y[2])])

    def Ja(y):
        return mp.matrix([[2*y[0], -m[0], -m[1], -m[2]], [-1, 2*y[1], -m[1], -A*m[2]], [-1, -m[0], 2*y[2], -B*m[2]],
                          [-1, -A*m[0], -B*m[1], 2*y[3]]])

    hs = m31.heavy_sols(c, d)
    if len(hs) != 7:
        info['ok'] = False; info['msg'].append('heavy count %d' % len(hs)); return info, None
    best = None
    for i1 in range(7):
        for i2 in range(i1 + 1, 7):
            dd = float(mp.norm(mp.matrix(hs[i1]) - mp.matrix(hs[i2])))
            if best is None or dd < best[0]:
                best = (dd, i1, i2)
    T, T1 = hs[best[1]], hs[best[2]]

    def lift(y, sg):
        return [y[0], y[1], y[2], sg * mp.sqrt(y[0] + A * c * y[1] + B * d * y[2])]

    if pairmode == 'split':
        startsA = [lift(hs[i], sg) for i in range(7) for sg in (1, -1)]
        pairs = []
    elif pairmode == 'lift':
        # LIFT pair (as fold_cert_v4 mode lift): the heavy triple with the smallest lift radicand R = y0 + A c y1 + B d y2 gives one
        # cluster (its two lifts +-sqrt(R) merge as R -> 0); the other 6 triples x 2 lifts = 12 A records
        Rs = [abs(hs[i][0] + A * c * hs[i][1] + B * d * hs[i][2]) for i in range(7)]
        iT = min(range(7), key=lambda i: Rs[i])
        startsA = [lift(hs[i], sg) for i in range(7) if i != iT for sg in (1, -1)]
        pairs = [(lift(hs[iT], 1), lift(hs[iT], -1))]
    else:
        startsA = [lift(hs[i], sg) for i in range(7) if i not in (best[1], best[2]) for sg in (1, -1)]
        pairs = []
        for sg in (1, -1):
            yp = lift(T, sg)
            q1 = lift(T1, 1); q2 = lift(T1, -1)
            ym = q1 if mp.norm(mp.matrix(q1) - mp.matrix(yp)) < mp.norm(mp.matrix(q2) - mp.matrix(yp)) else q2
            pairs.append((yp, ym))
    solsA = [cm.newton(Fa, Ja, y) for y in startsA]
    FBs = m31.FB31(A_ce, B_ce)

    def Fb(Y):
        return mp.matrix([e*e*Y[0]**2 - (c*Y[1] + d*Y[2] + Y[3]), e*e*Y[1]**2 - (Y[0] + d*Y[2] + A*Y[3]),
                          e*e*Y[2]**2 - (Y[0] + c*Y[1] + B*Y[3]), Y[3]**2 - (Y[0] + A*c*Y[1] + B*d*Y[2])])

    def Jb(Y):
        return mp.matrix([[2*e*e*Y[0], -c, -d, -1], [-1, 2*e*e*Y[1], -d, -A], [-1, -c, 2*e*e*Y[2], -B],
                          [-1, -A*c, -B*d, 2*Y[3]]])
    solsB = [cm.newton(Fb, Jb, Y) for Y in m31.famB31_start(c, d, A, B)]
    solsB = [Y for Y in solsB if mp.norm(Y) > mp.mpf(10) ** (-20)]
    maxY0 = max(abs(Y[0]) for Y in solsB) if solsB else mp.mpf(1)
    K2 = int(mp.nint(SC * 4 * (maxY0 ** 2 + 1)))
    b2 = int(mp.ceil(4 * ehi ** 4 * K2)) + 1
    maxYall = max(abs(Y[j]) for Y in solsB for j in range(4)) if solsB else mp.mpf(1)
    Kc = int(mp.nint(SC * 4 * (maxYall ** 2 + 1)))
    bc = int(mp.ceil(4 * ehi ** 2 * Kc)) + 1
    DsA, recsA = [], []
    for y in solsA:
        Fp = mp.matrix(4, 4)
        Fp[0, 0], Fp[0, 1], Fp[0, 2] = -y[1], -y[2], -y[3]
        Fp[1, 1], Fp[1, 2], Fp[1, 3] = -y[2], -A*y[3], -dA*m[2]*y[3]
        Fp[2, 0], Fp[2, 2], Fp[2, 3] = -y[1], -B*y[3], -dB*m[2]*y[3]
        Fp[3, 0], Fp[3, 1], Fp[3, 3] = -A*y[1], -B*y[2], -(dA*m[0]*y[1] + dB*m[1]*y[2])
        D = {'k': 4, 'n': 4, 'F': FA, 'pc': list(pc), 'h': list(h)}

        def kfA(y):
            kce, kd, _ = fc3.gkill(m, y)
            return kce, kd
        try:
            rec = cm.record(D, y, Ja(y), Fp, slA, kfA, [cm.lbCE(b2)])
        except Exception as ex:
            info['ok'] = False; info['msg'].append('A record exception %s' % ex); return info, None
        if ALLOW_SHAPE and not rec['kill'] and rec['tune'] and rec['kcheckA'] and rec['zinvOK']:
            try:
                oks, i0, j1 = shape_ok(D, y)
            except Exception:
                oks = False
            if oks:
                rec['kill'] = True; D['kill'] = ('r', i0, j1); D['shape'] = True; info['nshape'] += 1
        DsA.append(D); recsA.append(rec)
    slB = [[gk.slope3(FBs[i], 4 + j, 8) for j in range(4)] for i in range(4)]
    DsB, recsB = [], []
    for Y in solsB:
        Fp = mp.matrix(4, 4)
        Fp[0, 0], Fp[0, 1], Fp[0, 2] = -Y[1], -Y[2], 2*e*Y[0]**2
        Fp[1, 1], Fp[1, 2], Fp[1, 3] = -Y[2], 2*e*Y[1]**2, -dA*Y[3]
        Fp[2, 0], Fp[2, 2], Fp[2, 3] = -Y[1], 2*e*Y[2]**2, -dB*Y[3]
        Fp[3, 0], Fp[3, 1], Fp[3, 3] = -A*Y[1], -B*Y[2], -(dA*c*Y[1] + dB*d*Y[2])
        D = {'k': 4, 'n': 4, 'F': FBs, 'pc': list(pc), 'h': list(h)}

        def kfB(Y):
            g = e*e*(Y[0]**3 + c*Y[1]**3 + d*Y[2]**3) + Y[3]**3; cc = mp.conj(g) / abs(g)
            cr, ci = int(mp.nint(SC * mp.re(cc))), int(mp.nint(SC * mp.im(cc)))
            return mul(cst(cr, ci), m31.gB31CE), ('g', cr, ci)
        try:
            rec = cm.record(D, Y, Jb(Y), Fp, slB, kfB, [cm.ubCE(K2)] + [sub(cst(Kc, 0), cm.nsq(j)) for j in range(4)])
        except Exception as ex:
            info['ok'] = False; info['msg'].append('B record exception %s' % ex); return info, None
        DsB.append(D); recsB.append(rec)
    DsCl, DsC, cinfos = [], [], []
    for (yp, ym) in pairs:
        try:
            okc, Dcl, Dc, ci = fc3.cluster_record(A_ce, B_ce, yp, ym, pc, h, bc, m)
        except Exception as ex:
            info['ok'] = False; info['msg'].append('cluster exception %s' % ex); return info, None
        if ALLOW_SHAPE and not okc and not ci['kill'] and ci['kcheckA'] and ci['zinvOK'] and ci['bound'] and ci['nzA'] and ci['lb']:
            s = [complex(Dc['cR'][j] / SC, Dc['cI'][j] / SC) for j in range(4)]
            try:
                oks, i0, j1 = shape_ok(Dc, s)
            except Exception:
                oks = False
            if oks:
                okc = True; Dcl['shape'] = (i0, j1); ci['shape'] = [i0, j1]; info['nshape'] += 1
        DsCl.append(Dcl); DsC.append(Dc); cinfos.append(ci)
        if not okc:
            info['ok'] = False; info['msg'].append('cluster fails %s' % json.dumps({k: ci[k] for k in ci if k not in ('E_list', 's')}))
    want = 14 if singular else 15
    if len(DsA) + len(DsB) + 2 * len(DsCl) != want:
        info['ok'] = False; info['msg'].append('count %d + %d + 2*%d != %d' % (len(DsA), len(DsB), len(DsCl), want))
    for kind, recs in (('A', recsA), ('B', recsB)):
        for i, rc in enumerate(recs):
            if not (rc['kcheckA'] and rc['zinvOK'] and rc['nzA'] and rc['kill'] and all(rc['extra'])):
                info['ok'] = False
                info['msg'].append('%s%d fails %s' % (kind, i, json.dumps({k: rc[k] for k in ('tune', 'kcheckA', 'zinvOK', 'nzA', 'kill', 'extra', 'rmax')})))
    for kind, Ds in (('A', DsA), ('B', DsB), ('C', DsC)):
        for i1 in range(len(Ds)):
            for i2 in range(i1 + 1, len(Ds)):
                if not cm.disjA(Ds[i1], Ds[i2]):
                    info['ok'] = False; info['msg'].append('disjA %s %d %d' % (kind, i1, i2))
    for i1, D in enumerate(DsA):
        for i2, Dc in enumerate(DsC):
            if not cm.disjA(D, Dc):
                info['ok'] = False; info['msg'].append('disjA A%d C%d' % (i1, i2))
    sep_ok = ehi ** 4 * K2 <= b2 and ehi ** 2 * Kc <= bc and ehi <= 1
    if not sep_ok:
        info['ok'] = False; info['msg'].append('separation fails')
    info.update({'nA': len(DsA), 'nB': len(DsB), 'nC': len(DsCl), 'b2': b2, 'K2': K2, 'Kc': Kc, 'bc': bc, 'sep_ok': bool(sep_ok)})
    return info, (DsA, DsB, DsCl, b2, K2, Kc, bc)
