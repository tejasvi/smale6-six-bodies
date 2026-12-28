import os
import sys
import json
import gzip
import time
import hashlib
import argparse
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)
import start_values
import e0_lib_v1 as L
import s0_erows_v2 as ER2
import s0_epilotA_v1 as A1
import s0_epilotA_v2 as A2
np, NB, PZ, EPI, ER, R, KL = (L.np, L.NB, L.PZ, L.EPI, L.ER, L.R, L.KL)
k2 = L.k2
CHARTS = ('A_reg', 'A_light')

def root_rows_E0A(G, Bd, eps, m, Ap, z7, WT):
    pE, uE, h1, h3, r, v2, v3 = z7
    m3v = Bd.mul(Bd.mul(m, m), m)
    e3 = Bd.mul(Bd.mul(eps, eps), eps)
    rows8, info = ER2.root_rows_X(G, eps, Bd.one(), Ap, (pE, uE, h1, h3, h1, r, v2, v3), WT, Bd.mul(e3, m3v))
    E6_0 = G.sub(G.mul(G.mul(h1, h1), h1), G.mul(G.mul(h3, h3), h3))
    return [rows8[0], rows8[1], rows8[2], E6_0, rows8[5], rows8[6], rows8[7]]

def root_fn_A(WT, rexp, cexp):

    def fn(Bd):
        G = ER.BAlg(Bd)
        z = [Bd.mul(k2(Bd, cexp[j]), Bd.fv(j)) for j in range(7)]
        rows = root_rows_E0A(G, Bd, Bd.pv(0), Bd.pv(1), Bd.pv(2), z, WT)
        return [Bd.mul(k2(Bd, rexp[i]), rr) for i, rr in enumerate(rows)]
    return fn

def class_fn_A(name, chart, rcexp, rexp, cexp):

    def fn(Bd):
        G = ER.BAlg(Bd)
        pE, uE, h1, h3, r, v2, v3 = [Bd.mul(k2(Bd, rcexp[j]), Bd.pv(3 + j)) for j in range(7)]
        K, rE = L.KrE(G, name, h3, r)
        zr = (pE, uE, h1, h3, K, rE, v2, v3)
        zc = [Bd.mul(k2(Bd, cexp[j]), Bd.fv(j)) for j in range(5)]
        m = Bd.pv(1)
        m3v = Bd.mul(Bd.mul(m, m), m)
        sx, st, mu = ER2.chart_params(G, chart, m, m3v)
        rows, _ = ER2.class_rows_X(G, Bd.pv(0), Bd.pv(2), zr, zc, sx, st, mu)
        return [Bd.mul(k2(Bd, rexp[i]), rr) for i, rr in enumerate(rows)]
    return fn

def seeds_A(pt, mc):
    L.mp.mp.dps = 40
    P = L.point(pt)
    c = complex
    u, a, pE, h1, h3 = (c(P['u']), c(P['a']), c(P['pE']), c(P['h1']), c(P['h3']))
    v2 = -u / (3 * a + pE)
    root = [pE, u, h1, h3, c(L.w3), v2, -1j * v2]
    out = {}
    for name, rE_, K_ in L.clusters(P):
        Lm = L.limit(P, rE_, K_)
        Ld = dict(((k_, c(v)) for k_, v in Lm.items() if k_ != 'folds'))
        rE, K = (c(rE_), c(K_))
        S0, Rq, cq, alpha, kapK = (Ld['S0'], Ld['R'], Ld['c'], Ld['alpha1'], Ld['kapK'])
        rr = start_values.roots([S0, 0, Rq, 0, 0, cq * mc ** 3])
        w0 = start_values.half(-Rq / S0)
        reg = sorted(rr, key=lambda z: min(abs(z - w0), abs(z + w0)))[:2]
        cls = []
        for w in reg:
            t = Ld['T0'] / w ** 3
            x2 = w ** 2
            cls.append([w, t, (x2 + a * alpha / (1 - a)) / (2 * h1 * a * (1 - a)), (rE ** 2 * x2 + a * alpha / (1 + a)) / (-2 * h3 * a * (1 + a)), kapK * K * mc ** 3 * t])
        out[name, 'A_reg'] = cls
        if abs(mc) > 0:
            rl = sorted(start_values.roots([S0 * mc ** 2, 0, Rq, 0, 0, cq]), key=lambda z: abs(z))[:3]
        else:
            rl = [start_values.third_plain(-cq / Rq) * start_values.turn(j) for j in range(3)]
        cls = []
        for w in rl:
            t = Ld['T0'] / w ** 3
            x2 = mc ** 2 * w ** 2
            cls.append([w, t, (x2 + a * alpha / (1 - a)) / (2 * h1 * a * (1 - a)), (rE ** 2 * x2 + a * alpha / (1 + a)) / (-2 * h3 * a * (1 + a)), kapK * K * t])
        out[name, 'A_light'] = cls
    return (P, root, out)

def kill_prog_A(name, chart, rcexp, cexp, ONE):
    Bd = L.Builder(ONE, 5)
    G = ER.BAlg(Bd)
    eps, m, Ap = (Bd.pv(0), Bd.pv(1), Bd.pv(2))
    pE, uE, h1, h3, r, v2, v3 = [Bd.mul(k2(Bd, rcexp[j]), Bd.pv(3 + j)) for j in range(7)]
    K, rE = L.KrE(G, name, h3, r)
    w, t, e12, e13, kap = [Bd.mul(k2(Bd, cexp[j]), Bd.fv(j)) for j in range(5)]
    m2v = G.mul(m, m)
    m3v = G.mul(m2v, m)
    if chart == 'A_reg':
        lead, sx2, st = (m3v, None, m3v)
    else:
        lead, sx2, st = (m2v, m2v, None)
    e2 = G.mul(eps, eps)
    D = ER.DA(G, e2)
    Du = ER.Du
    e3 = G.mul(e2, eps)
    m1 = Du(None, G.mul(e3, m3v))
    A = Du(Ap, None)
    one, half = (D.c(1), D.c(Fr(1, 2)))
    h = D.mul(m1, A)
    om = D.sub(one, m1)
    M2 = D.mul(D.mul(om, D.add(one, h)), half)
    M3 = D.mul(D.mul(om, D.sub(one, h)), half)
    u2 = Du(uE, v2)
    u3 = Du(G.mul(G.cst(Fr(0), Fr(-1)), uE), v3)
    a, b = (D.sq(u2), D.sq(u3))
    rho = Du(rE, t if st is None else G.mul(st, t))
    h12, h13 = (Du(h1, e12), Du(h3, e13))
    wD = Du(w, None)
    e4L = Du(None, G.mul(e2, lead))
    Nm = D.mul(D.mul(a, b), D.add(e4L, D.mul(wD, D.add(D.mul(M2, a), D.mul(D.mul(M3, b), rho)))))
    ww = G.mul(w, w)
    sw2 = Du(None, ww if sx2 is None else G.mul(sx2, ww))
    t1 = D.mul(D.mul(D.mul(M2, b), D.pw(h12, 3)), D.sub(D.sq(a), sw2))
    t2 = D.mul(D.mul(D.mul(D.mul(M3, a), D.pw(h13, 3)), rho), D.sub(D.sq(b), D.mul(D.sq(rho), sw2)))
    L0 = D.mul(wD, D.add(t1, t2))
    if name in ('C0p', 'C0m'):
        oL, oN = (L0.v1, Nm.v1)
    else:
        oL, oN = (D.full(L0), D.full(Nm))
    Z = Bd.cst(0, 0)
    outs = [Z, Z, oL, oN]
    prog, pos = Bd.emit(outs)
    KO = [pos[o] for o in outs]
    sha = hashlib.sha256(json.dumps([list(t_) for t_ in prog]).encode()).hexdigest()[:16]
    return (prog, KO, sha)

def kill_prog_PrA(name, rcexp, cexp, ONE):
    Bd = L.Builder(ONE, 5)
    mul, add, sub = (Bd.mul, Bd.add, Bd.sub)
    G = ER.BAlg(Bd)
    eps, m, Ap = (Bd.pv(0), Bd.pv(1), Bd.pv(2))
    pE, uE, h1, h3, r, v2, v3 = [mul(k2(Bd, rcexp[j]), Bd.pv(3 + j)) for j in range(7)]
    K, rE = L.KrE(G, name, h3, r)
    w, t, e12, e13, kap = [mul(k2(Bd, cexp[j]), Bd.fv(j)) for j in range(5)]
    one = Bd.one()
    half = Bd.cst(ONE // 2, 0)
    e2 = mul(eps, eps)
    m3v = mul(mul(m, m), m)
    m1 = mul(mul(mul(e2, e2), eps), m3v)
    hA = mul(m1, Ap)
    om = sub(one, m1)
    m2 = mul(mul(om, add(one, hA)), half)
    m3 = mul(mul(om, sub(one, hA)), half)
    u2 = add(uE, mul(e2, v2))
    a = mul(u2, u2)
    rho = add(rE, mul(mul(e2, m3v), t))
    x = mul(eps, w)
    y = mul(x, rho)
    h13 = add(h3, mul(e2, e13))
    hx = add(K, mul(e2, kap))
    P = add(m2, mul(m1, a))
    Qp = mul(mul(w, w), add(add(one, rho), mul(rho, rho)))
    Q = mul(e2, Qp)
    Ac = mul(om, Ap)
    y3 = mul(mul(y, y), y)
    omy3 = sub(one, y3)
    inner = add(mul(mul(Bd.neg(m2), a), omy3), mul(Q, add(mul(mul(Ac, add(m2, m3)), y), mul(mul(m2, a), x))))
    Nm = mul(P, add(mul(Q, P), mul(a, inner)))
    P2 = mul(P, P)
    a2 = mul(a, a)
    hxc, h13c = (mul(mul(hx, hx), hx), mul(mul(h13, h13), h13))
    t1x = add(mul(mul(mul(a2, omy3), add(one, rho)), P2), mul(mul(mul(mul(m2, a), add(P, m3)), add(Ac, a)), mul(x, Q)))
    L0 = sub(mul(mul(hxc, rho), t1x), mul(mul(mul(h13c, y), Q), sub(mul(mul(m3, m3), a2), mul(mul(y, y), P2))))
    outs = [Qp, P, L0, Nm]
    prog, pos = Bd.emit(outs)
    KO = [pos[o] for o in outs]
    sha = hashlib.sha256(json.dumps([list(t_) for t_ in prog]).encode()).hexdigest()[:16]
    return (prog, KO, sha)

def box_pins_A(ly, b):
    return A1.EBoxA(Fr(b['ec'][0]), Fr(b['ec'][1]), Fr(b['er']), Fr(b['mc'][0]), Fr(b['mc'][1]), Fr(b['mr']), Fr(b['Ac']), Fr(b['rA'])).pins(ly)

def rA_need_A(pt, ec, er, Ac):
    P = L.point(pt)
    AE = Fr(L.mp.nstr(P['pE'].real / 3, 40))
    ecr, eci, er = (Fr(ec[0]), Fr(ec[1]), Fr(er))
    e1 = abs(ecr) + abs(eci)
    return abs(AE + (ecr * ecr - eci * eci) / 3 - Fr(Ac)) + (2 * e1 * er + er * er) / 3 + Fr(1, 2 ** 50)

def Ac_A(pt, ec, bits=10):
    P = L.point(pt)
    ecr, eci = (float(Fr(ec[0])), float(Fr(ec[1])))
    return Fr(round((float(P['pE'].real) + ecr * ecr - eci * eci) / 3 * 2 ** bits), 2 ** bits)

def t_range_A(pt, b):
    e1 = abs(Fr(b['ec'][0])) + abs(Fr(b['ec'][1])) + Fr(b['er'])
    mb = abs(Fr(b['mc'][0])) + abs(Fr(b['mc'][1])) + Fr(b['mr'])
    P = L.point(pt)
    tq = Fr(L.mp.nstr(P['pE'].imag, 40))
    dv = e1 ** 2 + Fr(1, 2 ** 50)
    s2 = min(Fr(1, 4096), e1 ** 5 * mb ** 3)
    U0, U1 = (tq - dv, tq + dv)
    return (1 - max(U1, 0) * s2, 1 - min(U0, 0) * s2)

def disj_A(ly, rec):
    b = rec['box']
    mb = abs(Fr(b['mc'][0])) + abs(Fr(b['mc'][1])) + Fr(b['mr'])
    e1 = abs(Fr(b['ec'][0])) + abs(Fr(b['ec'][1])) + Fr(b['er'])
    unres = 0
    det = dict(in_cluster={}, cross_reg_light={})
    tmax, kmax = ({}, {})
    for n in L.CLUSTERS:
        cls = rec['clusters'][n]['classes']
        reg = [c for c in cls if c['chart'] == 'A_reg']
        lig = [c for c in cls if c['chart'] == 'A_light']
        for nm, grp in (('reg', reg), ('light', lig)):
            if len(grp) >= 2:
                dj = NB.disj_record('E0_chartA_%s_%s' % (n, nm), '2', grp)
                det['in_cluster']['%s_%s' % (n, nm)] = dict(classes=dj['classes'], unresolved=dj['unresolved'])
                unres += len(dj['unresolved'])
        xs = []
        for cr in reg:
            for cl in lig:
                o = A2.cross_sep(ly, cr, cl, mb)
                xs.append(dict(reg=cr['c'], light=cl['c'], ok=o['ok']))
                unres += 0 if o['ok'] else 1
        det['cross_reg_light'][n] = xs
        tmax[n] = max([mb ** 3 * L.class_hi(ly, c, 1) for c in reg] + [L.class_hi(ly, c, 1) for c in lig] or [Fr(0)])
        kmax[n] = max([L.class_hi(ly, c, 4) for c in cls] or [Fr(0)])
        unres += 5 - len(cls) + (0 if len(reg) == 2 and len(lig) == 3 else 1)
    cross = L.cross_clusters(ly, rec['root_tube'], e1, tmax, kmax)
    det['cross_clusters'] = cross
    unres += sum((0 if c['ok'] else 1 for c in cross))
    return (unres, det)

def run(a):
    t0 = time.time()
    WT = ER.w_terms()
    ly = NB.Systems(a.d).ly
    pt = int(a.pt)
    ecr, eci = (Fr(v) for v in a.ec.split(','))
    mcr, mci = (Fr(v) for v in a.mc.split(','))
    er, mr, Ac, rA = (Fr(a.er), Fr(a.mr), Fr(a.Ac), Fr(a.rA))
    assert rA >= rA_need_A(pt, (ecr, eci), er, Ac), 'rA too small'
    box = A1.EBoxA(ecr, eci, er, mcr, mci, mr, Ac, rA)
    pins = box.pins(ly)
    N, d = (a.N, ly.d)
    T3 = PZ.torus3(N)

    def pv_step(sv):
        return box.fpins(sv * T3[0], sv * T3[1], sv * T3[2])
    ec = complex(float(ecr), float(eci))
    mc = complex(float(mcr), float(mci))
    pv0 = [np.array([ec]), np.array([mc]), np.array([complex(float(Ac))])]
    P, rseed, cseeds = seeds_A(pt, mc)
    w, rexp, cexp, err0 = EPI.scales(ly, root_fn_A(WT, [0] * 7, [0] * 7), 7, rseed, pv0)
    rsys, rchk = L.chk_of(ly, 7, root_fn_A(WT, rexp, cexp))
    L._RC[id(rchk)] = (list(rexp), list(cexp))
    zsc = [w[j] / 2.0 ** cexp[j] for j in range(7)]
    zr_t, rbad, rpath = PZ.track(rsys, zsc, lambda si, sv: pv_step(sv), n_iter=4)
    rres = NB.fit_and_check(ly, rsys, rchk, zr_t, 7, pv_step(1.0), pins, N, d, 2)
    rt = dict(ok=False, rad=rres['rad'], maxBrow=rres['maxBrow'], cond=rres['cond'], rexp=rexp, cexp=cexp, prog_sha16=rchk.sha16, newton0=err0, track_bad=int(rbad), unknowns='(pE, uE, h1, h3, r, v2, v3)', rows='E1, E3, E4, E6_0, Rr, RQ_X, RA_X (Delta = 1)')
    out = dict(kind='n3_E0_chartA_tube', version=0, point=pt, box=dict(ec=[str(ecr), str(eci)], er=str(er), mc=[str(mcr), str(mci)], mr=str(mr), Ac=str(Ac), rA=str(rA)), pins_meaning=['eps = ec + er z0 (p = pE + eps^2)', 'm = mc + mr z1 (m1 = eps^5 m^3)', 'A = Ac + rA z2 (Tau = -i (p - 3 A))'], rows='s0_erows_v2 class rows (A_reg, A_light) with cluster (K, rE); E0 root rows', layout=dict(n=3, d=d, N=N, SC=ly.SC, s=ly.s), root_tube=rt, E0_block=None, clusters={}, open=[], code=L.code_pins())
    blk = None
    okb, why = (False, 'root tube')
    if rres['ok']:
        okb, why, cenD, rad, blk = L.e0_block_root(ly, rchk, rres, pins)
    out['E0_block'] = blk
    print('pt %d chart A ec %s er %s mr %s: root ok %s E0 block %s (%s) (%.1f s)' % (pt, (str(ecr), str(eci)), er, mr, rres['ok'], okb, why, time.time() - t0), flush=True)
    if not okb:
        out['summary'] = dict(npass=0, n=20, root_ok=False, why=why, disj_unresolved=1, cpu_s=time.time() - t0)
        return out
    rt.update(ok=True, rad=[int(v) for v in rad], cen=NB.dig(ly, cenD), Y=[NB.dig(ly, r_) for r_ in rres['YD']])
    rmods = PZ.tube_models(ly, dict(cenD=cenD, rad=rad))
    pvc = pv0 + [np.array([zsc[j]]) for j in range(7)]
    for name in L.CLUSTERS:
        okc = []
        for chart in CHARTS:
            for ci, cs in enumerate(cseeds[name, chart]):
                tc = time.time()
                rec = dict(cluster=name, chart=chart, c=ci, w_seed=[complex(cs[0]).real, complex(cs[0]).imag])
                try:
                    wc, rx, cx, e0c = EPI.scales(ly, class_fn_A(name, chart, rt['cexp'], [0] * 5, [0] * 5), 5, cs, pvc)
                    ssys, chk = L.chk_of(ly, 5, class_fn_A(name, chart, rt['cexp'], rx, cx))
                    zc = [wc[j] / 2.0 ** cx[j] for j in range(5)]
                    zt, sbad, _ = PZ.track(ssys, zc, lambda si, sv: pv_step(sv) + rpath[si], n_iter=4)
                    sres = NB.fit_and_check(ly, ssys, chk, zt, 5, pv_step(1.0) + rpath[-1], pins + rmods, N, d, 2)
                    if not sres['ok']:
                        s2 = NB.fit_and_check(ly, ssys, chk, zt, 5, pv_step(1.0) + rpath[-1], pins + rmods, N, d, 6)
                        if s2['ok']:
                            sres = s2
                            rec['dY'] = 6
                    nz = sres['ok'] and NB.nz_ok(ly, sres['cenD'][0], sres['rad'][0])
                    rec.update(ok=bool(nz), maxBrow=float(sres['maxBrow']), cond=float(sres['cond']), tail=float(max(sres['tails'])), track_bad=int(sbad), rexp=rx, cexp=cx, prog_sha16=chk.sha16, rad=[int(v) for v in sres['rad']], newton0=e0c, w_cen=[wc[0].real, wc[0].imag])
                    if sres['ok'] and (not nz):
                        rec['err'] = 'w guard0'
                    if nz:
                        rec['cen'] = NB.dig(ly, sres['cenD'])
                        rec['Y'] = [NB.dig(ly, r_) for r_ in sres['YD']]
                except (np.linalg.LinAlgError, AssertionError, ValueError, FloatingPointError, OverflowError, KeyError) as ex:
                    rec.update(ok=False, err='%s: %s' % (type(ex).__name__, ex))
                rec['sec'] = time.time() - tc
                (okc if rec.get('ok') else out['open']).append(rec)
                print('  %s %s c%d ok %-5s maxBrow %.3g %.1f s %s' % (name, chart, ci, rec.get('ok'), rec.get('maxBrow', float('nan')), rec['sec'], rec.get('err', '')), flush=True)
        out['clusters'][name] = dict(classes=okc)
    unres, det = disj_A(ly, out)
    out['disj'] = det
    npass = sum((len(out['clusters'][n]['classes']) for n in L.CLUSTERS))
    out['summary'] = dict(npass=npass, n=20, root_ok=True, fails=[(r['cluster'], r['chart'], r['c']) for r in out['open']], disj_unresolved=unres, cpu_s=time.time() - t0)
    return out

def kill(rec, stored=None):
    t0 = time.time()
    ly = NB.Systems(rec['layout']['d']).ly
    pins = box_pins_A(ly, rec['box'])
    rt = rec['root_tube']
    rmods = L.root_models(ly, rt)
    Tr = t_range_A(int(rec['point']), rec['box'])
    cls = []
    for n in L.CLUSTERS:
        for cl in rec['clusters'][n]['classes']:
            pr = n in ('C0p', 'C0m') and cl['chart'] == 'A_reg'
            if pr:
                prog, KO, sha = kill_prog_PrA(n, rt['cexp'], cl['cexp'], ly.ONE)
            else:
                prog, KO, sha = kill_prog_A(n, cl['chart'], rt['cexp'], cl['cexp'], ly.ONE)
            ok, (A1_, M5, L0, Nm) = KL.kill_eval(ly, prog, KO, NB.pairs_of(ly, cl['cen']), [int(r_) for r_ in cl['rad']], pins + rmods, [])
            if pr:
                ok = bool(ok and KL.lo_ok(ly, A1_, 1) and KL.lo_ok(ly, M5, 1))
            key = '%s_%s_c%d' % (n, cl['chart'], cl['c'])
            v = L.verdict(ly, n, bool(ok), A1_, M5, L0, Nm, (stored or {}).get(key), Tr)
            if pr and v['kill']:
                v['kill'] = v['kill'] + '_PrA'
            ent = dict(key=key, cluster=n, chart=cl['chart'], c=cl['c'], prog_sha16=sha, eval_ok=bool(ok), kill=v['kill'], test=v['test'], seed=v['seed'], forms='PrA' if pr else 'A')
            if v.get('margin') is not None:
                ent['margin'] = v['margin']
            cls.append(ent)
    return dict(kind='e0_kill', version=1, chart='A', classes=cls, summary=dict(n=len(cls), killed=sum((1 for c in cls if c['kill'])), cpu_s=time.time() - t0))
