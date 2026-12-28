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
import e0_leafB_v1 as LB
from ptm_pp_gen_v1 import newton
import b1rec_v2 as B1E
import ptm_liftk2r_v1 as K2
import s0_epair_v1 as EPA
import s0_epairkill_v1 as PK1
np, NB, PZ, EPI, ER, R, KL, KC = (L.np, L.NB, L.PZ, L.EPI, L.ER, L.R, L.KL, L.KC)
Builder = L.Builder
k2 = L.k2
UN = ['xi', 't', 'e12', 'e13', 'kap']

def pair_z(Bd, g, c0q, se):
    ONE = Bd.ONE
    others = [k for k in range(5) if k != g]
    z = [None] * 5
    tg = Bd.fv(0)
    if se > 0:
        tg = Bd.smul(1 << se, tg)
    elif se < 0:
        tg = Bd.mul(Bd.cst(ONE >> -se, 0), tg)
    z[g] = Bd.add(Bd.cst(c0q[0] * (ONE >> 20), c0q[1] * (ONE >> 20)), tg)
    for j, k in enumerate(others):
        z[k] = Bd.fv(1 + j)
    return (z, others)

def chart_pair_E0(name, g, c0q, se, rcexp, rexp, ONE):
    Bd = Builder(ONE, 5)
    z, others = pair_z(Bd, g, c0q, se)
    G = ER.BAlg(Bd)
    pE, uE, h1, h3, r, v2, v3 = [Bd.mul(k2(Bd, rcexp[j]), Bd.pv(3 + j)) for j in range(7)]
    K, rE = L.KrE(G, name, h3, r)
    zr = (pE, uE, h1, h3, K, rE, v2, v3)
    rows, _ = ER.class_rows_B(G, Bd.pv(0), Bd.pv(1), Bd.pv(2), zr, z)
    rows = [Bd.mul(k2(Bd, rexp[i]), rr) for i, rr in enumerate(rows)]
    eps = Bd.pv(0)
    xi, tB, e12, e13, kap = z
    e2 = Bd.mul(eps, eps)
    one = Bd.one()
    x = Bd.mul(eps, xi)
    rho = Bd.add(rE, Bd.mul(e2, tB))
    y = Bd.mul(x, rho)
    h12 = Bd.add(h1, Bd.mul(e2, e12))
    h13 = Bd.add(h3, Bd.mul(e2, e13))
    Kf = Bd.add(K, Bd.mul(e2, kap))
    named = dict(xN=x, xD=one, py=y, yD=one, n12=Bd.mul(h12, x), d12=one, n13=Bd.mul(h13, y), d13=one, n23=Bd.mul(Kf, y), d23=one)
    outs = rows + [named[k_] for k_ in B1E.NAMED]
    prog, pos = Bd.emit(outs)
    cs = dict(n=5, sep=0, prog=prog, rows=[pos[rr] for rr in rows], units=[])
    for k_ in B1E.NAMED:
        cs[k_] = pos[named[k_]]
    return (cs, others)

def lift_chk(ly, name, pr, rcexp):
    cs, _ = chart_pair_E0(name, UN.index(pr['g']), pr['c0q'], pr['se'], rcexp, pr['rexp'], ly.ONE)
    LS = EPA.LiftSys2(cs, ly.ONE)
    return (LS, NB.Chk(ly.ONE, LS.n, LS.Fprog, LS.Fo))

def scalar_kill_pair(name, g, se, c0q, rcexp, ONE):
    Bd = Builder(ONE, 5)
    z, _ = pair_z(Bd, g, c0q, se)
    G = ER.BAlg(Bd)
    eps, Ap = (Bd.pv(0), Bd.pv(2))
    pE, uE, h1, h3, r, v2, v3 = [Bd.mul(k2(Bd, rcexp[j]), Bd.pv(3 + j)) for j in range(7)]
    K, rE = L.KrE(G, name, h3, r)
    xi, t, e12, e13, kap = z
    oL, oN = L.kill_forms(G, name, eps, Ap, uE, v2, v3, rE, t, h1, e12, h3, e13, xi)
    prog, pos = Bd.emit([oL, oN])
    return (prog, pos[oL], pos[oN])
PAIR_K = {'C0p': [(-4, 0, 4, 1), (0, 0, 0, 1)], 'C0m': [(4, 0, 4, 1), (0, 0, 0, 1)], 'C1': [(0, -181, 181, 64)], 'C2': [(0, -181, 181, 64)]}

def pair_kill(ly, name, pr, rt, pins, rmods, stored=None, Trange=None):
    ONE = ly.ONE
    cenD = NB.pairs_of(ly, pr['cen'])
    rad = [int(v) for v in pr['rad']]
    okD, hD, rho = PK1.disc_rho(ly, cenD, rad)
    g = UN.index(pr['g'])
    prog, pL, pN = scalar_kill_pair(name, g, pr['se'], pr['c0q'], rt['cexp'], ONE)
    lp, ents = K2.kill_plain_k2r(prog, 5, 0, ONE)
    fins = [R.cm_adde(R.cm_mk(ly, *cenD[j])[0], rad[j]) for j in range(len(cenD))]
    okm = all((R.cm_mk(ly, *cenD[j])[1] for j in range(len(cenD))))
    res, okp = R.eval_prog(ly, lp, fins, pins + rmods, [])
    zero = R.cm_cst(ly, 0, 0)

    def coef(pos):
        e = ents[pos]
        c0 = R.node_at(res, e[0]) if e[0] is not None else zero
        c1 = R.node_at(res, e[1]) if len(e) > 1 and e[1] is not None else zero
        return (c0, c1)
    half = R.cm_cst(ly, ONE // 2, 0)
    r1h, ok1 = R.cm_mul(ly, half, fins[1])
    st = dict(ok=bool(okD and okm and okp and ok1))

    def member(c0, c1):
        p1, ok2 = R.cm_mul(ly, c1, r1h)
        st['ok'] = st['ok'] and ok2
        bar = R.cm_add(c0, p1)
        extra = -(-(KL.hiv(ly, c1) * rho) // ONE) + 1
        return R.cm_adde(bar, extra)
    cL0, cL1 = coef(pL)
    cN0, cN1 = coef(pN)
    Lu, Nu = (member(cL0, cL1), member(cN0, cN1))
    lL = KL.lo_best(ly, Lu)
    sha = hashlib.sha256(json.dumps([list(t_) for t_ in lp]).encode()).hexdigest()[:16]
    out = dict(rho=int(rho), lifted_sha16=sha, scalar_nodes=len(prog), lifted_nodes=len(lp), pos_L0=pL, pos_Nm=pN)

    def t4dq(kr, ki, kN, kD):
        kre, kim = (kr * ONE // kD, ki * ONE // kD)
        okk = kre * kD == kr * ONE and kim * kD == ki * ONE and ((kre * kre + kim * kim) * kD * kD <= kN * kN * ONE * ONE)
        kc = R.cm_cst(ly, kre, kim)
        kL0, okA = R.cm_mul(ly, kc, cL0)
        kL1, okB = R.cm_mul(ly, kc, cL1)
        Du_ = member(R.cm_sub(cN0, kL0), R.cm_sub(cN1, kL1))
        hDv = KL.hiv(ly, Du_)
        ok = bool(st['ok'] and okA and okB and okk and (Du_[2] < ly.HALF) and (lL > 0) and KL.lo_ok(ly, Lu, lL) and (hDv * kD + kN * lL < 9 * kD * lL))
        return (ok, 1 - (hDv / lL + kN / kD) / 9 if lL > 0 else None)
    tries = []
    if stored is not None:
        tries = [stored['test']] if stored.get('test') else []
    else:
        if name in ('C1', 'C2'):
            tries = [[4], [3]]
        tries += [['T4dq', kr, ki, kN, kD] for kr, ki, kN, kD in PAIR_K[name][:1]]
        ka = L.k_adapt(ly, Lu, Nu)
        if ka is not None:
            tries.append(['T4dq', ka[1] * ka[4] // ONE, ka[2] * ka[4] // ONE, ka[3], ka[4]])
        tries += [['T4dq', kr, ki, kN, kD] for kr, ki, kN, kD in PAIR_K[name][1:]]
        if Trange is not None:
            tries.append(['KH', L.KHI.numerator, L.KHI.denominator, str(Trange[0]), str(Trange[1])])
    kill = None
    for tt in tries:
        if tt[0] == 4:
            if st['ok'] and lL > 0 and KC.kill_test_c(ly, 0, zero, zero, Lu, Nu, (0, 0, 0, 0), (4, 0, lL, 0)):
                kill = dict(kill='T4q', test=[4, 0, lL, 0], seed=None)
                break
        elif tt[0] == 3:
            lN = KL.lo_best(ly, Nu)
            sd = stored['seed'] if stored is not None else L.seed_of(ly, Lu)
            if sd is None:
                continue
            sdm, oks = R.cm_mk(ly, *NB.pairs_of(ly, [sd])[0])
            if st['ok'] and oks and KC.kill_test_c(ly, 0, zero, zero, Lu, Nu, sdm, (3, 0, lL, lN)):
                kill = dict(kill='T3cq', test=[3, 0, lL, lN], seed=sd)
                break
        elif tt[0] == 'KH':
            if Trange is None or (Fr(tt[3]), Fr(tt[4])) != (Fr(Trange[0]), Fr(Trange[1])):
                continue
            if st['ok'] and L.kh_test(ly, Lu, Nu, Trange, Fr(int(tt[1]), int(tt[2]))):
                kill = dict(kill='KHq', test=list(tt), seed=None)
                break
        elif tt[0] == 'T4dq':
            ok, mg = t4dq(int(tt[1]), int(tt[2]), int(tt[3]), int(tt[4]))
            if ok:
                kill = dict(kill='T4dq', test=['T4dq', int(tt[1]), int(tt[2]), int(tt[3]), int(tt[4])], seed=None, margin=mg)
                break
    out.update(kill or dict(kill=None, test=None, seed=None))
    out['eval_ok'] = bool(st['ok'])
    c0N = complex(KL.dig0(ly, Nu[0]), KL.dig0(ly, Nu[1]))
    c0L = complex(KL.dig0(ly, Lu[0]), KL.dig0(ly, Lu[1]))
    out['kap_centre'] = [(c0N / c0L).real, (c0N / c0L).imag] if abs(c0L) > 0 else None
    return out

def hull_discs(ly, pr):
    cenD = NB.pairs_of(ly, pr['cen'])
    okD, hD, rho = PK1.disc_rho(ly, cenD, [int(v) for v in pr['rad']])
    rho = Fr(rho, ly.ONE)
    g = UN.index(pr['g'])
    others = [k for k in range(5) if k != g]
    r1 = L.comp_disc(ly, pr['cen'][1], pr['rad'][1], 0)
    hull = [None] * 5
    c0 = (Fr(pr['c0q'][0], 2 ** 20), Fr(pr['c0q'][1], 2 ** 20))
    sg = Fr(2) ** pr['se']
    hull[g] = ((c0[0] + sg * r1[0][0] / 2, c0[1] + sg * r1[0][1] / 2), sg * (r1[1] / 2 + rho))
    T = (abs(r1[0][0]) + abs(r1[0][1])) / 2 + r1[1] / 2 + rho
    for i, k in enumerate(others):
        ad = L.comp_disc(ly, pr['cen'][2 + 2 * i], pr['rad'][2 + 2 * i], 0)
        bd = L.comp_disc(ly, pr['cen'][3 + 2 * i], pr['rad'][3 + 2 * i], 0)
        bc = bd[0]
        t_c = (r1[0][0] / 2, r1[0][1] / 2)
        cen = (ad[0][0] + bc[0] * t_c[0] - bc[1] * t_c[1], ad[0][1] + bc[0] * t_c[1] + bc[1] * t_c[0])
        hull[k] = (cen, ad[1] + bd[1] * T + (abs(bc[0]) + abs(bc[1])) * (r1[1] / 2 + rho))
    return (bool(okD), hull)

def apart(d1, d2):
    (c1, r1), (c2, r2) = (d1, d2)
    dx, dy = (c1[0] - c2[0], c1[1] - c2[1])
    return dx * dx + dy * dy > (r1 + r2) ** 2

def single_discs(ly, cl):
    return [L.comp_disc(ly, cl['cen'][j], cl['rad'][j], cl['cexp'][j]) for j in range(5)]

def disj_leaf(ly, rec):
    name = rec['cluster']
    pr = rec['pair']
    singles = rec['singles']
    det = dict(in_cluster={}, pair_vs_singles=[], cross=None)
    unres = 0
    for n in L.CLUSTERS:
        grp = [s for s in singles if s['cluster'] == n]
        if len(grp) >= 2:
            dj = NB.disj_record('E0_fold_' + n, '2', grp)
            det['in_cluster'][n] = dict(n_classes=len(dj['classes']), unresolved=dj['unresolved'], kmax=dj['kmax'])
            unres += len(dj['unresolved'])
    okD, hull = hull_discs(ly, pr)
    if not okD:
        unres += 1
    for s in singles:
        if s['cluster'] != name:
            continue
        sd = single_discs(ly, s)
        ok = any((apart(hull[j], sd[j]) for j in range(5)))
        det['pair_vs_singles'].append(dict(c=s['c'], ok=bool(ok)))
        unres += 0 if ok else 1
    tmax = dict(((n, max([L.class_hi(ly, s, 1) for s in singles if s['cluster'] == n] or [Fr(0)])) for n in L.CLUSTERS))
    kmax = dict(((n, max([L.class_hi(ly, s, 4) for s in singles if s['cluster'] == n] or [Fr(0)])) for n in L.CLUSTERS))
    tmax[name] = max(tmax[name], L.hi_abs_disc(hull[1]))
    kmax[name] = max(kmax[name], L.hi_abs_disc(hull[4]))
    cross = L.cross_clusters(ly, rec['root_tube'], Fr(rec['box']['eps'][1]), tmax, kmax)
    det['cross'] = cross
    det['hull_radii'] = dict(((UN[j], float(hull[j][1])) for j in range(5)))
    unres += sum((0 if c['ok'] else 1 for c in cross))
    return (unres, det)

def run(a):
    t0 = time.time()
    WT = ER.w_terms()
    ly = NB.Systems(a.d).ly
    pt = int(a.pt)
    name = a.cluster
    e0, e1 = (Fr(v) for v in a.eps.split(','))
    Dcr, Dci = (Fr(v) for v in a.Dc.split(','))
    Dr, Ac, rA = (Fr(a.Dr), Fr(a.Ac), Fr(a.rA))
    assert rA >= L.rA_need(pt, e1, Dcr, Dci, Dr, Ac), 'rA too small'
    box = EPI.EBox((e0 + e1) / 2, (e1 - e0) / 2, Dcr, Dci, Dr, Ac, rA)
    pins = box.pins(ly)
    N, d = (a.N, ly.d)
    Dl = complex(float(Dcr), float(Dci))
    P, rseed, cseeds_c = L.seeds(pt, Dl)
    dirv = Dl / start_values.size(Dl) if abs(Dl) > 0 else 1.0
    off = a.off * float(Dr) * dirv
    _, _, cseeds_o = L.seeds(pt, Dl + off)
    ec = float((e0 + e1) / 2)
    pv0 = [np.array([complex(ec)]), np.array([Dl]), np.array([complex(float(Ac))])]
    fr = LB.fit_root(ly, WT, box, pv0, rseed, pins, N, d, 2)
    okr, why, rt, rmods, blk = LB.root_block(ly, fr, pins)
    out = dict(kind='n3_E0_fold_pair', version=0, point=pt, cluster=name, box=dict(eps=[str(e0), str(e1)], Dc=[str(Dcr), str(Dci)], Dr=str(Dr), Ac=str(Ac), rA=str(rA)), rows='s0_erows_v1 class rows with cluster (K, rE); root rows E1, E3, E4, E6_0, Rr, RQ_B, RA_B', layout=dict(n=3, d=d, N=N, SC=ly.SC, s=ly.s), root_tube=rt, E0_block=blk, code=L.code_pins())
    print('pt %d %s Dc %s Dr %s eps %s: root ok %s (%s) (%.1f s)' % (pt, name, (str(Dcr), str(Dci)), Dr, (str(e0), str(e1)), okr, why, time.time() - t0), flush=True)
    if not okr:
        out.update(pair=dict(ok=False, err='root: ' + why), singles=[], summary=dict(pair_ok=False, singles_ok=0, disj_unresolved=1, root_ok=False, cpu_s=time.time() - t0))
        return out
    rsys = fr['rsys']
    zsc = fr['zsc']
    rcexp = rt['cexp']
    pvc = pv0 + [np.array([zsc[j]]) for j in range(7)]
    pv_o = [np.array([complex(ec)]), np.array([Dl + off]), np.array([complex(float(Ac))])]
    zr_o, _ = newton(rsys, [np.array([v]) for v in zsc], pv_o, iters=8)
    pvo = pv_o + [np.array([complex(v[0])]) for v in zr_o]
    Zo = []
    for cs_ in cseeds_o[name]:
        wc, _, _, _ = EPI.scales(ly, L.class_fn(name, rcexp, [0] * 5, [0] * 5), 5, cs_, pvo)
        Zo.append(np.array(wc))
    Zo = np.array(Zo)
    sc_ = np.maximum(np.abs(Zo), 1.0)
    best = (9000000000.0, -1, -1)
    for i in range(5):
        for j in range(i):
            dd = float(np.max(np.abs(Zo[i] - Zo[j]) / sc_[i]))
            if dd < best[0]:
                best = (dd, i, j)
    _, i1, i2 = best
    g = 0
    _, rexp_c, _, _ = EPI.scales(ly, L.class_fn(name, rcexp, [0] * 5, [0] * 5), 5, list(Zo[i1]), pvo)
    gv = np.array([Zo[i1][g], Zo[i2][g]])
    cm = gv.mean()
    c0q = (int(round(cm.real * 2 ** 20)), int(round(cm.imag * 2 ** 20)))
    c0 = complex(*c0q) / 2 ** 20
    pv_step, rpath = (fr['pv_step'], fr['rpath'])

    def lifted(se_):
        cs_, others_ = chart_pair_E0(name, g, c0q, se_, rcexp, rexp_c, ly.ONE)
        LS_ = EPA.LiftSys2(cs_, ly.ONE)
        tv = (gv - c0) / 2.0 ** se_
        w0 = [complex(-tv[0] * tv[1]), complex(tv[0] + tv[1])]
        for k in others_:
            bk = (Zo[i1][k] - Zo[i2][k]) / (tv[0] - tv[1])
            w0 += [complex(Zo[i1][k] - bk * tv[0]), complex(bk)]
        wz_, ew_ = newton(LS_, [np.array([v]) for v in w0], pvo, iters=8)
        for frac in (0.75, 0.5, 0.25, 0.0):
            pvf = [pvc[i] + frac * (pvo[i] - pvc[i]) for i in range(len(pvc))]
            wz_, ew_ = newton(LS_, wz_, pvf, iters=8)
        return (cs_, others_, LS_, [complex(v[0]) for v in wz_], ew_)
    t1 = time.time()
    try:
        cs, others, LS, wc, ew = lifted(0)
        zt0, _, _ = PZ.track(LS, wc, lambda si, sv: pv_step(sv) + rpath[si], n_iter=4)
        half = float(np.max(np.abs(np.sqrt(zt0[1] * zt0[1] + 4 * zt0[0])))) / 2
        se = int(min(4, max(-8, round(np.log2(max(half, 1e-06))))))
        if se != 0:
            cs, others, LS, wc, ew = lifted(se)
        zt, tbad, _ = PZ.track(LS, wc, lambda si, sv: pv_step(sv) + rpath[si], n_iter=4)
        fres = B1E.fit_and_check2(ly, LS, zt, LS.n, pv_step(1.0) + rpath[-1], pins + rmods, N, d, d)
        lchk = NB.Chk(ly.ONE, LS.n, LS.Fprog, LS.Fo)
        lok, lrad, _, lBm, lits = NB.krawczyk_lean(ly, lchk, fres['cenD'], fres['YD'], pins + rmods, fres['rad'] if fres['ok'] else [1 << ly.SC - 40] * LS.n)
        sepv = np.abs(np.sqrt(zt[1] * zt[1] + 4 * zt[0])) * 2.0 ** se
        pair = dict(ok=bool(lok), members_offset=[int(i1), int(i2)], g=UN[g], se=se, c0q=list(c0q), its=lits, tail=max(fres['tails']), cond=fres['cond'], maxBrow=max((sum(r_) for r_ in lBm)) / ly.ONE, rad=[int(v) for v in lrad], member_sep=[float(np.min(sepv)), float(np.max(sepv))], newton0=float(ew), track_bad=int(tbad), rexp=rexp_c, prog_sha16=lchk.sha16, b1_ok=bool(fres['ok']), cen=NB.dig(ly, fres['cenD']) if lok else None, Y=[NB.dig(ly, r_) for r_ in fres['YD']] if lok else None, sec=time.time() - t1)
    except (np.linalg.LinAlgError, AssertionError, ValueError, FloatingPointError, OverflowError, KeyError) as ex:
        pair = dict(ok=False, err='%s: %s' % (type(ex).__name__, ex), members_offset=[int(i1), int(i2)], g=UN[g])
    out['pair'] = pair
    print('PAIR %s ok %s se %s maxBrow %.3g member sep %s (%.1f s) %s' % (name, pair['ok'], pair.get('se'), pair.get('maxBrow', float('nan')), ['%.2e' % v for v in pair.get('member_sep', [])], time.time() - t1, pair.get('err', '')), flush=True)
    Zc = {}
    failed_c = []
    singles = []
    for nm in L.CLUSTERS:
        for ci, cs_ in enumerate(cseeds_c[nm]):
            if nm != name:
                continue
            try:
                wc1, _, _, _ = EPI.scales(ly, L.class_fn(nm, rcexp, [0] * 5, [0] * 5), 5, cs_, pvc)
                if not np.all(np.isfinite(np.array(wc1))):
                    raise ValueError('non-finite Newton')
                Zc[ci] = np.array(wc1)
            except (np.linalg.LinAlgError, AssertionError, ValueError, FloatingPointError) as ex:
                failed_c.append(ci)
    have = sorted(Zc)
    drop = sorted([(float(abs(Zc[ci][0] - c0)), ci) for ci in have])[:max(len(have) - 3, 0)]
    dropped = [ci for _, ci in drop] + failed_c
    out['dropped_as_pair'] = dropped
    for nm in L.CLUSTERS:
        for ci, cs_ in enumerate(cseeds_c[nm]):
            if nm == name and ci in dropped:
                continue
            tc = time.time()
            rec = LB.fit_class(ly, nm, cs_, rcexp, pvc, pv_step, rpath, pins, rmods, N, d, 2, 6)
            rec['c'] = ci
            rec['sec'] = time.time() - tc
            singles.append(rec)
    out['singles'] = [s for s in singles if s.get('ok')]
    out['open'] = [s for s in singles if not s.get('ok')]
    nsok = len(out['singles'])
    unres, det = (99, None)
    if pair['ok']:
        unres, det = disj_leaf(ly, out)
    out['disj'] = det
    out['summary'] = dict(pair_ok=bool(pair['ok']), singles_ok=nsok, singles_n=18, root_ok=True, disj_unresolved=unres + (18 - nsok), cpu_s=time.time() - t0)
    return out

def kill(rec, stored=None):
    t0 = time.time()
    ly = NB.Systems(rec['layout']['d']).ly
    pins = L.box_pins_B(ly, rec['box'])
    rt = rec['root_tube']
    rmods = L.root_models(ly, rt)
    pk = pair_kill(ly, rec['cluster'], rec['pair'], rt, pins, rmods, (stored or {}).get('pair'), L.t_range_B(int(rec['point']), rec['box']))
    lst = [(s['cluster'], s['c'], s) for s in rec['singles']]
    Tr = L.t_range_B(int(rec['point']), rec['box'])
    sk = L.kill_classes(ly, lst, rt, pins, rmods, dict(((c['key'], c) for c in (stored or {}).get('singles', []))) if stored else None, Tr)
    return dict(kind='e0_kill_pairleaf', version=1, chart='B', pair=pk, singles=sk, summary=dict(pair_kill=pk['kill'], singles_n=len(sk), singles_killed=sum((1 for c in sk if c['kill'])), cpu_s=time.time() - t0))
