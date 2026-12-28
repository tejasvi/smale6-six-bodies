import os
import sys
import json
import gzip
import time
import argparse
from fractions import Fraction as Fr
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
S = os.path.dirname(os.path.dirname(HERE))
for p in (os.path.join(S, 'd3mult', 'esc'), os.path.join(S, 'd3lean', 'd3bulk', 'kq'), os.path.join(S, 'd3mult', 'n3k'), os.path.join(S, 'd3lean', 'ptm'), os.path.join(S, 'b1b2', 'pin'), os.path.join(S, 'b1b2'), HERE):
    if p not in sys.path:
        sys.path.insert(0, p)
import n3bulk_v5 as NB
from n3bulk_v3 import PZ
from ptm_pp_gen_v1 import System
import ptm_ref_v1 as R
import ptm_kill_v1 as KL
import b1rec_v2 as B1E
import s0_erows_v1 as ER
import s0_epilot_v1 as EPI
import s0_epair_v1 as P1
import s0_epairkill_v1 as PK1
import s0_epilot_v3 as B3
sys.set_int_max_str_digits(0)
UN = P1.UN

def cdisc(ly, pair, rad):
    m, ok = R.cm_mk(ly, *pair)
    r0, i0 = (KL.dig0(ly, m[0]), KL.dig0(ly, m[1]))
    return (ok, Fr(r0), Fr(i0), Fr(max(KL.l1n(ly, m[0]) + KL.l1n(ly, m[1]) - (abs(r0) + abs(i0)), 0) + int(rad)))

def member_disc(ly, pr):
    cenD = NB.pairs_of(ly, pr['cen'])
    rad = [int(r) for r in pr['rad']]
    okD, hD, rho = PK1.disc_rho(ly, cenD, rad)
    ok1, c1r, c1i, R1 = cdisc(ly, cenD[1], rad[1])
    sc = Fr(2) ** pr['se']
    c0 = (Fr(pr['c0q'][0]) * 2 ** (ly.SC - 20), Fr(pr['c0q'][1]) * 2 ** (ly.SC - 20))
    return (bool(okD and ok1), c0[0] + sc * c1r / 2, c0[1] + sc * c1i / 2, sc * (R1 / 2 + Fr(rho)))

def single_disc(ly, cl, g):
    ok, cr, ci, Rr = cdisc(ly, NB.pairs_of(ly, cl['cen'][g:g + 1])[0], cl['rad'][g])
    sc = Fr(2) ** cl['cexp'][g]
    return (ok, sc * cr, sc * ci, sc * Rr)

def sep(d1, d2):
    ok = d1[0] and d2[0]
    T = d1[3] + d2[3]
    return bool(ok and (d1[1] - d2[1]) ** 2 + (d1[2] - d2[2]) ** 2 > T * T)

def member_disc_j(ly, pr, m):
    cenD = NB.pairs_of(ly, pr['cen'])
    rad = [int(r) for r in pr['rad']]
    okD, hD, rho = PK1.disc_rho(ly, cenD, rad)
    ok1, c1r, c1i, R1 = cdisc(ly, cenD[1], rad[1])
    oka, ar, ai, Ra = cdisc(ly, cenD[2 + 2 * m], rad[2 + 2 * m])
    okb, br, bi, Rb = cdisc(ly, cenD[3 + 2 * m], rad[3 + 2 * m])
    ONE = Fr(ly.ONE)
    ctr, cti, Rt = (c1r / 2, c1i / 2, R1 / 2 + Fr(rho))
    cre = ar + (br * ctr - bi * cti) / ONE
    cim = ai + (br * cti + bi * ctr) / ONE
    Rz = Ra + (abs(br) + abs(bi)) * Rt / ONE + Rb * (abs(ctr) + abs(cti) + Rt) / ONE
    return (bool(okD and ok1 and oka and okb), cre, cim, Rz)

def pair_single_sep(ly, pr, cl):
    g = UN.index(pr['g'])
    if sep(single_disc(ly, cl, g), member_disc(ly, pr)):
        return (True, UN[g])
    others = [k for k in range(5) if k != g]
    for m, k in enumerate(others):
        if sep(single_disc(ly, cl, k), member_disc_j(ly, pr, m)):
            return (True, UN[k])
    return (False, None)

def run(a):
    t0 = time.time()
    ep = json.load(open(a.epoint))
    WT = ER.w_terms()
    SY = NB.Systems(a.d)
    ly = SY.ly
    e0, e1 = (Fr(v) for v in a.eps.split(','))
    Dcr, Dci = (Fr(v) for v in a.Dc.split(','))
    box = EPI.EBox((e0 + e1) / 2, (e1 - e0) / 2, Dcr, Dci, Fr(a.Dr), Fr(a.Ac), Fr(a.rA))
    pins = box.pins(ly)
    N, d = (a.N, ly.d)
    T3 = PZ.torus3(N)

    def pv_step(sv):
        return box.fpins(sv * T3[0], sv * T3[1], sv * T3[2])
    ec = float((e0 + e1) / 2)
    Dl = complex(float(Dcr), float(Dci))
    pv0 = [np.array([complex(ec)]), np.array([Dl]), np.array([complex(float(Fr(a.Ac)))])]
    rseed, cseeds = EPI.limit_seed(ep, Dl)
    K = int(getattr(a, 'cont', 0) or 0)
    if K > 0:
        rseed, cseeds = B3.cont_seeds(ly, EPI, WT, rseed, cseeds, ec, Dl, float(Fr(a.Ac)), K)
    w, rexp_r, cexp_r, err0 = EPI.scales(ly, EPI.root_fn(WT, [0] * 8, [0] * 8), 8, rseed, pv0)
    rsys = System(ly.ONE, 8, EPI.root_fn(WT, rexp_r, cexp_r))
    rchk = NB.Chk(ly.ONE, 8, rsys.Fprog, rsys.Fo)
    zsc = [w[j] / 2.0 ** cexp_r[j] for j in range(8)]
    zr_t, rbad, rpath = PZ.track(rsys, zsc, lambda si, sv: pv_step(sv), n_iter=4)
    rres = NB.fit_and_check(ly, rsys, rchk, zr_t, 8, pv_step(1.0), pins, N, d, 2)
    rok = bool(rres['ok'])
    out = dict(kind='n3_E_chartB_pair', version=1, epoint=os.path.basename(a.epoint), box=dict(eps=[str(e0), str(e1)], Dc=[str(Dcr), str(Dci)], Dr=a.Dr, Ac=a.Ac, rA=a.rA), rows='s0_erows_v1', layout=dict(n=3, d=d, N=N, SC=ly.SC, s=ly.s), root_tube=dict(ok=rok, rad=rres['rad'], maxBrow=rres['maxBrow'], rexp=rexp_r, cexp=cexp_r, prog_sha16=rchk.sha16, newton0=err0, track_bad=int(rbad), cen=NB.dig(ly, rres['cenD']) if rok else None, Y=[NB.dig(ly, r) for r in rres['YD']] if rok else None))
    print('root tube ok %s maxBrow %.3g (%.1f s)' % (rok, rres['maxBrow'], time.time() - t0), flush=True)
    if not rok:
        out['pair'] = dict(ok=False, err='root tube')
        out['singles'] = []
        out['summary'] = dict(pair_ok=False, singles_ok=0, disj_unresolved=1, cpu_s=time.time() - t0)
        return out
    rmods = PZ.tube_models(ly, rres)
    pvc = pv0 + [np.array([zsc[j]]) for j in range(8)]
    Z = []
    for cs_ in cseeds:
        wc, _, _, _ = EPI.scales(ly, EPI.class_fn(cexp_r, [0] * 5, [0] * 5), 5, cs_, pvc)
        Z.append(np.array(wc))
    Z = np.array(Z)
    sc_ = np.maximum(np.abs(Z), 1.0)
    best = (9000000000.0, -1, -1)
    for i in range(5):
        for j in range(i):
            dd = float(np.max(np.abs(Z[i] - Z[j]) / sc_[i]))
            if dd < best[0]:
                best = (dd, i, j)
    _, i1, i2 = best
    g = int(np.argmax(np.abs(Z[i1] - Z[i2]) / sc_[i1]))
    singles = [i for i in range(5) if i not in (i1, i2)]
    _, rexp_c, _, _ = EPI.scales(ly, EPI.class_fn(cexp_r, [0] * 5, [0] * 5), 5, list(Z[i1]), pvc)
    gv = np.array([Z[i1][g], Z[i2][g]])
    cm = gv.mean()
    c0q = (int(round(cm.real * 2 ** 20)), int(round(cm.imag * 2 ** 20)))
    c0 = complex(*c0q) / 2 ** 20

    def lifted(se_):
        cs_, others_ = P1.chart_pair_B(g, c0q, se_, cexp_r, rexp_c, ly.ONE)
        LS_ = P1.LiftSys2(cs_, ly.ONE)
        tv = (gv - c0) / 2.0 ** se_
        w0 = [complex(-tv[0] * tv[1]), complex(tv[0] + tv[1])]
        for k in others_:
            bk = (Z[i1][k] - Z[i2][k]) / (tv[0] - tv[1])
            w0 += [complex(Z[i1][k] - bk * tv[0]), complex(bk)]
        wz_, ew_ = P1.newton(LS_, [np.array([v]) for v in w0], pvc, iters=8)
        return (cs_, others_, LS_, [complex(v[0]) for v in wz_], ew_)
    cs, others, LS, wc, ew = lifted(0)
    zt0, _, _ = PZ.track(LS, wc, lambda si, sv: pv_step(sv) + rpath[si], n_iter=4)
    half = float(np.max(np.abs(np.sqrt(zt0[1] * zt0[1] + 4 * zt0[0])))) / 2
    se = int(min(4, max(-8, round(np.log2(max(half, 1e-06))))))
    if se != 0:
        cs, others, LS, wc, ew = lifted(se)
    t1 = time.time()
    try:
        zt, tbad, _ = PZ.track(LS, wc, lambda si, sv: pv_step(sv) + rpath[si], n_iter=4)
        fres = B1E.fit_and_check2(ly, LS, zt, LS.n, pv_step(1.0) + rpath[-1], pins + rmods, N, d, d)
        lchk = NB.Chk(ly.ONE, LS.n, LS.Fprog, LS.Fo)
        lok, lrad, _, lBm, lits = NB.krawczyk_lean(ly, lchk, fres['cenD'], fres['YD'], pins + rmods, fres['rad'] if fres['ok'] else [1 << ly.SC - 40] * LS.n)
        sepv = np.abs(np.sqrt(zt[1] * zt[1] + 4 * zt[0])) * 2.0 ** se
        pair = dict(ok=bool(lok), members=[int(i1), int(i2)], g=UN[g], se=se, c0q=list(c0q), its=lits, tail=max(fres['tails']), cond=fres['cond'], maxBrow=max((sum(r) for r in lBm)) / ly.ONE, rad=[int(v) for v in lrad], member_sep=[float(np.min(sepv)), float(np.max(sepv))], newton0=float(ew), track_bad=int(tbad), rexp=rexp_c, prog_sha16=lchk.sha16, b1_ok=bool(fres['ok']), cen=NB.dig(ly, fres['cenD']) if lok else None, Y=[NB.dig(ly, r) for r in fres['YD']] if lok else None, sec=time.time() - t1)
    except (np.linalg.LinAlgError, AssertionError, ValueError, FloatingPointError, OverflowError, KeyError) as ex:
        pair = dict(ok=False, err='%s: %s' % (type(ex).__name__, ex), members=[int(i1), int(i2)], g=UN[g], se=se)
    out['pair'] = pair
    print('PAIR ok %s members %s g %s se %d (%.1f s)' % (pair['ok'], pair['members'], pair['g'], se, time.time() - t1), flush=True)
    out['singles'] = []
    for ci in singles:
        tc = time.time()
        rec = dict(c=int(ci))
        try:
            wc1, rx, cx, e0c = EPI.scales(ly, EPI.class_fn(cexp_r, [0] * 5, [0] * 5), 5, list(Z[ci]), pvc)
            ssys = System(ly.ONE, 5, EPI.class_fn(cexp_r, rx, cx))
            chk = NB.Chk(ly.ONE, 5, ssys.Fprog, ssys.Fo)
            zc = [wc1[j] / 2.0 ** cx[j] for j in range(5)]
            zt1, sbad, _ = PZ.track(ssys, zc, lambda si, sv: pv_step(sv) + rpath[si], n_iter=4)
            sres = NB.fit_and_check(ly, ssys, chk, zt1, 5, pv_step(1.0) + rpath[-1], pins + rmods, N, d, 2)
            if not sres['ok']:
                s2 = NB.fit_and_check(ly, ssys, chk, zt1, 5, pv_step(1.0) + rpath[-1], pins + rmods, N, d, 6)
                if s2['ok']:
                    sres = s2
                    rec['dY'] = 6
            nz = sres['ok'] and NB.nz_ok(ly, sres['cenD'][0], sres['rad'][0])
            rec.update(ok=bool(nz), maxBrow=float(sres['maxBrow']), cond=float(sres['cond']), rexp=rx, cexp=cx, rad=sres['rad'], prog_sha16=chk.sha16, newton0=e0c, track_bad=int(sbad), cen=NB.dig(ly, sres['cenD']) if nz else None, Y=[NB.dig(ly, r) for r in sres['YD']] if nz else None)
        except (np.linalg.LinAlgError, AssertionError, ValueError, FloatingPointError, OverflowError, KeyError) as ex:
            rec.update(ok=False, err='%s: %s' % (type(ex).__name__, ex))
        rec['sec'] = time.time() - tc
        out['singles'].append(rec)
        print('  single c%d ok %s (%.1f s)' % (ci, rec.get('ok'), rec['sec']), flush=True)
    good = [r for r in out['singles'] if r.get('ok')]
    unres = 3 - len(good)
    dj = dict(rule_member='single coordinate-j disc (2^cexp_j (re0, im0, R)) against the member disc of the pair in coordinate j: j = g (c0 + 2^se tg) or j in others (a_j + b_j tg); apart in one j')
    if len(good) >= 2:
        r_ = NB.disj_record('E_chartB_pair_singles', '1', good)
        dj.update(singles=dict(classes=r_['classes'], kmax=r_['kmax'], witness=r_['witness'], unresolved=r_['unresolved'], n_disc=r_['n_disc']))
        unres += len(r_['unresolved'])
    dj['member'] = []
    if pair.get('ok'):
        for r in good:
            o, coord = pair_single_sep(ly, pair, r)
            dj['member'].append(dict(c=r['c'], ok=o, coord=coord))
            unres += 0 if o else 1
    else:
        unres += 1
    out['disj'] = dj
    out['summary'] = dict(pair_ok=bool(pair.get('ok')), singles_ok=len(good), disj_unresolved=unres, cpu_s=time.time() - t0)
    return out
