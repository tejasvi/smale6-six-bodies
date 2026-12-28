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
import s0_erows_v1 as ER1
import s0_epilotA_v1 as A1
sys.set_int_max_str_digits(0)

def disc0(ly, cen_dig, rad):
    pr = NB.pairs_of(ly, cen_dig[:1])[0]
    m, ok = R.cm_mk(ly, *pr)
    r0, i0 = (KL.dig0(ly, m[0]), KL.dig0(ly, m[1]))
    return (ok, r0, i0, max(KL.l1n(ly, m[0]) + KL.l1n(ly, m[1]) - (abs(r0) + abs(i0)), 0) + int(rad))

def cross_sep(ly, creg, clight, mbound):
    okr, rr, ri, Rr = disc0(ly, creg['cen'], creg['rad'][0])
    okl, lr, li, Rl = disc0(ly, clight['cen'], clight['rad'][0])
    er, el = (Fr(2) ** creg['cexp'][0], Fr(2) ** clight['cexp'][0])
    hi_l = el * (abs(lr) + abs(li) + Rl)
    T = mbound * hi_l / er + Rr
    ok = bool(okr and okl and (T < 0 or Fr(rr) ** 2 + Fr(ri) ** 2 > T * T))
    SC = Fr(2) ** ly.SC
    lo_r = float(er * (Fr(max(abs(rr), abs(ri))) - Rr) / SC)
    return dict(ok=ok, lo_reg=lo_r, hi_light_times_m=float(mbound * hi_l / SC))

def _fin(z):
    return all((np.isfinite(complex(t).real) and np.isfinite(complex(t).imag) for t in z))

def cont_seeds_A(ly, WT, rseed, cseeds, ec, mc, Ac, K):
    rsys = System(ly.ONE, 8, A1.root_fn(WT, [0] * 8, [0] * 8))
    w, ws = ([complex(t) for t in rseed], [])
    for k in range(1, K + 1):
        pv = [np.array([ec * k / K]), np.array([mc]), np.array([Ac])]
        zz, _ = NB.V3.newton(rsys, [np.array([t]) for t in w], pv, iters=8)
        wn = [complex(t[0]) for t in zz]
        if _fin(wn):
            w = wn
        ws.append((pv, list(w)))
    _, _, cexp, _ = A1.scales(ly, A1.root_fn(WT, [0] * 8, [0] * 8), 8, w, ws[-1][0])
    out = {}
    for chart in cseeds:
        csys = System(ly.ONE, 5, A1.class_fn(chart, cexp, [0] * 5, [0] * 5))
        out[chart] = []
        for cs in cseeds[chart]:
            z = [complex(t) for t in cs]
            for pv, wk in ws:
                pvk = pv + [np.array([wk[j] / 2.0 ** cexp[j]]) for j in range(8)]
                zz, _ = NB.V3.newton(csys, [np.array([t]) for t in z], pvk, iters=8)
                zn = [complex(t[0]) for t in zz]
                if _fin(zn):
                    z = zn
            out[chart].append(z)
    return (w, out)

def run(a):
    t0 = time.time()
    ep = json.load(open(a.epoint))
    WT = ER1.w_terms()
    SY = NB.Systems(a.d)
    ly = SY.ly
    ecr, eci = (Fr(v) for v in a.ec.split(','))
    mcr, mci = (Fr(v) for v in a.mc.split(','))
    box = A1.EBoxA(ecr, eci, Fr(a.er), mcr, mci, Fr(a.mr), Fr(a.Ac), Fr(a.rA))
    pins = box.pins(ly)
    N, d = (a.N, ly.d)
    T3 = PZ.torus3(N)

    def pv_step(sv):
        return box.fpins(sv * T3[0], sv * T3[1], sv * T3[2])
    ec = complex(float(ecr), float(eci))
    mc = complex(float(mcr), float(mci))
    pv0 = [np.array([ec]), np.array([mc]), np.array([complex(float(Fr(a.Ac)))])]
    rseed, cseeds = A1.limit_seed_A(ep, mc)
    if int(getattr(a, 'cont', 0) or 0) > 0:
        rseed, cseeds = cont_seeds_A(ly, WT, rseed, cseeds, ec, mc, complex(float(Fr(a.Ac))), int(a.cont))
    w, rexp, cexp, err0 = A1.scales(ly, A1.root_fn(WT, [0] * 8, [0] * 8), 8, rseed, pv0)
    rsys = System(ly.ONE, 8, A1.root_fn(WT, rexp, cexp))
    rchk = NB.Chk(ly.ONE, 8, rsys.Fprog, rsys.Fo)
    zsc = [w[j] / 2.0 ** cexp[j] for j in range(8)]
    zr_t, rbad, rpath = PZ.track(rsys, zsc, lambda si, sv: pv_step(sv), n_iter=4)
    rres = NB.fit_and_check(ly, rsys, rchk, zr_t, 8, pv_step(1.0), pins, N, d, 2)
    rok = bool(rres['ok'])
    out = dict(kind='n3_E_chartA_tube', version=1, epoint=os.path.basename(a.epoint), k=ep['k'], box=dict(ec=[str(ecr), str(eci)], er=a.er, mc=[str(mcr), str(mci)], mr=a.mr, Ac=a.Ac, rA=a.rA), pins_meaning=['eps = ec + er z0 (p = pE + eps^2)', 'm = mc + mr z1 (m1 = eps^5 m^3)', 'A = Ac + rA z2 (Tau = -i (p - 3 A))'], rows='s0_erows_v2', layout=dict(n=3, d=d, N=N, SC=ly.SC, s=ly.s), root_tube=dict(ok=rok, rad=rres['rad'], maxBrow=rres['maxBrow'], cond=rres['cond'], rexp=rexp, cexp=cexp, prog_sha16=rchk.sha16, newton0=err0, track_bad=int(rbad), cen=NB.dig(ly, rres['cenD']) if rok else None, Y=[NB.dig(ly, r) for r in rres['YD']] if rok else None), classes=[], open=[])
    print('root tube ok %s maxBrow %.3g cond %.2e rexp %s cexp %s (%.1f s)' % (rok, rres['maxBrow'], rres['cond'], rexp, cexp, time.time() - t0), flush=True)
    if not rok:
        out['summary'] = dict(npass=0, n=5, fails=['root'], disj_unresolved=1, cpu_s=time.time() - t0)
        return out
    rmods = PZ.tube_models(ly, rres)
    pvc = pv0 + [np.array([zsc[j]]) for j in range(8)]
    for chart in ('A_reg', 'A_light'):
        for ci, cs in enumerate(cseeds[chart]):
            tc = time.time()
            rec = dict(chart=chart, c=ci, w_seed=[complex(cs[0]).real, complex(cs[0]).imag])
            try:
                wc, rx, cx, e0c = A1.scales(ly, A1.class_fn(chart, cexp, [0] * 5, [0] * 5), 5, cs, pvc)
                ssys = System(ly.ONE, 5, A1.class_fn(chart, cexp, rx, cx))
                chk = NB.Chk(ly.ONE, 5, ssys.Fprog, ssys.Fo)
                zc = [wc[j] / 2.0 ** cx[j] for j in range(5)]
                zt, sbad, _ = PZ.track(ssys, zc, lambda si, sv: pv_step(sv) + rpath[si], n_iter=4)
                sres = NB.fit_and_check(ly, ssys, chk, zt, 5, pv_step(1.0) + rpath[-1], pins + rmods, N, d, 2)
                if not sres['ok']:
                    s2 = NB.fit_and_check(ly, ssys, chk, zt, 5, pv_step(1.0) + rpath[-1], pins + rmods, N, d, 6)
                    if s2['ok']:
                        sres = s2
                        rec['dY'] = 6
                nz = sres['ok'] and NB.nz_ok(ly, sres['cenD'][0], sres['rad'][0])
                rec.update(ok=bool(nz), maxBrow=float(sres['maxBrow']), cond=float(sres['cond']), tail=float(max(sres['tails'])), track_bad=int(sbad), rexp=rx, cexp=cx, prog_sha16=chk.sha16, rad=sres['rad'], newton0=e0c, w_cen=[wc[0].real, wc[0].imag])
                if sres['ok'] and (not nz):
                    rec['err'] = 'w guard0'
                if nz:
                    rec['cen'] = NB.dig(ly, sres['cenD'])
                    rec['Y'] = [NB.dig(ly, r) for r in sres['YD']]
            except (np.linalg.LinAlgError, AssertionError, ValueError, FloatingPointError, OverflowError, KeyError) as ex:
                rec.update(ok=False, err='%s: %s' % (type(ex).__name__, ex))
            rec['sec'] = time.time() - tc
            (out['classes'] if rec.get('ok') else out['open']).append(rec)
            print('  %s c%d ok %-5s cond %.2e maxBrow %.3g %.1f s %s' % (chart, ci, rec.get('ok'), rec.get('cond', float('nan')), rec.get('maxBrow', float('nan')), rec['sec'], rec.get('err', '')), flush=True)
    reg = [c for c in out['classes'] if c['chart'] == 'A_reg']
    lig = [c for c in out['classes'] if c['chart'] == 'A_light']
    unres = 0
    dj = {}
    for nm, grp in (('reg', reg), ('light', lig)):
        if len(grp) >= 2:
            r_ = NB.disj_record('E_chartA_' + nm, '1', grp)
            dj[nm] = dict(classes=r_['classes'], kmax=r_['kmax'], witness=r_['witness'], unresolved=r_['unresolved'], n_disc=r_['n_disc'])
            unres += len(r_['unresolved'])
    mb = abs(mcr) + abs(mci) + Fr(a.mr)
    dj['cross_rule'] = 'lo|w_reg| > (|mc_re| + |mc_im| + mr) hi|w_light|, w = 2^cexp0 fv0, coordinate-0 discs (re0, im0, R)'
    dj['cross'] = []
    for cr in reg:
        for cl in lig:
            o = cross_sep(ly, cr, cl, mb)
            o.update(reg=cr['c'], light=cl['c'])
            dj['cross'].append(o)
            unres += 0 if o['ok'] else 1
    out['disj'] = dj
    out['summary'] = dict(npass=len(out['classes']), n=5, fails=[(r['chart'], r['c']) for r in out['open']], disj_unresolved=unres, cpu_s=time.time() - t0)
    return out
