import os
import sys
import json
import gzip
import time
import argparse
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)
import e0_lib_v1 as L
np, NB, PZ, EPI, ER = (L.np, L.NB, L.PZ, L.EPI, L.ER)

def fit_root(ly, WT, box, pv0, rseed, pins, N, d, dYr):
    T3 = PZ.torus3(N)

    def pv_step(sv):
        return box.fpins(sv * T3[0], sv * T3[1], sv * T3[2])
    w, rexp, cexp, err0 = EPI.scales(ly, L.root_fn(WT, [0] * 7, [0] * 7), 7, rseed, pv0)
    rsys, rchk = L.root_chk(ly, WT, rexp, cexp)
    zsc = [w[j] / 2.0 ** cexp[j] for j in range(7)]
    zr_t, rbad, rpath = PZ.track(rsys, zsc, lambda si, sv: pv_step(sv), n_iter=4)
    rres = NB.fit_and_check(ly, rsys, rchk, zr_t, 7, pv_step(1.0), pins, N, d, dYr)
    return dict(rres=rres, rexp=rexp, cexp=cexp, err0=err0, rbad=rbad, rpath=rpath, rchk=rchk, rsys=rsys, zsc=zsc, pv_step=pv_step)

def root_block(ly, fr, pins):
    rres, rchk = (fr['rres'], fr['rchk'])
    rt = dict(ok=False, rad=rres['rad'], maxBrow=rres['maxBrow'], tails=rres['tails'], cond=rres['cond'], prog_sha16=rchk.sha16, rexp=fr['rexp'], cexp=fr['cexp'], newton0=fr['err0'], track_bad=int(fr['rbad']), unknowns='(pE, uE, h1, h3, r, v2, v3)', rows='E1, E3, E4, E6_0, Rr, RQ_B, RA_B')
    if not rres['ok']:
        return (False, 'root tube', rt, None, None)
    okb, why, cenD, rad, blk = L.e0_block_root(ly, rchk, rres, pins)
    if not okb:
        return (False, why, rt, None, blk)
    rt.update(ok=True, rad=[int(v) for v in rad], cen=NB.dig(ly, cenD), Y=[NB.dig(ly, r) for r in rres['YD']])
    rmods = PZ.tube_models(ly, dict(cenD=cenD, rad=rad))
    return (True, '', rt, rmods, blk)

def fit_class(ly, name, cs, rcexp, pvc, pv_step, rpath, pins, rmods, N, d, dY, dY_fb):
    rec = dict(cluster=name, xi_seed=[cs[0].real, cs[0].imag])
    try:
        wc, rx, cx, e0c = EPI.scales(ly, L.class_fn(name, rcexp, [0] * 5, [0] * 5), 5, cs, pvc)
        ssys, chk = L.chk_of(ly, 5, L.class_fn(name, rcexp, rx, cx))
        zc = [wc[j] / 2.0 ** cx[j] for j in range(5)]
        zt, sbad, _ = PZ.track(ssys, zc, lambda si, sv: pv_step(sv) + rpath[si], n_iter=4)
        pvt = pv_step(1.0) + rpath[-1]
        sres = NB.fit_and_check(ly, ssys, chk, zt, 5, pvt, pins + rmods, N, d, dY)
        if not sres['ok'] and dY_fb > dY:
            s2 = NB.fit_and_check(ly, ssys, chk, zt, 5, pvt, pins + rmods, N, d, dY_fb)
            if s2['ok']:
                sres = s2
                rec['dY'] = dY_fb
        nz = sres['ok'] and NB.nz_ok(ly, sres['cenD'][0], sres['rad'][0])
        rec.update(ok=bool(nz), rad=[int(v) for v in sres['rad']], maxBrow=float(sres['maxBrow']), tail=float(max(sres['tails'])), track_bad=int(sbad), cond=float(sres['cond']), rexp=rx, cexp=cx, prog_sha16=chk.sha16, newton0=e0c, xi_cen=[wc[0].real, wc[0].imag])
        if sres['ok'] and (not nz):
            rec['err'] = 'xi guard0'
        if nz:
            rec['cen'] = NB.dig(ly, sres['cenD'])
            rec['Y'] = [NB.dig(ly, rr) for rr in sres['YD']]
    except (np.linalg.LinAlgError, AssertionError, ValueError, FloatingPointError, OverflowError, KeyError) as ex:
        rec.update(ok=False, err='%s: %s' % (type(ex).__name__, ex))
    return rec

def run(a):
    t0 = time.time()
    WT = ER.w_terms()
    SY = NB.Systems(a.d)
    ly = SY.ly
    pt = int(a.pt)
    e0, e1 = (Fr(v) for v in a.eps.split(','))
    Dcr, Dci = (Fr(v) for v in a.Dc.split(','))
    Dr, Ac, rA = (Fr(a.Dr), Fr(a.Ac), Fr(a.rA))
    need = L.rA_need(pt, e1, Dcr, Dci, Dr, Ac)
    assert rA >= need, 'rA %s < needed %s' % (rA, float(need))
    box = EPI.EBox((e0 + e1) / 2, (e1 - e0) / 2, Dcr, Dci, Dr, Ac, rA)
    pins = box.pins(ly)
    N, d = (a.N, ly.d)
    Dl = complex(float(Dcr), float(Dci))
    P, rseed, cseeds = L.seeds(pt, Dl)
    ec = float((e0 + e1) / 2)
    pv0 = [np.array([complex(ec)]), np.array([Dl]), np.array([complex(float(Ac))])]
    fr = fit_root(ly, WT, box, pv0, rseed, pins, N, d, a.dYr)
    okr, why, rt, rmods, blk = root_block(ly, fr, pins)
    boxd = dict(eps=[str(e0), str(e1)], Dc=[str(Dcr), str(Dci)], Dr=str(Dr), Ac=str(Ac), rA=str(rA))
    out = dict(kind='n3_E0_chartB_tube', version=0, point=pt, pE=[float(P['pE'].real), float(P['pE'].imag)], box=boxd, pins_meaning=['eps = ec + er z0 (m1 = eps^5, s = eps^(5/2))', 'Delta = Dc + Dr z1 (p = pE + eps^2 Delta)', 'A = Ac + rA z2 (Tau = -i (p - 3 A))'], rows='s0_erows_v1 class rows with cluster (K, rE); root rows E1, E3, E4, E6_0, Rr, RQ_B, RA_B', layout=dict(n=3, d=d, dY=a.dY, dYr=a.dYr, N=N, SC=ly.SC, s=ly.s), root_tube=rt, E0_block=blk, clusters={}, open=[], code=L.code_pins())
    print('pt %d root ok %s (%s) rad %s maxBrow %.3g rexp %s cexp %s (%.1f s)' % (pt, okr, why, rt['rad'], rt['maxBrow'], rt['rexp'], rt['cexp'], time.time() - t0), flush=True)
    if not okr:
        out['summary'] = dict(npass=0, n=20, root_ok=False, why=why, disj_unresolved=1, cross_ok=False, cpu_s=time.time() - t0)
        return out
    pvc = pv0 + [np.array([fr['zsc'][j]]) for j in range(7)]
    unres = 0
    for name in L.CLUSTERS:
        okc = []
        for ci, cs in enumerate(cseeds[name]):
            tc = time.time()
            rec = fit_class(ly, name, cs, rt['cexp'], pvc, fr['pv_step'], fr['rpath'], pins, rmods, N, d, a.dY, a.dY_fb)
            rec['c'] = ci
            rec['sec'] = time.time() - tc
            (okc if rec.get('ok') else out['open']).append(rec)
            print('  %s c%d xi %s ok %-5s cexp %s maxBrow %.3g tail %.1e %.1f s %s' % (name, ci, '%.3f%+.3fi' % (cs[0].real, cs[0].imag), rec.get('ok'), rec.get('cexp'), rec.get('maxBrow', float('nan')), rec.get('tail', float('nan')), rec['sec'], rec.get('err', '')), flush=True)
        cd = dict(classes=okc)
        if okc:
            dj = NB.disj_record('E0_chartB_' + name, '2', okc)
            cd['disj'] = dict(n_classes=len(dj['classes']), pairs=len(dj['witness']), unresolved=dj['unresolved'], n_disc=dj['n_disc'], kmax=dj['kmax'])
            unres += len(dj['unresolved'])
        out['clusters'][name] = cd
    tmax = dict(((n, max([L.class_hi(ly, cl, 1) for cl in out['clusters'][n]['classes']] or [Fr(0)])) for n in L.CLUSTERS))
    kmax = dict(((n, max([L.class_hi(ly, cl, 4) for cl in out['clusters'][n]['classes']] or [Fr(0)])) for n in L.CLUSTERS))
    cross = L.cross_clusters(ly, rt, e1, tmax, kmax)
    out['cross_disj'] = cross
    out['hi_t'] = dict(((n, str(v)) for n, v in tmax.items()))
    out['hi_kap'] = dict(((n, str(v)) for n, v in kmax.items()))
    npass = sum((len(out['clusters'][n]['classes']) for n in L.CLUSTERS))
    out['summary'] = dict(npass=npass, n=20, root_ok=True, fails=[(r['cluster'], r['c']) for r in out['open']], disj_unresolved=unres, cross_ok=all((c['ok'] for c in cross)), maxBrow_max=max([r['maxBrow'] for n in L.CLUSTERS for r in out['clusters'][n]['classes']] or [None]), cpu_s=time.time() - t0)
    for c in cross:
        print('  cross %s by %s margin %.4f ok %s' % (c['pair'], c['by'], c['margin'], c['ok']), flush=True)
    return out

def kill(rec, stored=None):
    t0 = time.time()
    ly = NB.Systems(rec['layout']['d']).ly
    pins = L.box_pins_B(ly, rec['box'])
    rt = rec['root_tube']
    rmods = L.root_models(ly, rt)
    lst = [(n, cl['c'], cl) for n in L.CLUSTERS for cl in rec['clusters'][n]['classes']]
    cls = L.kill_classes(ly, lst, rt, pins, rmods, stored, L.t_range_B(int(rec['point']), rec['box']))
    return dict(kind='e0_kill', version=1, chart='B', classes=cls, summary=dict(n=len(cls), killed=sum((1 for c in cls if c['kill'])), cpu_s=time.time() - t0))

class NS:

    def __init__(self, **kw):
        self.__dict__.update(kw)
