import os
import sys
import time
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)
import start_values
import e0_lib_v1 as L
import e0_leafB_v1 as LB
import e0_leafP_v1 as LP
np, NB, PZ, EPI, ER = (L.np, L.NB, L.PZ, L.EPI, L.ER)
UN = LP.UN

def pair_part(ly, name, cseeds_c, cseeds_o, fr, rt, rmods, pins, pv0, pvo_base, Dl, off, ec, Ac, N, d):
    from ptm_pp_gen_v1 import newton
    rsys, zsc, rcexp = (fr['rsys'], fr['zsc'], rt['cexp'])
    pvc = pv0 + [np.array([zsc[j]]) for j in range(7)]
    pv_o = pvo_base
    zr_o, _ = newton(rsys, [np.array([v]) for v in zsc], pv_o, iters=8)
    pvo = pv_o + [np.array([complex(v[0])]) for v in zr_o]
    Zc0 = []
    for cs_ in cseeds_c[name]:
        try:
            wc, _, _, _ = EPI.scales(ly, L.class_fn(name, rcexp, [0] * 5, [0] * 5), 5, cs_, pvc)
        except (np.linalg.LinAlgError, ValueError, FloatingPointError):
            wc = [complex(v) for v in cs_]
        Zc0.append(np.array(wc))
    Zc0 = np.array(Zc0)
    best = (9000000000.0, -1, -1)
    for i in range(5):
        for j in range(i):
            dd = float(abs(Zc0[i][0] - Zc0[j][0]))
            if dd < best[0]:
                best = (dd, i, j)
    xi_mid = (Zc0[best[1]][0] + Zc0[best[2]][0]) / 2
    Zo = []
    for cs_ in cseeds_o[name]:
        wc, _, _, _ = EPI.scales(ly, L.class_fn(name, rcexp, [0] * 5, [0] * 5), 5, cs_, pvo)
        Zo.append(np.array(wc))
    Zo = np.array(Zo)
    near = sorted(range(5), key=lambda i: abs(Zo[i][0] - xi_mid))
    i1, i2 = (near[0], near[1])
    g = 0
    _, rexp_c, _, _ = EPI.scales(ly, L.class_fn(name, rcexp, [0] * 5, [0] * 5), 5, list(Zo[i1]), pvo)
    gv = np.array([Zo[i1][g], Zo[i2][g]])
    cm = gv.mean()
    c0q = (int(round(cm.real * 2 ** 20)), int(round(cm.imag * 2 ** 20)))
    c0 = complex(*c0q) / 2 ** 20
    pv_step, rpath = (fr['pv_step'], fr['rpath'])

    def lifted(se_):
        cs_, others_ = LP.chart_pair_E0(name, g, c0q, se_, rcexp, rexp_c, ly.ONE)
        LS_ = LP.EPA.LiftSys2(cs_, ly.ONE)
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
        fres = LP.B1E.fit_and_check2(ly, LS, zt, LS.n, pv_step(1.0) + rpath[-1], pins + rmods, N, d, d)
        lchk = NB.Chk(ly.ONE, LS.n, LS.Fprog, LS.Fo)
        lok, lrad, _, lBm, lits = NB.krawczyk_lean(ly, lchk, fres['cenD'], fres['YD'], pins + rmods, fres['rad'] if fres['ok'] else [1 << ly.SC - 40] * LS.n)
        sepv = np.abs(np.sqrt(zt[1] * zt[1] + 4 * zt[0])) * 2.0 ** se
        pair = dict(ok=bool(lok), members_offset=[int(i1), int(i2)], g=UN[g], se=se, c0q=list(c0q), its=lits, tail=max(fres['tails']), cond=fres['cond'], maxBrow=max((sum(r_) for r_ in lBm)) / ly.ONE, rad=[int(v) for v in lrad], member_sep=[float(np.min(sepv)), float(np.max(sepv))], newton0=float(ew), track_bad=int(tbad), rexp=rexp_c, prog_sha16=lchk.sha16, b1_ok=bool(fres['ok']), cen=NB.dig(ly, fres['cenD']) if lok else None, Y=[NB.dig(ly, r_) for r_ in fres['YD']] if lok else None, sec=time.time() - t1)
    except (np.linalg.LinAlgError, AssertionError, ValueError, FloatingPointError, OverflowError, KeyError) as ex:
        pair = dict(ok=False, err='%s: %s' % (type(ex).__name__, ex), members_offset=[int(i1), int(i2)], g=UN[g])
    Zc, failed_c = ({}, [])
    for ci, cs_ in enumerate(cseeds_c[name]):
        try:
            wc1, _, _, _ = EPI.scales(ly, L.class_fn(name, rcexp, [0] * 5, [0] * 5), 5, cs_, pvc)
            if not np.all(np.isfinite(np.array(wc1))):
                raise ValueError('non-finite Newton')
            Zc[ci] = np.array(wc1)
        except (np.linalg.LinAlgError, AssertionError, ValueError, FloatingPointError):
            failed_c.append(ci)
    have = sorted(Zc)
    drop = sorted([(float(abs(Zc[ci][0] - xi_mid)), ci) for ci in have])[:max(len(have) - 3, 0)]
    dropped = [ci for _, ci in drop] + failed_c
    singles, opens = ([], [])
    for ci, cs_ in enumerate(cseeds_c[name]):
        if ci in dropped:
            continue
        rec = LB.fit_class(ly, name, cs_, rcexp, pvc, pv_step, rpath, pins, rmods, N, d, 2, 6)
        rec['c'] = ci
        (singles if rec.get('ok') else opens).append(rec)
    return dict(pair=pair, singles=singles, open=opens, dropped_as_pair=dropped)

def pair_disj(ly, name, part, rt, e1):
    unres = 0
    det = {}
    sg = part['singles']
    if len(sg) >= 2:
        dj = NB.disj_record('E0_pair_' + name, '2', sg)
        det['singles'] = dict(classes=dj['classes'], unresolved=dj['unresolved'])
        unres += len(dj['unresolved'])
    okD, hull = LP.hull_discs(ly, part['pair'])
    unres += 0 if okD else 1
    det['pair_vs_singles'] = []
    for s in sg:
        sd = LP.single_discs(ly, s)
        ok = any((LP.apart(hull[j], sd[j]) for j in range(5)))
        det['pair_vs_singles'].append(dict(c=s['c'], ok=bool(ok)))
        unres += 0 if ok else 1
    det['hull_hi_t'] = str(L.hi_abs_disc(hull[1]))
    det['hull_hi_kap'] = str(L.hi_abs_disc(hull[4]))
    return (unres, det)

def run(a):
    t0 = time.time()
    WT = ER.w_terms()
    ly = NB.Systems(a.d).ly
    pt = int(a.pt)
    e0, e1 = (Fr(v) for v in a.eps.split(','))
    Dcr, Dci = (Fr(v) for v in a.Dc.split(','))
    Dr, Ac, rA = (Fr(a.Dr), Fr(a.Ac), Fr(a.rA))
    assert rA >= L.rA_need(pt, e1, Dcr, Dci, Dr, Ac), 'rA too small'
    box = EPI.EBox((e0 + e1) / 2, (e1 - e0) / 2, Dcr, Dci, Dr, Ac, rA)
    pins = box.pins(ly)
    N, d = (a.N, ly.d)
    Dl = complex(float(Dcr), float(Dci))
    P, rseed, cseeds = L.seeds(pt, Dl)
    ec = float((e0 + e1) / 2)
    pv0 = [np.array([complex(ec)]), np.array([Dl]), np.array([complex(float(Ac))])]
    fr = LB.fit_root(ly, WT, box, pv0, rseed, pins, N, d, 2)
    okr, why, rt, rmods, blk = LB.root_block(ly, fr, pins)
    boxd = dict(eps=[str(e0), str(e1)], Dc=[str(Dcr), str(Dci)], Dr=str(Dr), Ac=str(Ac), rA=str(rA))
    rec = dict(kind='n3_E0_chartB_leaf', version=0, point=pt, box=boxd, pins_meaning=['eps = ec + er z0 (m1 = eps^5, s = eps^(5/2))', 'Delta = Dc + Dr z1 (p = pE + eps^2 Delta)', 'A = Ac + rA z2 (Tau = -i (p - 3 A))'], rows='s0_erows_v1 class rows with cluster (K, rE); root rows E1, E3, E4, E6_0, Rr, RQ_B, RA_B', layout=dict(n=3, d=d, N=N, SC=ly.SC, s=ly.s), root_tube=rt, E0_block=blk, clusters={}, failed={}, modes=dict(a.modes), code=L.code_pins())
    kill = dict(kind='e0_kill_leaf', version=1, chart='B', clusters={})
    if not okr:
        rec['failed'] = dict(((n, 'root: ' + why) for n in a.modes))
        rec['summary'] = dict(passed=[], failed=sorted(a.modes), cpu_s=time.time() - t0)
        return (rec, kill)
    pvc = pv0 + [np.array([fr['zsc'][j]]) for j in range(7)]
    Tr = L.t_range_B(pt, boxd)
    cseeds_o = None
    for name in L.CLUSTERS:
        if name not in a.modes:
            continue
        mode = a.modes[name]
        if mode == 'single':
            cls, bad = ([], [])
            for ci, cs in enumerate(cseeds[name]):
                r_ = LB.fit_class(ly, name, cs, rt['cexp'], pvc, fr['pv_step'], fr['rpath'], pins, rmods, N, d, 2, 6)
                r_['c'] = ci
                (cls if r_.get('ok') else bad).append(r_)
            if bad:
                rec['failed'][name] = 'tubes %d/5' % len(cls)
                continue
            dj = NB.disj_record('E0_chartB_' + name, '2', cls)
            if dj['unresolved']:
                rec['failed'][name] = 'disj unresolved %d' % len(dj['unresolved'])
                continue
            ks = L.kill_classes(ly, [(name, c['c'], c) for c in cls], rt, pins, rmods, None, Tr)
            if not all((k['kill'] for k in ks)):
                rec['failed'][name] = 'kills %d/5' % sum((1 for k in ks if k['kill']))
                continue
            rec['clusters'][name] = dict(mode='single', classes=cls, disj=dict(n_classes=len(dj['classes']), pairs=len(dj['witness']), unresolved=[], n_disc=dj['n_disc'], kmax=dj['kmax']))
            kill['clusters'][name] = dict(mode='single', classes=ks)
        else:
            if cseeds_o is None:
                dirv = Dl / start_values.size(Dl) if abs(Dl) > 0 else 1.0
                off = 0.8 * float(Dr) * dirv
                _, _, cseeds_o = L.seeds(pt, Dl + off)
                pvo_base = [np.array([complex(ec)]), np.array([Dl + off]), np.array([complex(float(Ac))])]
            part = pair_part(ly, name, cseeds, cseeds_o, fr, rt, rmods, pins, pv0, pvo_base, Dl, None, ec, Ac, N, d)
            if not part['pair']['ok'] or part['open'] or len(part['singles']) != 3 or (len(part['dropped_as_pair']) != 2):
                rec['failed'][name] = 'pair %s singles %d/3' % (part['pair']['ok'], len(part['singles']))
                continue
            unres, det = pair_disj(ly, name, part, rt, e1)
            if unres:
                rec['failed'][name] = 'pair disj unresolved %d' % unres
                continue
            pk = LP.pair_kill(ly, name, part['pair'], rt, pins, rmods, None, Tr)
            ks = L.kill_classes(ly, [(name, c['c'], c) for c in part['singles']], rt, pins, rmods, None, Tr)
            if pk['kill'] is None or not all((k['kill'] for k in ks)):
                rec['failed'][name] = 'pair kill %s, single kills %d/3' % (pk['kill'], sum((1 for k in ks if k['kill'])))
                continue
            rec['clusters'][name] = dict(mode='pair', pair=part['pair'], singles=part['singles'], dropped_as_pair=part['dropped_as_pair'], disj=det)
            kill['clusters'][name] = dict(mode='pair', pair=pk, singles=ks)
    rec['summary'] = dict(passed=sorted(rec['clusters']), failed=sorted(rec['failed']), cpu_s=time.time() - t0)
    return (rec, kill)

def cluster_hi(ly, ent):
    cls = ent['classes'] if ent['mode'] == 'single' else ent['singles']
    th = max([L.class_hi(ly, c, 1) for c in cls] or [Fr(0)])
    kh = max([L.class_hi(ly, c, 4) for c in cls] or [Fr(0)])
    if ent['mode'] == 'pair':
        okD, hull = LP.hull_discs(ly, ent['pair'])
        th = max(th, L.hi_abs_disc(hull[1]))
        kh = max(kh, L.hi_abs_disc(hull[4]))
    return (th, kh)

def check(ly, rec, kill):
    fails = []
    WT = ER.w_terms()
    pins = L.box_pins_B(ly, rec['box'])
    rt = rec['root_tube']
    _, rchk = L.chk_of(ly, 7, L.root_fn(WT, rt['rexp'], rt['cexp']))
    cenD = NB.pairs_of(ly, rt['cen'])
    rad = [int(r) for r in rt['rad']]
    ok, _, _ = rchk.check(ly, cenD, rad, [NB.pairs_of(ly, r) for r in rt['Y']], pins)
    if not (rt.get('ok') and ok and (rchk.sha16 == rt['prog_sha16'])):
        fails.append('root tube')
    okb, why = L.check_e0_block(ly, rt, rec.get('E0_block'))
    if not okb:
        fails.append('E0 block: ' + why)
    rmods = PZ.tube_models(ly, dict(cenD=cenD, rad=rad))
    Tr = L.t_range_B(int(rec['point']), rec['box'])

    def tube(name, cl):
        _, chk = L.chk_of(ly, 5, L.class_fn(name, rt['cexp'], cl['rexp'], cl['cexp']))
        cc = NB.pairs_of(ly, cl['cen'])
        cr = [int(r) for r in cl['rad']]
        okt, _, _ = chk.check(ly, cc, cr, [NB.pairs_of(ly, r) for r in cl['Y']], pins + rmods)
        return bool(okt and chk.sha16 == cl['prog_sha16'] and NB.nz_ok(ly, cc[0], cr[0]))
    for name, ent in rec['clusters'].items():
        ke = kill['clusters'].get(name)
        if ke is None or ke.get('mode') != ent['mode']:
            fails.append('%s kill entry' % name)
            continue
        if ent['mode'] == 'single':
            cls = ent['classes']
            if sorted((c['c'] for c in cls)) != [0, 1, 2, 3, 4]:
                fails.append('%s class set' % name)
            for cl in cls:
                if not tube(name, cl):
                    fails.append('%s c%d tube' % (name, cl['c']))
            if NB.disj_record('E0_chartB_' + name, '2', cls)['unresolved']:
                fails.append('%s disj' % name)
            st = dict(((k['key'], k) for k in ke['classes']))
            ks = L.kill_classes(ly, [(name, c['c'], c) for c in cls], rt, pins, rmods, st, Tr)
            if not (len(ks) == 5 and all((k['kill'] for k in ks)) and ([k['kill'] for k in ks] == [k['kill'] for k in ke['classes']])):
                fails.append('%s kills' % name)
        else:
            pr = ent['pair']
            LS, lchk = LP.lift_chk(ly, name, pr, rt['cexp'])
            okt, _, _ = lchk.check(ly, NB.pairs_of(ly, pr['cen']), [int(r) for r in pr['rad']], [NB.pairs_of(ly, r) for r in pr['Y']], pins + rmods)
            if not (pr.get('ok') and okt and (lchk.sha16 == pr['prog_sha16'])):
                fails.append('%s pair tube' % name)
            sg = ent['singles']
            if not (len(ent['dropped_as_pair']) == 2 and sorted([c['c'] for c in sg] + ent['dropped_as_pair']) == [0, 1, 2, 3, 4]):
                fails.append('%s class set' % name)
            for cl in sg:
                if not tube(name, cl):
                    fails.append('%s c%d tube' % (name, cl['c']))
            unres, _ = pair_disj(ly, name, dict(pair=pr, singles=sg), rt, Fr(rec['box']['eps'][1]))
            if unres:
                fails.append('%s pair disj' % name)
            pk = LP.pair_kill(ly, name, pr, rt, pins, rmods, ke['pair'], Tr)
            if not (pk['kill'] is not None and pk['kill'] == ke['pair']['kill'] and (pk['lifted_sha16'] == ke['pair']['lifted_sha16'])):
                fails.append('%s pair kill' % name)
            st = dict(((k['key'], k) for k in ke['singles']))
            ks = L.kill_classes(ly, [(name, c['c'], c) for c in sg], rt, pins, rmods, st, Tr)
            if not (len(ks) == 3 and all((k['kill'] for k in ks)) and ([k['kill'] for k in ks] == [k['kill'] for k in ke['singles']])):
                fails.append('%s single kills' % name)
    return fails
