#!/usr/bin/env python3

import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'NUMEXPR_NUM_THREADS'):
    os.environ.setdefault(_v, '1')
import sys
import json
import gzip
import time
import copy
import base64
import zlib
import hashlib
import argparse
from fractions import Fraction
import numpy as np

sys.set_int_max_str_digits(0)
S = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUTDIR = os.path.join(S, 'd3np_adisc', 'prod_verify')
for _p in (os.path.join(S, 'd3np_adisc'), os.path.join(S, 'd3np_end', 'adisc'), os.path.join(S, 'd3lean', 'ptm')):
    if _p not in sys.path:
        sys.path.insert(0, _p)
import ptm_ref_v1 as R
import ptm_pp_gen_v1 as PG
import ptm_adisc_v1 as P
import arcpilot_disc_v4 as D

PINS = {'d3lean/ptm/ptm_ref_v1.py': 'ca7df0a093f403e1', 'd3lean/ptm/ptm_kill_v1.py': '95028d0c51be1e10',
        'd3lean/ptm/ptm_pp_gen_v1.py': '98de72cba94ecf24', 'd3lean/ptm/ptm_dsl_v1.py': '593a4bc43715a685',
        'd3np_end/adisc/ptm_adisc_v1.py': 'd0d18d7f9b98d05e', 'd3np_adisc/arcpilot_disc_v4.py': '791bf6877fa91e66',
        'd3np_adisc/arcpilot_lib.py': 'c7a7ebc0f812e381'}
TOL = 1e-9
VALID = (1, 3, 4)
SAMPLE_MARGIN, SAMPLE_RATE = 0.05, 20
SELF = hashlib.sha256(open(os.path.abspath(__file__), 'rb').read()).hexdigest()[:16]

def engine():
    mods = '/'.join(getattr(f, '__module__', '?') for f in (R.cm_mul, PG.tube_check_models, P.disjoint))
    return 'FASTPTM=%s PYTHONPATH=%s cm_mul/tcm/disjoint=%s' % (os.environ.get('FASTPTM', ''), os.environ.get('PYTHONPATH', ''), mods)

def stored_margin(x):

    its, mb = x.get('its'), x.get('maxBrow')
    if not its or its < 2 or mb is None:
        return float('-inf')
    return 7 / 27 - mb

def sample_select(path, rec, cands):

    seed = hashlib.sha256(os.path.basename(path).encode()).hexdigest()
    low = sorted(ci for ci in cands if stored_margin(rec['results'][ci]) < SAMPLE_MARGIN
                 or 'C' in ((rec['results'][ci].get('kill') or {}).get('passing') or []))
    rest = [ci for ci in cands if ci not in set(low)]
    k = -(-len(rest) // SAMPLE_RATE)
    rand = sorted(sorted(rest, key=lambda ci: hashlib.sha256(('%s:%d' % (seed, ci)).encode()).hexdigest())[:k])
    return seed, low, rand

def engine_check():
    bad = []
    for rel, pin in PINS.items():
        path = os.path.join(S, rel)
        mod = sys.modules.get(os.path.basename(rel)[:-3])
        got = hashlib.sha256(open(path, 'rb').read()).hexdigest()[:16]
        if got != pin or mod is None or os.path.abspath(mod.__file__) != path:
            bad.append('%s sha16 %s pin %s loaded %s' % (rel, got, pin, getattr(mod, '__file__', None)))
    if D.P is not P:
        bad.append('arcpilot_disc_v4.P is not the pinned ptm_adisc_v1')
    return bad

def load(path):
    with (gzip.open(path, 'rt') if path.endswith('.gz') else open(path)) as f:
        return json.load(f)

def dec_int(s):

    return int.from_bytes(zlib.decompress(base64.b64decode(s)), 'little', signed=True)

def enc_int(v):

    return base64.b64encode(zlib.compress(v.to_bytes((v.bit_length() + 8) // 8 + 1, 'little', signed=True), 9)).decode()

def nfft(d):
    return max(16, 2 * d + 4)

def setup_deg(rec, d):

    lay, b = rec['layout'], rec['box']
    P.setup(int(b['m1q']), int(b['m2q']), int(b['hq']), int(rec['acq'][0]), int(rec['acq'][1]), [rec['r']], d, d,
            int(lay['SC']), int(lay['s']), nfft(d))
    P.G.update(adapt=6, maxmove=0.2)
    return P.G['pins_r'][rec['r']], bool(P.G['b_info'][rec['r']]['ok'])

def centre_coefs(ly, cenD, N, d):

    h = N // 2
    keys = [(a0, a1, a2) for a0 in range(h) for a1 in range(h) for a2 in range(h) if a0 + a1 + a2 <= d]
    out = []
    for pr, pi in cenD:
        ur, ui = ly.unpack(pr), ly.unpack(pi)
        out.append({a: complex(ur[a] / ly.ONE, ui[a] / ly.ONE) for a in keys})
    return out

def rebuild(ly, sysm, cos):

    G = P.G
    T0, T1, T2 = G['T']
    n = sysm.n
    cv = [P.peval3(co, T0, T1, T2) for co in cos]
    bv = P.base(1.0, 1.0)
    Jv = sysm.Jnum(cv, bv)
    Jm = np.stack([np.stack([np.broadcast_to(np.asarray(Jv[i][j], dtype=complex), T0.shape) for j in range(n)], -1)
                   for i in range(n)], -2)
    Yv = np.linalg.inv(Jm)
    Ym = [[P.to_model(ly, P.taylor3(Yv[..., i, j], G['N'], G['dY'])[0])[0] for j in range(n)] for i in range(n)]
    return Ym, cv, bv

def guards_ok(ly, sysm, cenD, Ym, pins, rad):

    n = sysm.n
    cen = [R.cm_mk(ly, *p)[0] for p in cenD]
    resF, ok = R.eval_prog(ly, sysm.Fprog, cen, pins, [])
    Fc = [R.node_at(resF, k) for k in sysm.Fo]
    for i in range(n):
        acc = R.cm_cst(ly, 0, 0)
        for j in range(n):
            t, o = R.cm_mul(ly, Ym[i][j], Fc[j])
            ok = ok and o
            acc = R.cm_add(acc, t)
        ok = ok and R.cm_norm(ly, acc)[1]
    resJ, okJ = R.eval_prog(ly, sysm.Jprog, [R.cm_adde(c, r) for c, r in zip(cen, rad)], pins, [])
    ok = ok and okJ
    Jt = [[R.node_at(resJ, k) for k in row] for row in sysm.Jo]
    for i in range(n):
        for j in range(n):
            acc = R.cm_cst(ly, ly.ONE, 0) if i == j else R.cm_cst(ly, 0, 0)
            for k in range(n):
                t, o = R.cm_mul(ly, Ym[i][k], Jt[k][j])
                ok = ok and o
                acc = R.cm_sub(acc, t)
            ok = ok and R.cm_norm(ly, acc)[1]
    return ok

def krawczyk(ly, sysm, cenD, Ym, pins, rad):

    ok, rho, Bm = PG.tube_check_models(ly, sysm, cenD, Ym, pins, rad)
    n = sysm.n
    slack = [rad[i] * ly.ONE - (rho[i] * ly.ONE + sum(Bm[i][j] * rad[j] for j in range(n))) for i in range(n)]
    marg = min(float(Fraction(slack[i], rad[i] * ly.ONE)) if rad[i] > 0 else float('-inf') for i in range(n))
    out = dict(margin=marg, maxBrow=max(sum(Bm[i]) / ly.ONE for i in range(n)), slack=[int(v) for v in slack])
    if ok:
        out.update(st='PASS', why='')
    elif all(v > 0 for v in slack):
        out.update(st='FAIL', why='guard (an ok flag of the exact arithmetic)')
    elif marg >= -TOL and guards_ok(ly, sysm, cenD, Ym, pins, rad):
        out.update(st='FAIL_REBUILT_Y', why='margin %.3e within rounding of 0' % marg)
    else:
        out.update(st='FAIL', why='krawczyk margin %.3e' % marg)
    return out

def kill_check(chart, cos, cenD, cv, bv, rad, pins, stored, d=None, r=None):

    allc = list((stored or {}).get('passing') or [])
    claimed = [int(t) for t in allc if t != 'C']
    try:
        got = P.kill_for({'chart': tuple(chart)}, (cos, cenD, cv, bv), rad, pins)
    except Exception as ex:
        got = dict(kill=None, reason='exception %s' % ex)
    gp = [int(t) for t in (got.get('passing') or [])]
    cok, cwhy = None, ''
    if 'C' in allc:
        try:
            if os.path.join(S, 'd3np_adisc', 'lpkill') not in sys.path:
                sys.path.insert(0, os.path.join(S, 'd3np_adisc', 'lpkill'))
            import lpkill_prod_v1 as LP
            cok = bool(LP.c_verify(stored.get('C'), list(chart), d, cenD, rad, r))
        except Exception as ex:
            cok, cwhy = False, ', C exception %r' % (ex,)
    miss = [t for t in claimed if t not in gp] + (['C'] if cok is False else [])
    valid = sorted(set(claimed) & set(gp) & set(VALID)) + (['C'] if cok else [])
    out = dict(claimed=claimed + (['C'] if 'C' in allc else []), got=gp, valid=valid, same=(got == stored))
    if cwhy:
        got = dict(got, reason=(got.get('reason') or '') + cwhy)
    if not miss:
        out.update(st='PASS', why='')
    else:
        mk = {1: got.get('m_T2'), 3: got.get('m_T3a'), 4: got.get('m_T3b')}
        thin = all(mk.get(t) is not None and -TOL <= mk[t] <= 0 for t in miss)
        out.update(st='FAIL_REBUILT_SEED' if thin else 'FAIL',
                   why='claimed %s not re-passed (re-run passing %s%s)' % (miss, gp, (', ' + got['reason']) if got.get('reason') else ''))
    return out

def pairset(x):
    return sorted(tuple(int(v) if not isinstance(v, bool) else v for v in p) for p in ((x or {}).get('bad') or []))

def gate(limit):
    while limit and float(open('/proc/loadavg').read().split()[1]) > limit:
        time.sleep(15)

# ------------------------------------------------------------------ PRODDISC_v1
def verify_proddisc(path, rec, only=None, strict=False, quiet=False, sample=False):
    C0 = time.process_time()
    tm = dict(setup=0.0, Y=0.0, krawczyk=0.0, kill=0.0, ob=0.0, disj_d1=0.0, disj_d2=0.0)
    fails, warns = [], []
    lay = rec['layout']
    d1, d2 = int(lay['d1']), int(lay['d2'])
    classes, results, labels = rec['classes'], rec['results'], rec['labels']
    n = len(classes)
    if len(results) != n or len(labels) != n:
        fails.append('record: %d classes, %d results, %d labels' % (n, len(results), len(labels)))
    ac = complex(*rec['ac'])
    if [int(round(ac.real * 2 ** 30)), int(round(ac.imag * 2 ** 30))] != [int(v) for v in rec['acq']]:
        fails.append('record: acq != round(ac 2^30)')
    any_d2 = any(x.get('d') == d2 for x in results)
    if int(lay['N']) != nfft(d2 if any_d2 else d1):
        warns.append('layout N %s != N of the last setup %d (the verifier uses N(d) = max(16, 2d + 4) per degree)'
                     % (lay['N'], nfft(d2 if any_d2 else d1)))
    nod2 = set(rec.get('nod2') or [])
    if any(x.get('d') == d2 and x.get('cls') in nod2 for x in results):
        warns.append('a nod2 class carries a d2 result')
    cls = [dict(chart=tuple(c['chart'])) for c in classes]
    per, byd = {}, {d1: [], d2: []}
    for ci, x in enumerate(results):
        e = dict(cls=ci, label=x.get('label'), ok=bool(x.get('ok')), d=x.get('d'), chart=list(x.get('chart') or []))
        per[ci] = e
        probs = []
        if x.get('cls') != ci:
            probs.append('cls field %s' % x.get('cls'))
        if ci < len(labels) and x.get('label') != labels[ci]:
            probs.append('label %s != labels[%d]' % (x.get('label'), ci))
        if ci < n and tuple(x.get('chart') or ()) != cls[ci]['chart']:
            probs.append('chart differs from classes[%d]' % ci)
        if e['ok']:
            if x.get('d') not in (d1, d2):
                probs.append('degree %s not in layout' % x.get('d'))
            elif len(x.get('cenZ') or []) != 5 or len(x.get('rad') or []) != 5:
                probs.append('no centre model or radii')
            elif not probs:
                byd[x['d']].append(ci)
        if probs:
            e.update(st='FAIL', why='; '.join(probs))
    for ci in byd[d1] + byd[d2]:
        per[ci]['smargin'] = stored_margin(results[ci])
    smp = None
    if sample:
        seed, low, rand = sample_select(path, rec, sorted(byd[d1] + byd[d2]))
        only = set(low) | set(rand)
        smp = dict(seed16=seed[:16], ok=len(byd[d1]) + len(byd[d2]), low=low, rand=rand)
    data, obx, djr = {}, {}, {}
    for d in (d1, d2):
        idx = byd[d]
        if d == d2 and not idx:
            continue
        t = time.process_time()
        pins, bok = setup_deg(rec, d)
        tm['setup'] += time.process_time() - t
        G = P.G
        ly = G['ly']
        if not bok:
            fails.append('pins: rcp guard of the b model failed at d%d' % d)
        for ci in idx:
            x, e = results[ci], per[ci]
            cenD = [(dec_int(a), dec_int(b)) for a, b in x['cenZ']]
            rad = [int(v) for v in x['rad']]
            data[ci] = (cenD, rad)
            t = time.process_time()
            ob = D.outer_boxes({'cenD': cenD, 'rad': rad})
            obx[ci] = (list(cls[ci]['chart']), ob)
            e['ob'] = 'PASS' if ob == x.get('ob') else 'FAIL'
            tm['ob'] += time.process_time() - t
            if only is not None and ci not in only:
                e['st'] = 'SKIP' if e['ob'] == 'PASS' else 'FAIL'
                if e['ob'] != 'PASS':
                    e['why'] = 'recomputed ob differs from the stored ob'
                continue
            if not all(R.cm_mk(ly, a, b)[1] for a, b in cenD) or min(rad) <= 0:
                e.update(tube='FAIL', tube_why='centre layout (cm_mk) or radius <= 0')
                continue
            sysm = P.system_for(cls[ci]['chart'])
            t = time.process_time()
            try:
                cos = centre_coefs(ly, cenD, G['N'], d)
                Ym, cv, bv = rebuild(ly, sysm, cos)
            except (AssertionError, np.linalg.LinAlgError) as ex:
                e.update(tube='FAIL', tube_why='Y rebuild %s' % type(ex).__name__)
                continue
            tm['Y'] += time.process_time() - t
            t = time.process_time()
            kr = krawczyk(ly, sysm, cenD, Ym, pins, rad)
            tm['krawczyk'] += time.process_time() - t
            e.update(tube=kr['st'], tube_why=kr['why'], margin=kr['margin'], maxBrow=kr['maxBrow'],
                     maxBrow_same=(kr['maxBrow'] == x.get('maxBrow')), slack=kr['slack'])
            if (x.get('kill') or {}).get('passing'):
                t = time.process_time()
                kc = kill_check(cls[ci]['chart'], cos, cenD, cv, bv, rad, pins, x['kill'], d=d, r=rec['r'])
                tm['kill'] += time.process_time() - t
                e.update(kill=kc['st'], kill_why=kc['why'], claimed=kc['claimed'], got=kc['got'], valid=kc['valid'],
                         kill_same=kc['same'])
            else:
                e.update(kill='NONE', claimed=[], valid=[])
        if d == d1:
            t = time.process_time()
            okt = [dict(cls=ci, ok=True, rad=data[ci][1], cenD=data[ci][0]) for ci in idx]
            dj = P.disjoint(okt, cls) if len(okt) > 1 else dict(pairs=0, bad=[])
            djr['d1'] = dict(pairs=dj['pairs'], bad=[list(p) for p in dj['bad']],
                             match=(dj['pairs'] == (rec.get('disj_d1') or {}).get('pairs') and pairset(dj) == pairset(rec.get('disj_d1'))))
            tm['disj_d1'] += time.process_time() - t
    t = time.process_time()
    b1 = {ci: obx[ci] for ci in byd[d1]}
    b2 = {ci: obx[ci] for ci in byd[d2]}
    a = D.cross_disjoint(b2, b1)
    bb = D.cross_disjoint(b2, b2)
    dj2 = dict(pairs=a['pairs'] + bb['pairs'] // 2, bad=a['bad'] + [p for p in bb['bad'] if p[0] < p[1]])
    djr['d2'] = dict(pairs=dj2['pairs'], bad=[list(p) for p in dj2['bad']],
                     match=(dj2['pairs'] == (rec.get('disj_d2') or {}).get('pairs') and pairset(dj2) == pairset(rec.get('disj_d2'))))
    tm['disj_d2'] += time.process_time() - t

    for ci, e in per.items():
        if 'st' in e:
            continue
        if not e['ok']:
            e['st'] = 'NOT_CLAIMED'
            continue
        bad = [k for k in ('tube', 'kill', 'ob') if str(e.get(k, '')).startswith('FAIL')]
        if not bad:
            e['st'] = 'PASS'
        elif all(e[k] in ('FAIL_REBUILT_Y', 'FAIL_REBUILT_SEED') for k in bad):
            e['st'] = e[bad[0]]
        else:
            e['st'] = 'FAIL'
    cnt = lambda key, val: sum(1 for e in per.values() if e.get(key) == val)
    tot = dict(classes=n, claimed_ok=len(byd[d1]) + len(byd[d2]), ok_d1=len(byd[d1]), ok_d2=len(byd[d2]),
               tube_pass=cnt('tube', 'PASS'), tube_fail=cnt('tube', 'FAIL'), tube_fail_rebuilt_y=cnt('tube', 'FAIL_REBUILT_Y'),
               kill_claims=sum(1 for e in per.values() if e.get('kill') not in (None, 'NONE')),
               kill_pass=cnt('kill', 'PASS'), kill_fail=cnt('kill', 'FAIL'), kill_fail_rebuilt_seed=cnt('kill', 'FAIL_REBUILT_SEED'),
               valid_kills=sum(1 for e in per.values() if e.get('valid') and e.get('kill') == 'PASS'),
               ob_pass=cnt('ob', 'PASS'), ob_fail=cnt('ob', 'FAIL'),
               maxBrow_same=cnt('maxBrow_same', True), kill_dict_same=cnt('kill_same', True),
               class_fail=sum(1 for e in per.values() if str(e.get('st', '')).startswith('FAIL')),
               skipped=cnt('st', 'SKIP'),
               min_margin=min([e['margin'] for e in per.values() if 'margin' in e] or [float('nan')]),
               disj_d1_bad=len(djr['d1']['bad']), disj_d2_bad=len(djr['d2']['bad']))
    if not djr['d1']['match']:
        fails.append('d1 disjointness differs from the record (re-run pairs %d bad %d, record pairs %s bad %d)'
                     % (djr['d1']['pairs'], len(djr['d1']['bad']), (rec.get('disj_d1') or {}).get('pairs'), len(pairset(rec.get('disj_d1')))))
    if not djr['d2']['match']:
        fails.append('d2 outer-box test differs from the record (re-run pairs %d bad %d, record pairs %s bad %d)'
                     % (djr['d2']['pairs'], len(djr['d2']['bad']), (rec.get('disj_d2') or {}).get('pairs'), len(pairset(rec.get('disj_d2')))))
    if strict and (djr['d1']['bad'] or djr['d2']['bad']):
        fails.append('strict: unseparated tube pairs (d1 %d, d2 %d)' % (len(djr['d1']['bad']), len(djr['d2']['bad'])))
    if tot['class_fail']:
        fails.append('%d classes fail' % tot['class_fail'])
    status = 'FAIL' if fails else ('PARTIAL' if (only is not None and not sample) else 'PASS')
    mc = [(e['smargin'], e['margin']) for e in per.values() if 'margin' in e and e.get('smargin', float('-inf')) > float('-inf')]
    mstat = dict(n=len(mc), no_estimate=sum(1 for e in per.values() if e.get('smargin') == float('-inf')),
                 max_abs=max([abs(s - m) for s, m in mc] or [float('nan')]), above=sum(1 for s, m in mc if s > m),
                 max_above=max([s - m for s, m in mc] or [float('nan')]),
                 miss=sum(1 for s, m in mc if m < SAMPLE_MARGIN <= s), extra=sum(1 for s, m in mc if s < SAMPLE_MARGIN <= m))
    cpu = time.process_time() - C0

    print('RECORD %s PRODDISC_v1 box %s root %s disc %s ext %s r %.6g acq %s classes %d claimed ok %d (d%d %d, d%d %d)%s'
          % (path, rec['box']['id'], rec.get('root'), rec.get('disc'), rec.get('ext'), rec['r'], rec['acq'], n,
             tot['claimed_ok'], d1, tot['ok_d1'], d2, tot['ok_d2'], ' mode sample' if sample else ''), flush=True)
    if smp:
        print('SAMPLE ok %d | stored margin < %.2f: %d %s | 1 in %d of the other %d: %d %s | checked %d | seed sha256(%s) %s'
              % (smp['ok'], SAMPLE_MARGIN, len(smp['low']), smp['low'], SAMPLE_RATE, smp['ok'] - len(smp['low']),
                 len(smp['rand']), smp['rand'], len(smp['low']) + len(smp['rand']), os.path.basename(path), smp['seed16']), flush=True)
    for ci in sorted(per):
        e = per[ci]
        if quiet and not str(e.get('st', '')).startswith('FAIL'):
            continue
        if sample and e.get('st') in ('SKIP', 'NOT_CLAIMED'):
            continue
        if not e['ok'] and e.get('st') == 'NOT_CLAIMED':
            line = 'CLS %03d L%03d d%s %-8s not claimed (ok = false)' % (ci, e['label'], e['d'], ''.join(e['chart']) or '-')
        else:
            line = ('CLS %03d L%03d d%s %-8s %-17s tube %s%s%s%s | kill %s %s%s%s | ob %s'
                    % (ci, e['label'] if e['label'] is not None else -1, e['d'], ''.join(e['chart']) or '-', e.get('st'),
                       e.get('tube', '-'), (' m %+.3e' % e['margin']) if 'margin' in e else '',
                       (' s %+.3e' % e['smargin']) if 'smargin' in e else '',
                       (' B %.4f%s' % (e['maxBrow'], '=' if e.get('maxBrow_same') else '~')) if 'maxBrow' in e else '',
                       e.get('kill', '-'), e.get('claimed', ''), (' valid %s' % e['valid']) if e.get('valid') else '',
                       ('=' if e.get('kill_same') else ('~' if 'kill_same' in e else '')), e.get('ob', '-')))
            why = '; '.join(v for v in (e.get('why'), e.get('tube_why'), e.get('kill_why')) if v)
            if why:
                line += ' | ' + why
        print(line, flush=True)
    if mstat['n']:
        print('MARGIN stored (7/27 - maxBrow) vs exact on %d classes: max |diff| %.4f, stored above exact on %d (max %+.2e), '
              'exact < %.2f <= stored %d, stored < %.2f <= exact %d, no estimate (its 1) %d'
              % (mstat['n'], mstat['max_abs'], mstat['above'], mstat['max_above'], SAMPLE_MARGIN, mstat['miss'],
                 SAMPLE_MARGIN, mstat['extra'], mstat['no_estimate']), flush=True)
    for k in ('d1', 'd2'):
        print('DISJ_%s %s pairs %d bad %d (record pairs %s bad %d)%s'
              % (k.upper(), 'MATCH' if djr[k]['match'] else 'DIFF', djr[k]['pairs'], len(djr[k]['bad']),
                 (rec.get('disj_' + k) or {}).get('pairs'), len(pairset(rec.get('disj_' + k))),
                 (' bad %s' % djr[k]['bad'][:12]) if djr[k]['bad'] else ''), flush=True)
    print('TOTALS tubes %d: PASS %d FAIL %d FAIL_REBUILT_Y %d | kill claims %d: PASS %d FAIL %d FAIL_REBUILT_SEED %d, valid 1/3/4 %d '
          '| ob PASS %d FAIL %d | maxBrow equal %d, kill dict equal %d | min margin %.3e | skipped %d'
          % (tot['claimed_ok'], tot['tube_pass'], tot['tube_fail'], tot['tube_fail_rebuilt_y'], tot['kill_claims'],
             tot['kill_pass'], tot['kill_fail'], tot['kill_fail_rebuilt_seed'], tot['valid_kills'], tot['ob_pass'],
             tot['ob_fail'], tot['maxBrow_same'], tot['kill_dict_same'], tot['min_margin'], tot['skipped']), flush=True)
    print('CPU %.1f s (%s) | record cpu %.1f s | engine %s'
          % (cpu, ', '.join('%s %.1f' % kv for kv in tm.items()), rec.get('cpu', float('nan')), engine()), flush=True)
    for w in warns:
        print('WARN %s' % w, flush=True)
    print('VERIFY_%s %s%s' % (status, path, (' | ' + ' | '.join(fails)) if fails else ''), flush=True)
    return dict(path=path, format='PRODDISC_v1', status=status, fails=fails, warns=warns, totals=tot, disj=djr,
                cpu=cpu, cpu_phase=tm, record_cpu=rec.get('cpu'), sample=smp, margin_stats=mstat,
                classes=[per[ci] for ci in sorted(per)])

# ------------------------------------------------------------------ arcpilot_disc_v4 outputs (no centre models)
def verify_arcpilot(path, rec):
    C0 = time.process_time()
    s = rec.get('summary') or {}
    d1l, d2l = rec.get('d1') or [], rec.get('d2') or []
    boxes = {int(k): (v[0], v[1]) for k, v in (rec.get('boxes') or {}).items()}
    b1 = {x['cls']: boxes[x['cls']] for x in d1l if x.get('ok') and x['cls'] in boxes}
    b2 = {x['cls']: boxes[x['cls']] for x in d2l if x.get('ok') and x['cls'] in boxes}
    dj2 = D.cross_disjoint(b2, b1)
    st = s.get('disj_d2_vs_d1') or {}
    match = (dj2['pairs'] == st.get('pairs') and len(dj2['bad']) == st.get('bad')
             and [list(p) for p in dj2['bad'][:20]] == [list(p) for p in (st.get('bad_list') or [])])
    final = {x['cls']: x for x in d1l}
    final.update({x['cls']: x for x in d2l})
    ok = [x for x in final.values() if x.get('ok')]
    kc = sum(1 for x in ok if (x.get('kill') or {}).get('passing'))
    cpu = time.process_time() - C0
    print('RECORD %s arcpilot_disc_v4 output ac %s r %s classes %d claimed ok %d kill claims %d (no centre models stored)'
          % (path, s.get('ac'), s.get('r'), len(final), len(ok), kc), flush=True)
    print('DISJ_D2_BOXES %s pairs %d bad %d (record pairs %s bad %s; stored boxes, not recomputable)'
          % ('MATCH' if match else 'DIFF', dj2['pairs'], len(dj2['bad']), st.get('pairs'), st.get('bad')), flush=True)
    print('CPU %.1f s | engine %s' % (cpu, engine()), flush=True)
    print('VERIFY_UNVERIFIABLE %s | reason no_centre_models (Krawczyk, kill re-run and the frozen d1 rule need cenD)' % path, flush=True)
    return dict(path=path, format='arcpilot_disc_v4', status='UNVERIFIABLE', reason='no_centre_models',
                disj_d2_boxes=dict(pairs=dj2['pairs'], bad=[list(p) for p in dj2['bad']], match=match), cpu=cpu,
                claimed_ok=len(ok), kill_claims=kc)

def cmd_verify(a):
    if a.sample and a.classes:
        sys.exit('--sample and --classes exclude each other')
    gate(a.gate)
    only = None if not a.classes else set(int(v) for v in a.classes.split(','))
    eb = engine_check()
    print('PRODREC_VERIFY_v1 sha16 %s mode %s engine %s pins %s' % (SELF, 'sample' if a.sample else 'full', engine(),
                                                                   'OK' if not eb else 'MISMATCH'), flush=True)
    out = []
    for path in a.records:
        if eb:
            print('VERIFY_FAIL %s | engine pins: %s' % (path, '; '.join(eb)), flush=True)
            out.append(dict(path=path, status='FAIL', fails=['engine pins: ' + '; '.join(eb)]))
            continue
        try:
            rec = load(path)
        except Exception as ex:
            print('VERIFY_FAIL %s | unreadable: %r' % (path, ex), flush=True)
            out.append(dict(path=path, status='FAIL', fails=['unreadable: %r' % ex]))
            continue
        if rec.get('format') == 'PRODDISC_v1':
            out.append(verify_proddisc(path, rec, only=only, strict=a.strict, quiet=a.quiet, sample=a.sample))
        elif 'summary' in rec and 'd1' in rec:
            out.append(verify_arcpilot(path, rec))
        else:
            print('VERIFY_FAIL %s | unknown format %r' % (path, rec.get('format')), flush=True)
            out.append(dict(path=path, status='FAIL', fails=['unknown format']))
    sts = [o['status'] for o in out]
    code = 1 if 'FAIL' in sts else (2 if 'UNVERIFIABLE' in sts else (3 if 'PARTIAL' in sts else 0))
    os.makedirs(OUTDIR, exist_ok=True)
    op = a.out or os.path.join(OUTDIR, 'verify_%s_%d.json' % (time.strftime('%Y%m%dT%H%M%S'), os.getpid()))
    with open(op, 'w') as f:
        json.dump(dict(tool='prodrec_verify_v1', sha16=SELF, engine=engine(), pins=PINS, records=out, exit=code), f, default=str)
    print('VERIFY_SUMMARY records %d PASS %d FAIL %d UNVERIFIABLE %d PARTIAL %d exit %d json %s'
          % (len(sts), sts.count('PASS'), sts.count('FAIL'), sts.count('UNVERIFIABLE'), sts.count('PARTIAL'), code, op), flush=True)
    return code

# ------------------------------------------------------------------ mutation tests (copies under prod_verify/mut/)
def refresh_ob(rec, ci):
    x = rec['results'][ci]
    setup_deg(rec, int(x['d']))
    x['ob'] = D.outer_boxes({'cenD': [(dec_int(a), dec_int(b)) for a, b in x['cenZ']], 'rad': [int(v) for v in x['rad']]})

def cmd_mutate(a):
    dst = os.path.abspath(a.out)
    if not dst.startswith(os.path.join(OUTDIR, 'mut') + os.sep):
        sys.exit('mutate writes only under %s/mut/' % OUTDIR)
    rec = load(a.record)
    res, d1 = rec['results'], int(rec['layout']['d1'])
    okd1 = [x['cls'] for x in res if x.get('ok') and x.get('d') == d1]
    ci = a.cls
    if a.kind == 'none':
        note = 'unchanged copy'
    elif a.kind == 'cenz':
        ci = okd1[0] if ci is None else ci
        x = res[ci]
        delta = 4 * int(x['rad'][0])
        x['cenZ'][0][0] = enc_int(dec_int(x['cenZ'][0][0]) + delta)
        refresh_ob(rec, ci)
        note = 'class %d: constant coefficient of Re x + %d units (4 rad_x), ob refreshed' % (ci, delta)
    elif a.kind == 'rad':
        ci = okd1[0] if ci is None else ci
        x = res[ci]
        old = int(x['rad'][0])
        x['rad'][0] = old // 4
        refresh_ob(rec, ci)
        note = 'class %d: rad_x %d -> %d, ob refreshed' % (ci, old, old // 4)
    elif a.kind == 'kill':
        if ci is None:
            ci = next(x['cls'] for x in res if x.get('ok') and (x.get('kill') or {}).get('passing')
                      and 1 not in x['kill']['passing'])
        x = res[ci]
        t = next(t for t in (1, 4, 3) if t not in x['kill']['passing'])
        old = list(x['kill']['passing'])
        x['kill']['passing'] = [t] + old
        x['kill']['kill'] = t
        note = 'class %d: kill passing %s -> %s' % (ci, old, x['kill']['passing'])
    elif a.kind == 'failok':
        if ci is None:
            ci = next(x['cls'] for x in res if not x.get('ok') and x.get('reason') == 'krawczyk')
        x = res[ci]
        d = int(x['d'])
        donor = next(y for y in res if y.get('ok') and int(y['d']) == d)
        setup_deg(rec, d)
        ly = P.G['ly']
        z0 = [complex(*v) for v in rec['classes'][ci]['z0']]
        x.update(ok=True, reason=None, rad=[int(v) for v in donor['rad']], kill={},
                 cenZ=[[enc_int(ly.pack({(0, 0, 0): int(round(z.real * ly.ONE))})),
                        enc_int(ly.pack({(0, 0, 0): int(round(z.imag * ly.ONE))}))] for z in z0])
        refresh_ob(rec, ci)
        note = 'class %d (failed krawczyk at d%d) marked ok with the constant centre z0 and the radii of class %d' % (ci, d, donor['cls'])
    elif a.kind in ('overlap', 'overlap_partner'):
        if ci is None or a.cls2 is None:
            ci, cj = next((i, j) for i in okd1 for j in okd1 if i < j and res[i]['chart'] == res[j]['chart'])
        else:
            cj = a.cls2
        xi, xj = res[ci], res[cj]
        if a.kind == 'overlap':
            xi['cenZ'] = copy.deepcopy(xj['cenZ'])
        else:
            xi['cenZ'] = copy.deepcopy(xj['cenZ'][:2]) + [[enc_int(-dec_int(u)), enc_int(-dec_int(v))] for u, v in xj['cenZ'][2:]]
        xi['rad'] = list(xj['rad'])
        xi['kill'] = copy.deepcopy(xj['kill'])
        refresh_ob(rec, ci)
        note = 'class %d takes the %stube of class %d (radii, kill claim), ob refreshed' % (
            ci, 'h-sign image of the ' if a.kind == 'overlap_partner' else '', cj)
    else:
        sys.exit('unknown kind %s' % a.kind)
    rec['mutation'] = dict(kind=a.kind, source=os.path.abspath(a.record), note=note)
    os.makedirs(os.path.dirname(dst), exist_ok=True)
    with gzip.open(dst, 'wt') as f:
        json.dump(rec, f, default=str)
    print('MUTATED %s %s -> %s: %s' % (a.kind, a.record, dst, note), flush=True)
    return 0

def main():
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest='cmd', required=True)
    v = sub.add_parser('verify')
    v.add_argument('records', nargs='+')
    v.add_argument('--out', default='')
    v.add_argument('--classes', default='', help='restrict tube and kill checks to these class indices (VERIFY_PARTIAL)')
    v.add_argument('--sample', action='store_true', help='standing record check: tube and kill re-checks on the sampled classes only')
    v.add_argument('--strict', action='store_true', help='also fail on unseparated pairs that the record lists')
    v.add_argument('--gate', type=float, default=0, help='wait until load5 <= GATE before starting')
    v.add_argument('--quiet', action='store_true', help='print only failing class lines')
    m = sub.add_parser('mutate')
    m.add_argument('kind')
    m.add_argument('record')
    m.add_argument('out')
    m.add_argument('--cls', type=int, default=None)
    m.add_argument('--cls2', type=int, default=None)
    a = ap.parse_args()
    sys.exit(cmd_verify(a) if a.cmd == 'verify' else cmd_mutate(a))

if __name__ == '__main__':
    main()
