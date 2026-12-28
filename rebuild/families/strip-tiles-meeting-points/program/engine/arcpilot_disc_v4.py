import os
import sys
import json
import time
import argparse
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import arcpilot_lib as L
P = L.P
import ptm_ref_v1 as RR
import ptm_kill_v1 as KL
PAIRS = ('12', '13', '23')
from ptm_pp_gen_v1 import newton

H = {}
STATES = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'pilot', 'arcstates.npz')

def classes_at_point(ak):

    import adisc_r_v1 as AR
    S = np.load(STATES)
    i = int(np.argmin(np.abs(S['a'] - ak)))
    G = P.G
    m = (G['m1c'], G['m2c'], 1 - G['m1c'] - G['m2c'])
    A = AR.AF(m, np.arange(S['x'].shape[1]), None)
    st, ok1 = A.solve(complex(S['a'][i]), dict(x=S['x'][i].copy(), y=S['y'][i].copy(), g=S['g'][i].copy()))
    st = A.track(st, np.array([complex(S['a'][i]), ak]))
    st, ok2 = A.solve(ak, st)
    bc = [np.asarray(v, dtype=complex).reshape(1) for v in P.base(0.0, 0.0, T=(np.zeros(1), np.zeros(1), np.zeros(1)))]
    out = []
    for j in range(len(st['x'])):
        x, y = complex(st['x'][j]), complex(st['y'][j])
        h = {'12': complex(st['g'][0][j]), '13': complex(st['g'][1][j]), '23': complex(st['g'][2][j])}
        chart = tuple(k for k in ('12', '13', '23') if abs(1 / h[k]) < 0.5)
        z0 = [x, y] + [(1 / h[k] if k in chart else h[k]) for k in ('12', '13', '23')]
        z = [np.array([v]) for v in z0]
        z, err = newton(P.system_for(chart), z, bc, iters=8)
        out.append(dict(chart=chart, z0=[complex(v[0]) for v in z],
                        move=float(max(abs(complex(v[0]) - w) for v, w in zip(z, z0))), res=float(err)))
    return out, dict(t_near=float(S['t'][i]), d_near=float(abs(S['a'][i] - ak)), ok=bool(ok1 and ok2))

def job(ci):
    c = H['cls'][ci]
    t0 = time.time()
    r = H['r']
    out = dict(cls=ci, chart=list(c['chart']), d=H['d'])
    try:
        tr = P.track(c, [1.0], msteps=H.get('msteps', 21))
        zt, bad = tr.get(1.0, (None, True))
    except Exception as ex:
        zt, bad = None, True
        out['err'] = 'track exception %s' % ex
    if (zt is None or bad) and H.get('retrack'):
        out['retrack'] = True
        try:
            tr = P.track(c, [1.0], msteps=H['retrack'], iters=5)
            zt, bad = tr.get(1.0, (None, True))
        except Exception as ex:
            zt, bad = None, True
            out['err'] = 'retrack exception %s' % ex
    if zt is None or bad:
        out.update(ok=False, reason='track')
    else:
        try:
            res, fit = P.tube_for(c, zt, 1.0, P.G['pins_r'][r])
        except Exception as ex:
            res, fit = dict(ok=False, reason='exception %s' % ex), None
        if res.get('ok'):
            try:
                res['kill'] = P.kill_for(c, fit, res['rad'], P.G['pins_r'][r])
            except Exception as ex:
                res['kill'] = dict(kill=None, reason='exception %s' % ex)
        out.update(res)
    out['sec'] = time.time() - t0
    return out

def run_pool(idx, procs):
    if procs > 1 and len(idx) > 1:
        import multiprocessing as mpr
        with mpr.get_context('fork').Pool(min(procs, len(idx))) as pool:
            return pool.map(job, idx, chunksize=1)
    return [job(i) for i in idx]

MC = [L.M1C, L.M2C]

def outer_boxes(x):

    ly = P.G['ly']
    out = []
    for k, (a, b) in enumerate(x['cenD']):
        m, okm = RR.cm_mk(ly, a, b)
        r0, i0 = KL.dig0(ly, m[0]), KL.dig0(ly, m[1])
        Rr = max(KL.l1n(ly, m[0]) + KL.l1n(ly, m[1]) - abs(r0) - abs(i0), 0) + m[3]
        out.append([int(r0), int(i0), int(Rr), int(x['rad'][k]), bool(okm and m[2] < ly.HALF)])
    return out

def sep_boxes(ca, A, cb, B, partner):
    for k in range(5):
        if k >= 2 and ((PAIRS[k - 2] in ca) != (PAIRS[k - 2] in cb)):
            continue
        ra0, ia0, Ra, rada, oka = A[k]
        rb0, ib0, Rb, radb, okb = B[k]
        if not (oka and okb):
            continue
        if partner and k >= 2:
            dr, di = ra0 + rb0, ia0 + ib0
        else:
            dr, di = ra0 - rb0, ia0 - ib0
        if max(abs(dr), abs(di)) - Ra - Rb > rada + radb:
            return True
    return False

def cross_disjoint(mine, other):

    bad, n = [], 0
    for ci, (ca, A) in mine.items():
        for cj, (cb, B) in other.items():
            if ci == cj:
                continue
            n += 1
            if not (sep_boxes(ca, A, cb, B, False) and sep_boxes(ca, A, cb, B, True)):
                bad.append((ci, cj))
    return dict(pairs=n, bad=bad)

def setup(ac, r, d, hq):
    acr, aci = int(round(ac.real * 2 ** 30)), int(round(ac.imag * 2 ** 30))
    P.setup(MC[0], MC[1], hq, acr, aci, [r], d, d, 60, 184, max(16, 2 * d + 4))
    P.G.update(adapt=6, maxmove=0.2)

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--ac', required=True)
    ap.add_argument('--r', type=float, required=True)
    ap.add_argument('--h', type=float, default=0.005)
    ap.add_argument('--d1', type=int, default=6)
    ap.add_argument('--d2', type=int, default=8)
    ap.add_argument('--classes', default='')
    ap.add_argument('--nod2', default='', help='classes not rerun at d2 (END chart classes near a_PP)')
    ap.add_argument('--procs', type=int, default=12)
    ap.add_argument('--out', required=True)
    ap.add_argument('--cross', default='')
    ap.add_argument('--msteps', type=int, default=21)
    ap.add_argument('--retrack', type=int, default=0)
    ap.add_argument('--d2tail', type=float, default=0, help='rerun at d2 only krawczyk failures with max FFT tail below this')
    ap.add_argument('--m1c', type=int, default=L.M1C)
    ap.add_argument('--m2c', type=int, default=L.M2C)
    a = ap.parse_args()
    MC[0], MC[1] = a.m1c, a.m2c
    T0 = time.time()
    ac = complex(*[float(v) for v in a.ac.split(',')])
    hq = int(round(a.h * 2 ** 30))
    setup(ac, a.r, a.d1, hq)
    cls, info = classes_at_point(ac)
    H.update(cls=cls, r=a.r, d=a.d1, msteps=a.msteps, retrack=a.retrack)
    idx = list(range(len(cls))) if not a.classes else [int(v) for v in a.classes.split(',')]
    res1 = run_pool(idx, a.procs)
    sec1 = time.time() - T0

    okt = [dict(cls=x['cls'], ok=True, rad=x['rad'], cenD=x['cenD']) for x in res1 if x.get('ok')]
    dj = P.disjoint(okt, cls) if len(okt) > 1 else dict(pairs=0, bad=[])
    boxes = {x['cls']: (list(cls[x['cls']]['chart']), outer_boxes(x)) for x in res1 if x.get('ok')}
    nod2 = set(int(v) for v in a.nod2.split(',')) if a.nod2 else set()
    fail = [x['cls'] for x in res1 if not x.get('ok') and x['cls'] not in nod2
            and (a.d2tail <= 0 or (x.get('reason') == 'krawczyk' and max(x.get('tails') or [1]) < a.d2tail))]
    res2 = []
    if fail and a.d2 and a.d2 != a.d1:
        setup(ac, a.r, a.d2, hq)
        H.update(d=a.d2)
        res2 = run_pool(fail, a.procs)
        boxes2 = {x['cls']: (list(cls[x['cls']]['chart']), outer_boxes(x)) for x in res2 if x.get('ok')}
        dj2 = cross_disjoint(boxes2, boxes)
        boxes.update(boxes2)
    else:
        dj2 = dict(pairs=0, bad=[])
    if a.cross:
        oth = json.load(open(a.cross)).get('boxes', {})
        oth = {int(k): (v[0], v[1]) for k, v in oth.items()}
        djx = cross_disjoint(boxes, oth)
    else:
        djx = None
    final = {x['cls']: x for x in res1}
    for x in res2:
        final[x['cls']] = x
    npass = sum(1 for x in final.values() if x.get('ok'))
    kills = {}
    for x in final.values():
        if x.get('ok'):
            k = str((x.get('kill') or {}).get('kill'))
            kills[k] = kills.get(k, 0) + 1
    summ = dict(ac=[ac.real, ac.imag], r=a.r, h=a.h, m1c=a.m1c, m2c=a.m2c, d1=a.d1, d2=a.d2, n=len(final), pass_d1=sum(1 for x in res1 if x.get('ok')),
                pass_final=npass, fail_final=sorted(c for c, x in final.items() if not x.get('ok')), kills=kills,
                disj_d1=dict(pairs=dj['pairs'], bad=len(dj['bad']), bad_list=dj['bad'][:20]),
                disj_d2_vs_d1=dict(pairs=dj2['pairs'], bad=len(dj2['bad']), bad_list=dj2['bad'][:20]),
                disj_cross=None if djx is None else dict(file=a.cross, pairs=djx['pairs'], bad=len(djx['bad']), bad_list=djx['bad'][:20]),
                centre=info,
                max_move=max(c['move'] for c in cls), max_res=max(c['res'] for c in cls),
                sec_wall=time.time() - T0, sec_wall_d1=sec1, cpu_d1=sum(x.get('sec', 0) for x in res1),
                cpu_d2=sum(x.get('sec', 0) for x in res2))
    print('SUMMARY ' + json.dumps(summ), flush=True)
    for x in list(res1) + list(res2):
        x.pop('cenD', None)
    json.dump(dict(summary=summ, d1=res1, d2=res2, boxes={str(k): v for k, v in boxes.items()}, centre_classes=[dict(chart=c['chart'], move=c['move'], res=c['res'])
                                                                  for c in cls]), open(a.out, 'w'), default=str)

if __name__ == '__main__':
    main()
