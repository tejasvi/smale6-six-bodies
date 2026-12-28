#!/usr/bin/env python3
"""ts_r5study_v2.py:
Ebk 93, KG 86); stage 2 = the mixed tail (t3 OR t4 per leaf) on layout lay5 with the tail from slot 94.
Also prints the R4b F=8 hull centres for a cross-check of the atom identification (REF=1).
usage: ts_r5study_v2.py R5JSON POLYC.jsonl LINE SIGMA CJ E1 E2 E3 FLIST MAXEVALS SEARCHF [REF]"""
import json
import sys

import ts_pilot_v1 as TP  # noqa: E402
import ts_tails_lib_v1 as TL  # noqa: E402
import ts_r5study_v1 as RS  # noqa: E402

T = TP.T
SC = TP.SC
HM = TP.HM
R4B_JSON = HM.R3JSON
LAY4 = dict(HM.LAY)
LAY5 = dict(b1=50, b2=51, b3=52, b5=54, Y1=87, Y72=88, Y73=89, Y74=90, a2=2, KG=86, Ebk=93, t=8, nu=9, zeta=10)
NAMES = ['a2', 'b5', 'b1', 'b2', 'b3', 'Y1', 'Y72', 'Y73', 'Y74', 'Ebk', 'KG']
STAT = {'t3': 0, 't4': 0}
_check2 = TP.check2


def load_steps(js):
    d = json.load(open(js))
    assert d['N0'] == HM.N0
    out = []
    for i, s in enumerate(d['steps']):
        assert s['slot'] == HM.N0 + i
        if s['kind'] in ('ce', 'rcp'):
            out.append((s['kind'], s['x'], s['name']))
        else:
            raise ValueError(s['kind'])
    return out


def use_prog(js, lay, nt):
    HM.R3JSON = js
    HM._R3 = load_steps(js)
    HM.LAY = lay
    HM.NT = nt
    for fn in (TP.hv_tail2, TL.hv_tail3, TL.hv_tail4):
        fn.__defaults__ = (lay, nt)
    for fn in (TP.hv_fm2, TL.hv_fm3, TL.hv_fm4):
        fn.__defaults__ = (nt,)
    TL.TAIL2 = TP.hv_tail2


def check_mix(lits, cell_h, box, sg, s, zeta):
    for name, tl, fm in (('t3', TL.hv_tail3, TL.hv_fm3), ('t4', TL.hv_tail4, TL.hv_fm4)):
        TP.hv_tail2, TP.hv_fm2 = tl, fm
        ok, info = _check2(lits, cell_h, box, sg, s, zeta)
        if ok:
            STAT[name] += 1
            return True, None
    return False, 'fm'


def rng(a, h):
    d = T.linmag(a, h) + T.quadmag(a, h) + a[3]
    return a[0] - d, a[0] + d


def hull_of(D, F, ks, steps, slots):
    hull = {}
    fails = {}
    for cc, ch in RS.cells(D, F):
        env, X = RS.env1(D, cc, ch, ks)
        out, why = HM.run_prog(steps, HM.N0, env, X)
        if out is None:
            fails[str(why)] = fails.get(str(why), 0) + 1
            continue
        for sl in slots:
            for part in (0, 1):
                lo, hi = rng(out[sl][part], ch)
                key = (sl, part)
                if key not in hull:
                    hull[key] = [lo, hi]
                else:
                    hull[key][0] = min(hull[key][0], lo)
                    hull[key][1] = max(hull[key][1], hi)
    return hull, fails


def lits_of(hull, slots):
    pad = 1 << 20
    lits = {}
    rel = {}
    for sl in slots:
        parts = []
        for part in (0, 1):
            lo, hi = hull[(sl, part)]
            c = (lo + hi) // 2
            e = max(hi - c, c - lo) + pad
            parts.append((c, [0, 0], TP.qz(2), e))
        lits[sl] = (parts[0], parts[1])
        c0 = abs(parts[0][0]) + abs(parts[1][0])
        rel[sl] = (parts[0][3] + parts[1][3]) / max(1, c0)
    return lits, rel


def main():
    a = sys.argv[1:]
    r5js, path, line, sigma, cj = a[0], a[1], int(a[2]), int(a[3]), int(a[4])
    es = [int(x) for x in a[5:8]]
    flist = [int(x) for x in a[8].split(',')]
    maxe, sf = int(a[9]), int(a[10])
    ref = len(a) > 11 and a[11] == '1'
    ks = [2 ** (80 - e) for e in es]
    with open(path) as f:
        for i, ln in enumerate(f):
            if i == line:
                d = json.loads(ln)
                break
    D = TP.record(d, bool(sigma), bool(cj))
    s5 = [LAY5[n] for n in NAMES]
    s4 = [LAY4[n] for n in NAMES]
    if ref:
        use_prog(R4B_JSON, LAY4, 290)
        h4, f4 = hull_of(D, 8, ks, HM.r3_steps(), s4)
        l4, r4 = lits_of(h4, s4) if not f4 else (None, None)
    use_prog(r5js, LAY5, 94)
    steps = HM.r3_steps()
    print('R5 steps', len(steps), 'record', line, 'sigma', sigma, 'cj', cj, 'es', es, flush=True)
    keep = None
    for F in flist:
        h5, f5 = hull_of(D, F, ks, steps, s5)
        if f5:
            print('F', F, 'FAILS', f5, flush=True)
            continue
        l5, r5 = lits_of(h5, s5)
        print('F', F, 'pass; rel radii', {n: float('%.3g' % r5[LAYS]) for n, LAYS in zip(NAMES, s5)}, flush=True)
        if ref and l4 is not None and F == 8:
            for n, x5, x4 in zip(NAMES, s5, s4):
                c5 = complex(l5[x5][0][0], l5[x5][1][0]) / SC
                c4 = complex(l4[x4][0][0], l4[x4][1][0]) / SC
                print('  ref', n, 'R5 %.6g%+.6gi' % (c5.real, c5.imag), 'R4b %.6g%+.6gi' % (c4.real, c4.imag),
                      'rad R5 %.3g R4b %.3g' % (r5[x5], r4[x4]), flush=True)
        if F == sf:
            keep = l5
    if keep is None:
        print('no stage-2 search (SEARCHF not passed)')
        return
    TP.check2 = check_mix
    B2 = ([TP.TCH, TP.NCH], [TP.TCH, TP.NCH])
    tot = 0
    nfb = 0
    for zw in ('1', 'w', 'wb'):
        for sg in (1, -1):
            for s in (1, -1):
                zeta = HM.zeta_ball(zw)
                stats = dict(leaves=0, evals=0, fails=[], maxevals=maxe)
                tr = TP.search2(keep, [0, 0], B2, sg, s, zeta, stats)
                if tr is None:
                    nfb += 1
                    print('zeta', zw, 'sg', sg, 's', s, 'FAIL evals', stats['evals'], flush=True)
                else:
                    tot += HM.tree_size(tr)
                    print('zeta', zw, 'sg', sg, 's', s, 'OK leaves', HM.tree_size(tr), flush=True)
    print('SUMMARY R5 SEARCHF', sf, 'total leaves', tot, 'branch fails', nfb, 'variants', STAT)


if __name__ == '__main__':
    main()
