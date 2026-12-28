#!/usr/bin/env python3

import sys, os, json, importlib.util, multiprocessing as mpr
from fractions import Fraction as Fr

HERE = __import__('os').path.dirname(__import__('os').path.abspath(__file__))
spec = importlib.util.spec_from_file_location('c1', HERE + '/b4_cert_v2.py')
c1 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(c1)
SC = c1.SC
CLS = ['11', '1w', 'w1', 'ww', 'ww2']

def mu(A, B, c):
    return [A[t] + c * (B[t] - A[t]) for t in range(3)]

def box_of(A, B, c1_, c2_):
    m1, m2 = mu(A, B, c1_), mu(A, B, c2_)
    p, h = [], []
    for t in range(3):
        lo, hi = min(m1[t], m2[t]), max(m1[t], m2[t])
        mid = (lo + hi) / 2
        pt = round(mid * SC)
        ht = -((-(hi - lo) * SC / 2).__floor__()) + 2
        p.append(int(pt))
        h.append(int(ht))
    return p, h

def try_interval(args):
    A, B, c1_, c2_ = args
    p, h = box_of(A, B, c1_, c2_)
    pc = p + [c1.S3C]
    hh = h + [c1.S3H]
    res = {'c1': str(c1_), 'c2': str(c2_), 'p': p, 'h': h, 'ok': True, 'classes': {}}
    Dsall = {}
    for c in CLS:
        try:
            info, Ds = c1.build_class(c, pc, hh)
        except Exception as ex:
            info, Ds = {'ok': False, 'msg': ['exception %r' % (ex,)], 'nsol': -1, 'recs': []}, []
        res['classes'][c] = {'ok': info['ok'], 'nsol': info['nsol'], 'msg': info['msg'][:3],
                             'recs': [{k_: r[k_] for k_ in ('gn', 'garg', 'emin', 'real', 'kill', 'kmargin')} for r in info['recs']]}
        Dsall[c] = Ds
        if not info['ok']:
            res['ok'] = False
            break
    return res, (Dsall if res['ok'] else None)

def lean_rat(x):
    x = Fr(x)
    if x.denominator == 1:
        return '(%d : ℝ)' % x.numerator
    return '((%d : ℝ) / %d)' % (x.numerator, x.denominator)

def write_class_modules(leg, k, p, h, Dsall, leandir):
    pc = p + [c1.S3C]
    hh = h + [c1.S3H]
    for c in CLS:
        mod = 'P1CN.B4.SG.%s.B%d_%s' % (leg, k, c)
        with open(os.path.join(leandir, 'B%d_%s.lean' % (k, c)), 'w') as f:
            f.write(c1.lean_class(mod, c, pc, hh, Dsall[c]))

def assembly(leg, A, B, pieces, leandir):

    L = ['import P1CN.B4.SegCover']
    for (a, b, bl) in pieces:
        for (k, cc1, cc2, p, h) in bl:
            for c in CLS:
                L.append('import P1CN.B4.SG.%s.B%d_%s' % (leg, k, c))
    L += ['', 'set_option autoImplicit false', 'set_option maxHeartbeats 4000000', '',
          '/-! # P1CN.B4.SG.%s.All (b4_seg_v1): lane B4 on the leg mu c = A + c (B - A), A = %s, B = %s. -/' %
          (leg, [str(x) for x in A], [str(x) for x in B]), '', 'namespace P1CN.B4.SG.%s' % leg, '',
          'open P1CN.B4 P1CN.B4.Cert L8B.F1.Iv', '',
          'noncomputable def ρA : Fin 3 → ℝ := ![%s]' % ', '.join(lean_rat(x) for x in A),
          'noncomputable def ρB : Fin 3 → ℝ := ![%s]' % ', '.join(lean_rat(x) for x in B), '']
    for (a, b, bl) in pieces:
        for (k, cc1, cc2, p, h) in bl:
            P = '[%d, %d, %d, S3C]' % tuple(p)
            H = '[%d, %d, %d, S3H]' % tuple(h)
            pf = 'fun t => (((%s : List Int).getD t 0 : Int) : ℝ) / ((SC : Int) : ℝ)' % P
            hf = 'fun t => (((%s : List Int).getD t 0 : Int) : ℝ) / ((SC : Int) : ℝ)' % H
            L.append('theorem five_b%d (c : ℝ) (h1 : %s ≤ c) (h2 : c ≤ %s) : Five (fun t => ρA t + c * (ρB t - ρA t)) := by' %
                     (k, lean_rat(cc1), lean_rat(cc2)))
            L.append('  have hb := seg_in_box ρA ρB (%s) (%s) %s %s' % (pf, hf, lean_rat(cc1), lean_rat(cc2)))
            L.append('    (by intro t; fin_cases t <;> norm_num [ρA, ρB, S3C, S3H, SC, abs_le])')
            L.append('    (by intro t; fin_cases t <;> norm_num [ρA, ρB, S3C, S3H, SC, abs_le]) c h1 h2')
            L.append('  have hp := pos_of_box _ (%s) (%s) hb (by intro t; fin_cases t <;> norm_num [S3C, S3H, SC])' % (pf, hf))
            names = ' '.join('B%d_%s.recs' % (k, c) for c in CLS)
            oks = ' '.join('B%d_%s.ok (by decide)' % (k, c) for c in CLS)
            L.append('  exact five_of_certs %d %d %d %d %d %d %s %s _ hp hb' % (p[0], p[1], p[2], h[0], h[1], h[2], names, oks))
            L.append('')
    for i, (a, b, bl) in enumerate(pieces):
        L.append('theorem five_seg%d : ∀ c ∈ Set.Icc %s %s, Five (fun t => ρA t + c * (ρB t - ρA t)) := by' % (i, lean_rat(a), lean_rat(b)))
        L.append('  intro c hc')
        for j, (k, cc1, cc2, p, h) in enumerate(bl):
            lo = 'hc.1' if j == 0 else '(by linarith)'
            if j < len(bl) - 1:
                L.append('  by_cases hk%d : c ≤ %s' % (j, lean_rat(cc2)))
                L.append('  · exact five_b%d c %s hk%d' % (k, lo, j))
                L.append('  push Not at hk%d' % j)
            else:
                L.append('  exact five_b%d c %s hc.2' % (k, lo))
        L.append('')
        L.append('theorem pos_seg%d : ∀ c ∈ Set.Icc %s %s, ∀ t, 0 < ρA t + c * (ρB t - ρA t) := by' % (i, lean_rat(a), lean_rat(b)))
        L.append('  intro c hc t')
        L.append('  have h0 : ∀ t, 0 < ρA t := by intro t; fin_cases t <;> norm_num [ρA]')
        L.append('  have h1 : ∀ t, 0 < ρB t := by intro t; fin_cases t <;> norm_num [ρB]')
        L.append('  have ha := h0 t')
        L.append('  have hb := h1 t')
        L.append('  have hc0 : 0 ≤ c := le_trans (by norm_num) hc.1')
        L.append('  have hc1 : c ≤ 1 := le_trans hc.2 (by norm_num)')
        L.append('  nlinarith [mul_nonneg hc0 hb.le, mul_nonneg (sub_nonneg.2 hc1) ha.le]')
        L.append('')
        L.append('/-- **B4 on the leg, piece %d**: the starF zeros with `|d_j| <= 16 |d_i|` have bounded `d` for `c ∈ [%s, %s]` -/' %
                 (i, a, b))
        L.append('theorem leg_bounded%d : ∃ R : ℝ, ∀ c ∈ Set.Icc %s %s, ∀ u : Fin 10 → ℂ,' % (i, lean_rat(a), lean_rat(b)))
        L.append('    L8B.Persist.IsZero (NKTube.SF.starF ρA ρB) (c : ℂ) u → (∀ i j : Fin 4, ‖dv u j‖ ≤ 16 * ‖dv u i‖) →')
        L.append('      ∀ i : Fin 4, ‖dv u i‖ ≤ R :=')
        L.append('  bounded_starF ρA ρB _ _ pos_seg%d five_seg%d' % (i, i))
        L.append('')
    L.append('end P1CN.B4.SG.%s' % leg)
    L.append('')
    for i in range(len(pieces)):
        L.append('#print axioms P1CN.B4.SG.%s.leg_bounded%d' % (leg, i))
    with open(os.path.join(leandir, 'All.lean'), 'w') as f:
        f.write('\n'.join(L) + '\n')

def main():
    leg = sys.argv[1]
    A = [Fr(x) for x in sys.argv[2].split(',')]
    B = [Fr(x) for x in sys.argv[3].split(',')]
    ivs = [tuple(Fr(y) for y in x.split(':')) for x in sys.argv[4].split(';')]
    N0 = int(sys.argv[5])
    MINW = Fr(sys.argv[6])
    NPROC = int(sys.argv[7])
    leandir = 'elsewhere/lean/P1CN/B4/SG/%s' % leg
    os.makedirs(leandir, exist_ok=True)
    pending = []
    for (a, b) in ivs:
        for i in range(N0):
            pending.append((a + (b - a) * i / N0, a + (b - a) * (i + 1) / N0))
    accepted, windows = {}, []
    ctx = mpr.get_context('fork')
    rnd = 0
    with ctx.Pool(NPROC) as pool:
        while pending:
            rnd += 1
            out = pool.map(try_interval, [(A, B, x, y) for (x, y) in pending], chunksize=1)
            nxt = []
            for (x, y), (res, Dsall) in zip(pending, out):
                if res['ok']:
                    accepted[(x, y)] = (res, Dsall)
                elif y - x > MINW:
                    mid = (x + y) / 2
                    nxt += [(x, mid), (mid, y)]
                else:
                    windows.append((x, y, res))
            print('round %d: tried %d, accepted %d (total %d), split %d, windows %d' %
                  (rnd, len(pending), sum(1 for r, _ in out if r['ok']), len(accepted), len(nxt) // 2, len(windows)), flush=True)
            pending = nxt

    keys = sorted(accepted)
    pieces = []
    k = 0
    for (a, b) in ivs:
        run = []
        cur = a
        for (x, y) in keys:
            if x < a or y > b:
                continue
            if x != cur:
                if run:
                    pieces.append((run[0][1], run[-1][2], run))
                run = []
            p, h = accepted[(x, y)][0]['p'], accepted[(x, y)][0]['h']
            run.append((k, x, y, p, h))
            write_class_modules(leg, k, p, h, accepted[(x, y)][1], leandir)
            k += 1
            cur = y
        if run:
            pieces.append((run[0][1], run[-1][2], run))
    assembly(leg, A, B, pieces, leandir)
    cover = {'leg': leg, 'A': [str(x) for x in A], 'B': [str(x) for x in B], 'intervals': [[str(a), str(b)] for a, b in ivs],
             'pieces': [[str(a), str(b), [[kk, str(x), str(y), p, h] for (kk, x, y, p, h) in bl]] for (a, b, bl) in pieces],
             'windows': [[str(x), str(y), r['classes']] for (x, y, r) in windows],
             'boxes': [[str(x), str(y), accepted[(x, y)][0]] for (x, y) in keys]}
    with open(os.path.join(leandir, 'cover_%s.json' % leg), 'w') as f:
        json.dump(cover, f, indent=1)
    print('pieces:', [(str(a), str(b), len(bl)) for (a, b, bl) in pieces], flush=True)
    print('windows:', [(str(x), str(y)) for (x, y, r) in windows], flush=True)

if __name__ == '__main__':
    main()
