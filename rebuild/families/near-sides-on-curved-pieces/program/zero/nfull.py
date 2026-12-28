from near1 import *
KB = int(os.environ.get('KB', '13')); HB = Fr(1, 1 << KB); close0, cut0, half = G2['close'], G2['best_cut'], G2['half']; RT = 12.
def mine(P, m, side, kinds):
    try: pc = piece(P, G2['CUR'][0]); I = nIN(pc, m, side == 'B'); okI(I)
    except (G2['EN'].Fail,) + FAILS as e: return None, 'block %s' % e
    if not small(I): return None, 'small'
    w = ''
    if 'D' in kinds:
        d = tD(I)
        if d[0]: return d[0], ''
        w = 'D %.1f' % min(d[2], 9.)
        if d[2] > 3 and max(float(P[3]) * 16, float(P[4])) > .13: return None, w
    z0 = '0' if I['E'].l[2] == 0 else ''; x = pE(I, 'W')
    if x['ok']: return 'W' + z0, ''
    w += ' W ' + x['why'][:18]
    if 'E' in kinds:
        x = pE(I, 'X')
        if x['ok']: return 'E' + z0, ''
        w += ' E ' + x['why'][:14]
    return None, w
def close_ext(P, side, m):
    r = close0(P, side, m)
    if r[0]: return r
    if P[2] - P[5] <= -1:
        if P[5] > HB: return r
        k, w = mine(P, m, side, 'DW'); return (True, k, 0) if k else (False, 'low ' + w, 20.)
    if P[3] * 1024 > 1 or P[4] * 32 > 1 or P[5] * 32 > 1 + P[2]: return r
    k, w = mine(P, m, side, 'W'); return (True, k, 0) if k else (False, r[1] + ' ; ' + w) + tuple(r[2:])
GC = float(os.environ.get('GC', '8')); TRULE = int(os.environ.get('TRULE', '2')); TGT = [float(x) for x in os.environ.get('TGT', '.031,.042,.25').split(',')]; widths, GUARD, GUARDZ, DIRC = (G2[k] for k in ('widths', 'GUARD', 'GUARDZ', 'DIRC'))
def best2(P, op, side, par=()):

    r, w = widths(P), [float(x) for x in P[3:]]; axes = [a for a in range(3) if not GUARD or r[a] * (GUARD if a == 2 else GUARDZ) >= max(w[b] for b in range(3) if b != a)] or [0, 1, 2]
    if w[1] * GC < w[0]: axes = [a for a in axes if a != 1] or [0]
    if r[2] * GC < w[0] and r[2] * GC < w[1]: axes = [a for a in axes if a != 2] or [0]
    if TRULE == 1 and all(len(x) > 2 and x[2] >= 40 for x in par) and par: ax = max(range(3), key=lambda a: r[a] / TGT[a]); return (0, ax), ax, [(Q, [close_ext(Q, side, bool(m)) for m in op]) for Q in (half(P, ax, -1), half(P, ax, 1))]
    kids = {ax: [(Q, [close_ext(Q, side, bool(m)) for m in op]) for Q in (half(P, ax, -1), half(P, ax, 1))] for ax in axes}
    ncl = {a: sum(x[0] for _, c in k for x in c) for a, k in kids.items()}; tot = {a: sum(x[2] for _, c in k for x in c) for a, k in kids.items()}; mx = max(ncl.values()); cand = [a for a in axes if ncl[a] == mx]; dr = [x[3] for x in par if len(x) > 3 and x[3]] if DIRC else []
    if mx == 0 and TRULE == 2:
        if dr: ax = max(axes, key=lambda a: sum(v[a] for v in dr))
        else: d = G2['dsp'](P); ax = max(axes, key=lambda a: d[a]) if max(d) > 0 else max(axes, key=lambda a: r[a] / TGT[a])
    elif mx == 0 and TRULE == 0 and min(x[2] for k in kids.values() for _, c in k for x in c) >= 20: d = G2['dsp'](P); ax = max(axes, key=lambda a: d[a])
    elif mx == 0 and min(x[2] for k in kids.values() for _, c in k for x in c) >= 20: ax = max(range(3), key=lambda a: r[a] / TGT[a]) if TRULE else min(axes, key=lambda a: (tot[a], -a))
    elif dr and len(cand) > 1: ax = max(cand, key=lambda a: sum(v[a] for v in dr))
    else: ax = min(cand, key=lambda a: (tot[a], a))
    return (tot.get(ax, 0), ax), ax, (kids[ax] if ax in kids else [(Q, [close_ext(Q, side, bool(m)) for m in op]) for Q in (half(P, ax, -1), half(P, ax, 1))])
def cut_ext(P, op, side, par=()):
    if P[2] - P[5] <= -1 and P[5] > HB and any('theta^3' in str(x[1]) for x in par): return cut0(P, op, side, par)
    if P[2] - P[5] > -1 or P[5] > HB: return best2(P, op, side, par)
    ax = 0 if float(P[3]) * RT >= float(P[4]) else 1; return (0, ax), ax, [(Q, [close_ext(Q, side, bool(m)) for m in op]) for Q in (half(P, ax, -1), half(P, ax, 1))]
NEWR = os.environ.get('NEWR', '0') == '1'; WK = os.environ.get('WK', 'W'); S4 = int(os.environ.get('S4', '16')); LOWT = Fr(1, 1 << int(os.environ.get('LOWK', '20'))); LABW = ('label', 'own form', 'lower bound', 'theta^3')
def close_new(P, side, m):

    r = close0(P, side, m)
    if r[0] or P[3] * S4 > 1 or P[4] * S4 > 1: return r
    low = P[2] - P[5] <= -1
    if (P[5] * 4096 > 1) if low else (P[5] * 8 > 1 + P[2]): return r
    k, w = mine(P, m, side, ('D' if low else '') + WK); return (True, k, 0) if k else (False, r[1] + ' ; ' + w) + tuple(r[2:])
def cut_new(P, op, side, par=()):
    low = P[2] - P[5] <= -1; why = ' '.join(str(x[1]) for x in par); r = widths(P); go = lambda ax: ((0, ax), ax, [(Q, [close_new(Q, side, bool(m)) for m in op]) for Q in (half(P, ax, -1), half(P, ax, 1))])
    if any(z in why for z in LABW):
        q = [float(P[3]) * S4, float(P[4]) * S4, (0. if P[5] <= LOWT else 1.5) if low else float(P[5] * 8 / (1 + P[2]))]
        if max(q[0], q[1]) > 1: return go(0 if q[0] >= q[1] else 1)
        if q[2] > 1: return go(2)
        q = [float(P[3]) * 2048, float(P[4]) * 64, 0. if low else float(P[5] * 32 / (1 + P[2]))]; return go(max(range(3), key=lambda a: q[a]))
    d = G2['dsp'](P); return go(0 if (d[0] >= d[1] if max(d[0], d[1]) > 1e-9 and max(float(P[3]) / float(P[4]), float(P[4]) / float(P[3])) < 32 else float(P[3]) * 1.4 >= float(P[4])) else 1)
if NEWR: close_ext, cut_ext = close_new, cut_new
G2['close'], G2['best_cut'] = close_ext, cut_ext
if __name__ == '__main__':
    G2['_A'][:] = sys.argv[1:]
    if os.environ.get('ROOTP'):
        q = os.environ['ROOTP'].split(); rr = G2['roots']; rg = int(q[0])
        def one(): rr(); return [tuple(Fr(x) for x in q[1:])]
        G2['roots'] = one; w0 = G2['work_c']
    G2['main']()
