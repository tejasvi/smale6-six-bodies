#!/usr/bin/env python3
""
import json
import math
import statistics
import sys
import time

sys.path.insert(0, '@KIT@/kb/src/s26/py')
import mpmath as mp  # noqa: E402
import pilot_exact_v5 as X5  # noqa: E402

P = X5.P
PINS = json.load(open(P + 'py/pintail_v3m.json'))  # kk / kc chooser on the mirror steps
PINT = json.load(open(P + 'py/pintail_v3m.json'))
DBSLOT = PINT['last'] + 1
assert DBSLOT == 534, DBSLOT
DBSTEP = {'slot': DBSLOT, 'kind': 'ce', 'name': 'DB', 'x': ['mul', ['var', 54], ['conj', ['var', 50]]]}
_k3, _m3 = X5.KC.compile_prog(X5.TZJ['steps'] + PINT['steps'] + [DBSTEP], 94)
PROG3S = [tuple(x) for x in _k3]
R3S = [_m3[i] for i in range(max(_m3) + 1)]
K, O, C, F = X5.K, X5.O, X5.C, X5.F


def sigma_of(cs):
    return 1 if (cs['zeta'] == 'w') == (cs['alpha'] > 0) else -1


def choose_kk_kc_s(ref, ex, km_of_kk):
    def inputs(kk, km, c):
        return {2: ref[2], 8: ref[8], 9: ref[15], 10: mp.mpc(c), 11: ref[20], 12: mp.mpf(2) ** km,
                54: ref[54] * mp.mpf(2) ** ex[54], 86: ref[86] * mp.mpf(2) ** (ex[86] + kk),
                91: ref[91] * mp.mpf(2) ** ex[91], 92: ref[94] * mp.mpf(2) ** ex[94]}
    Rv = X5.EL.run_pt(PINS['steps'], inputs(0, 0, 1))
    lb = [float(mp.log(abs(Rv[cs['bs']]), 2)) for cs in PINS['cases'] if abs(Rv[cs['bs']]) > 0]
    kk = -int(round(statistics.median(lb))) if lb else 0
    km = km_of_kk(kk)
    Rv = X5.EL.run_pt(PINS['steps'], inputs(kk, km, 1))
    mu = mp.mpf(2) ** km
    u = Rv[PINS['names']['r']].real
    s7 = abs(Rv[PINS['names']['s7']])
    lo, hi = [], []
    for cs in PINS['cases']:
        sg = sigma_of(cs)
        N = Rv[cs['D']].imag / 4
        izs = Rv[cs['Zs']].imag
        if -sg * N > 0:
            cmin = (s7 * (1 + u) ** 3 * izs ** 4 / mu) ** (mp.mpf(1) / 3)
            lo.append(float(mp.log(4 * cmin, 2)) if cmin > 0 else -200.0)
            hi.append(float(mp.log(-sg * N / 4, 2)))
    if not lo:
        return kk, km, 0, None
    a, b = max(lo), min(hi)
    if a <= math.floor(b) - 1:
        kc = int(math.floor(b)) - 1  # near the TOP of the window: largest mu c^3 margin, c still below |N| / 4 (TM noise safe)
    elif a <= b:
        kc = int(round((a + b) / 2))
    else:
        best = None
        for k in range(int(math.floor(min(min(lo), min(hi)))) - 2, int(math.ceil(max(max(lo), max(hi)))) + 3):
            n = sum(1 for x, y in zip(lo, hi) if x <= k <= y)
            if best is None or n > best[0]:
                best = (n, k)
        kc = best[1] if best is not None else int(math.floor(max(hi))) - 1
    return kk, km, kc, (round(a, 2), round(b, 2))


def verdicts_s(hullf):
    def atom(a):
        cr, rr, ci, ri = hullf(a // 4)
        kind = a % 4
        c, rad = (cr, rr) if kind < 2 else (ci, ri)
        return c - rad > 0 if kind in (0, 2) else c + rad < 0
    pin = {}
    for ci_, cs in enumerate(PINT['cases']):
        cl = [all(atom(a) for a in c) for c in PINT['atoms'][ci_]]
        pin[cs['label']] = ''.join(ch for ch, ok in zip(('+', '+', '+', 'n', 't', 'c'), cl) if ok) or '-'
    tz = {li: any(all(atom(a) for a in cl) for cl in X5.TZJ['atoms'][li]) for li in X5.TZ_EPSM}
    dead = atom(4 * DBSLOT + 2) or atom(4 * DBSLOT + 3)
    return tz, pin, dead


def run_box_t(rec, lift, suffixes=(), kc=None, verbose=True):
    t0 = time.process_time()
    chart = rec.get('chart', 'factored_mix1').split('_')[0]
    pc, h = [int(v) for v in rec['box']['pc']], [int(v) for v in rec['box']['h']]
    x0 = [tuple(int(u) for u in v) for v in rec['seed']['x0']]
    y0 = [[tuple(int(u) for u in w) for w in row] for row in rec['seed']['Y0']]
    rR, rI = [int(v) for v in rec['radii']['rR']], [int(v) for v in rec['radii']['rI']]
    rprog, rout = X5.rows(chart)
    X, Y = C.newton(X5.Ks, 3, 6, 8, 4, pc, h, x0, y0, rprog, rout)
    env = X5.E.envMof(X5.Ks[12], X5.Ks[7], 6, pc, h, rR, rI, X5.E.xR(X5.Ks[12], X5.Ks[8], X))
    envp = [mp.mpf(pc[0]) / 2 ** 64, mp.mpf(pc[1]) / 2 ** 64, mp.mpf(pc[2]) / 2 ** 64] + \
        [mp.mpc(mp.mpf(u_[0]) / 2 ** 64, mp.mpf(u_[1]) / 2 ** 64) for u_ in x0]
    FR0, outs0, _ = X5.front(chart, lift, 0, 0, mirror=True)
    V0 = X5.front_point(FR0, envp)
    ref = {i: V0[outs0[i]] for i in range(24)}
    X5.EL.run_pt(X5.R5B, ref)
    g = X5.GR.grade_lean(X5.R5B, 24, ref, ties=[(91, 94)])
    ex = g['ex']
    kk, km, kc_auto, win = choose_kk_kc_s(ref, ex, lambda kk_: 3 * (ex[86] + kk_) + 3 * ex[91] - 4 * ex[54])
    if kc is None:
        kc = kc_auto
    kins2, regof2 = X5.KC.compile_prog(g['gsteps'], 24)
    FR, outs2, fM = X5.front(chart, lift, km, kc, mirror=True)
    regs1, f1, ff1 = X5.run_kins(env, FR)
    hd = F.hull_data(K, C.tget(O, regs1, fM))
    offM = abs(hd[0]) > hd[3]
    env2 = [C.tget(O, regs1, r) for r in outs2]
    regs2, f2, ff2 = X5.run_kins(env2, [tuple(x) for x in kins2])
    kmul, _, _ = X5.run_kins([C.tget(O, regs2, regof2[86])], [('v', 0), ('d', 1 << (80 + kk), 0, 80), ('m', 0, 1)])
    env3 = [C.tget(O, regs2, regof2[2])] * 94
    for sl, src in ((2, 2), (8, 8), (9, 15), (10, 16), (11, 20), (12, 12), (50, 50), (54, 54), (91, 91), (92, 94)):
        env3[sl] = C.tget(O, regs2, regof2[src] if src >= 24 else src)
    env3[86] = C.tget(O, kmul, 2)
    regs3, f3, ff3 = X5.run_kins(env3, PROG3S)
    s_lo = (pc[2] - h[2]) / 2 ** 64
    out = dict(chart=chart, lift=lift, s_lo=s_lo, s_hi=(pc[2] + h[2]) / 2 ** 64, ex86=ex[86], ex91=ex[91], ex54=ex[54], kk=kk,
               km=km, kc=kc, kc_window=win, flags=[f1, f2, f3], first_fail=[ff1, ff2, ff3], offM=offM)
    if f1 and f2 and f3:
        tz, pin, dead = verdicts_s(lambda sl: X5.hull(regs3, R3S[sl]))
        out['tz'], out['pin'], out['deadB'] = tz, pin, dead
        hdb = X5.hull(regs3, R3S[DBSLOT])
        out['db_im'] = [float(hdb[2]), float(hdb[3])]
        out['n_tz'] = sum(1 for v in tz.values() if v)
        out['n_pin'] = sum(1 for v in pin.values() if v != '-')
    kids = []
    if f1 and f2 and f3:
        for sfx in suffixes:
            Ex = X5.expansions(*X5.child_map(sfx))
            cache = {}

            def hr(sl, Ex=Ex, cache=cache):
                v = cache.get(sl)
                if v is None:
                    z = C.tget(O, regs3, R3S[sl])
                    cr, rr = X5.restrict_hull(z[0], Ex)
                    ci, ri = X5.restrict_hull(z[1], Ex)
                    v = (cr, rr, ci, ri)
                    cache[sl] = v
                return v
            tz, pin, dead = verdicts_s(hr)
            kids.append(dict(suffix=sfx, n_tz=sum(1 for v in tz.values() if v), n_pin=sum(1 for v in pin.values() if v != '-'),
                             tz=tz, pin=pin, deadB=dead))
    out['kids'] = kids
    out['t_total'] = round(time.process_time() - t0, 2)
    if verbose:
        print(json.dumps({k: v for k, v in out.items() if k not in ('pin', 'tz', 'kids')}), flush=True)
        if 'pin' in out:
            print('TZ', ' '.join('%d%s' % (k, '+' if v else '-') for k, v in out['tz'].items()))
            print('PIN-T', ' '.join('%d%s' % (k, v) for k, v in out['pin'].items()), flush=True)
            print('DEADB', out['deadB'], 'Im DB centre %.3e radius %.3e' % tuple(out['db_im']), flush=True)
        for kd in kids:
            print('CHILD %s: TZ %d/8 PIN %d/16 deadB %s' % (kd['suffix'], kd['n_tz'], kd['n_pin'], kd['deadB']))
    return out


if __name__ == '__main__':
    fn, line, lift = sys.argv[1], int(sys.argv[2]), sys.argv[3]
    sfx = [x for x in (sys.argv[4].split(';') if len(sys.argv) > 4 else []) if x.strip()]
    rec = json.loads(open(fn).read().splitlines()[line])['record']
    res = run_box_t(rec, lift, sfx)
    print('TOTAL %.2f s' % res['t_total'])
