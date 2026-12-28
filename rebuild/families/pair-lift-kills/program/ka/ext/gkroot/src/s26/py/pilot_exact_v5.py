#!/usr/bin/env python3
""
import json
import math
import os
import statistics
import sys
import time
from fractions import Fraction as Fr
from math import comb

sys.path[:0] = ['/pair-lift-kit/src/s17/mixk/py', '/pair-lift-kit/src/s18/mixtm/py',
                '/pair-lift-kit/src/s11/py']
import mpmath as mp  # noqa: E402
import mixtm4_twin_v1 as T  # noqa: E402
import mixcore_twin_v4 as C  # noqa: E402
import mixcheckE_twin_v1 as E  # noqa: E402
import mixfact_twin_v1 as F  # noqa: E402
import m9mixr_twin_v1 as R  # noqa: E402
import mixkins_twin_v1 as MK  # noqa: E402
import leanprog_v1 as LP  # noqa: E402
import gr_emit_v1 as GR  # noqa: E402
import kc_compile_v1 as KC  # noqa: E402
import ebscale_lib_v1 as EL  # noqa: E402

mp.mp.dps = 60
P = '/pair-lift-kit/src/s26/'
SCF = 2.0 ** 64
R5 = json.load(open(P + 'py/r5c0tprog_V1.json'))['steps']

# c0-normalized B, equal to Bp only on the census variety); stage 3 reads Bs from 94, grading tie (91, 94)
BP_STEP = {'slot': 94, 'kind': 'ce', 'name': 'Bp', 'x': ['add', ['add', ['add', ['mul', ['var', 50], ['var', 88]], ['mul', ['var', 51], ['var', 89]]],
                                         ['mul', ['var', 52], ['var', 90]]], ['mul', ['var', 54], ['var', 87]]]}
R5B = R5 + [BP_STEP]
TZJ = json.load(open(P + 'eng/r5t/tztail_v1_e1leaf1_copy.json'))
PINJ = json.load(open(P + 'py/pintail_v3.json'))
TAIL_STEPS = TZJ['steps'] + PINJ['steps']
PROG3 = [tuple(x) for x in json.load(open(P + 'eng/r5t/r5t_tail3_kc_prog_v1.json'))]
R3 = json.loads(open(P + 'eng/r5t/r5t_tail3_kc_regs_v1.txt').read())
TZ_EPSM = [2, 3, 6, 7, 10, 11, 14, 15]
Ks = [T.mk_kit(g, 64, 192) for g in range(13)]
K = Ks[7]
O = C.rops(K)
ROWS = {}


def rows(chart):
    if chart not in ROWS:
        ROWS[chart] = LP.read_prog('/pair-lift-kit/src/s22/lean/MixHoTM/%s.lean' %
                                   ('RowsHM1' if chart == 'huge' else 'RowsFM1'))
    return ROWS[chart]


# ---------------- front V2 (same KIns order as pilot_exact_v4 / gen_front_v1, + kc) ----------------
def front(chart, lift, km, kc, k1=0, k2=0, k3=0, kg=0, scaled=False, mirror=False, mu=False):
    FR = []

    def ins(t):
        FR.append(t)
        return len(FR) - 1

    def dyad(kk):
        return ins(('d', 1 << kk, 0, 0)) if kk >= 0 else ins(('d', 1, 0, -kk))

    rho2, rho3, s, a2, e, d35, r12, r13, r23 = [ins(('v', i)) for i in range(9)]
    c3 = ins(('c', 3, 0)); r3 = ins(('r', c3)); ih = ins(('d', 0, 1, 1)); t3 = ins(('m', ih, r3)); mh = ins(('d', -1, 0, 1))
    om = ins(('a', mh, t3)); omb = ins(('s', mh, t3))  # noqa: F841 (omega-bar kept as a register, not an output)
    if chart == 'huge':
        ie = e
        e = ins(('i', ie)); d35 = ins(('m', d35, e)); d12 = r12; d13 = r13; d23 = ins(('m', r23, e)); ed = ins(('m', e, d35))
    else:
        d12 = ins(('m', e, r12)); d13 = ins(('m', d35, r13)); ed = ins(('m', e, d35)); d23 = ins(('m', ed, r23))
    if lift == 'B':
        d12 = ins(('n', d12)); d13 = ins(('n', d13)); d23 = ins(('n', d23))
    s2 = ins(('m', s, s)); tt = ins(('m', s2, s)); one = ins(('d', 1, 0, 0)); iu = ins(('d', 0, 1, 0)); it = ins(('m', iu, tt))
    c1 = ins(('a', one, it)); c2 = ins(('s', one, it)); ic2 = ins(('i', c2)); u = ins(('m', c2, rho2)); u2 = ins(('m', u, a2))
    Pp = ins(('a', c1, u2)); ir3 = ins(('i', rho3)); w1 = ins(('m', Pp, ir3)); w2 = ins(('m', w1, ic2)); a3 = ins(('n', w2))
    AA = ins(('m', a2, a2)); CC = ins(('m', a3, a3)); ee2 = ins(('m', e, e)); E3 = ins(('m', ee2, e)); f2 = ins(('m', d35, d35))
    F3 = ins(('m', f2, d35)); c12a = ins(('m', d12, d12)); c12 = ins(('m', c12a, d12)); c13a = ins(('m', d13, d13))
    c13 = ins(('m', c13a, d13)); c23a = ins(('m', d23, d23)); c23 = ins(('m', c23a, d23)); Am1 = ins(('s', AA, one))
    q1 = ins(('m', c12, Am1)); Cm1 = ins(('s', CC, one)); q2 = ins(('m', c13, Cm1)); CmA = ins(('s', CC, AA)); q3 = ins(('m', c23, CmA))
    q12 = ins(('s', q1, q2)); Nc = ins(('a', q12, q3)); Dc = ins(('s', E3, F3))
    if mu:  
        iNc = ins(('i', Dc)); lamP = ins(('m', Nc, iNc))
    else:
        iNc = ins(('i', Nc)); lamP = ins(('m', Dc, iNc))
    iDc = ins(('i', Dc)); opr = ins(('a', one, s2)); rw = ins(('m', s2, om)); oprw = ins(('a', one, rw)); fq = ins(('m', opr, oprw))
    if mirror:
        # front V2m (SLAB records, label rK = 1/s^2): alpha' = s alpha_L = sqrt((1+s^2)(s^2+omega)); stage-2 input 8 := s_L = 1/s
        s2w = ins(('a', s2, om)); fqm = ins(('m', opr, s2w)); alw = ins(('r', fqm))
    elif scaled:
        alw = ins(('r', fq))  # front V2s: beta_omega = sqrt((1+s^2)(1+s^2 omega)) = s alpha_omega, no 1/s
    else:
        is2 = ins(('i', s2)); fw = ins(('m', fq, is2)); alw = ins(('r', fw))
    sg1, sg2, sg3, kgs, mus = dyad(k1), dyad(k2), dyad(k3), dyad(kg), dyad(km)
    two = ins(('d', 2, 0, 0)); ra = ins(('m', rho2, a2)); ra2 = ins(('m', two, ra)); cq = ins(('m', c1, ic2)); xm = ins(('a', ra2, cq))
    xmc = ins(('j', xm)); xn = ins(('m', xm, xmc)); fM = ins(('s', xn, one))
    cs = dyad(kc)
    s_out = ins(('i', s)) if mirror else s
    outs2 = [rho2, rho3, a2, e, d35, d12, d13, d23, s_out, sg1, sg2, sg3, mus, lamP, iDc, om, cs, c1, c2, ic2, alw, kgs, kgs, kgs]
    return FR, outs2, fM


def front_point(FR, envp):
    """mpmath evaluation of the front KIns at a point"""
    V = []
    for t in FR:
        g = t[0]
        if g == 'v':
            V.append(envp[t[1]])
        elif g == 'c':
            V.append(mp.mpc(t[1], t[2]))
        elif g == 'd':
            V.append(mp.mpc(t[1], t[2]) / mp.mpf(2) ** t[3])
        elif g == 'r':
            V.append(mp.sqrt(V[t[1]]))
        elif g == 'i':
            V.append(1 / V[t[1]])
        elif g == 'j':
            V.append(mp.conj(V[t[1]]))
        elif g == 'n':
            V.append(-V[t[1]])
        elif g == 'a':
            V.append(V[t[1]] + V[t[2]])
        elif g == 's':
            V.append(V[t[1]] - V[t[2]])
        elif g == 'm':
            V.append(V[t[1]] * V[t[2]])
        else:
            raise ValueError(g)
    return V


def run_kins(envX, prog):
    regs, flag, first = [], True, None
    for i, x in enumerate(prog):
        tg = x[0]
        if tg == 'i':
            a = C.tget(O, regs, x[1])
            ok = R.recipOK(K, a)
            regs.append(R.crecip(K, a))
        elif tg == 'r':
            a = C.tget(O, regs, x[1])
            ok = R.sqrtOK(K, a)
            regs.append(R.csqrt(K, a))
        elif tg == 'j':
            regs.append(E.cnj(C.tget(O, regs, x[1])))
            ok = True
        else:
            regs.append(MK.base_step(O, envX, regs, x))
            ok = True
        if not ok and first is None:
            first = (i, tg, x[1])
        flag = flag and ok
    return regs, flag, first


def hull(regs, r):
    hd = F.hull_data(K, C.tget(O, regs, r))
    return hd[0] / SCF, hd[3] / SCF, hd[1] / SCF, hd[4] / SCF


def sigma_of(cs):
    return 1 if (cs['zeta'] == 'w') == (cs['alpha'] > 0) else -1


def tail_point(inp):
    Rv = {k: v for k, v in inp.items()}
    return EL.run_pt(TAIL_STEPS, Rv)


def choose_kk_kc(ref, ex, km_of_kk):
    """kk from the centre bs magnitudes, kc from the centre T1c windows"""
    def inputs(kk, km, c):
        return {2: ref[2], 8: ref[8], 9: ref[15], 10: mp.mpc(c), 11: ref[20], 12: mp.mpf(2) ** km,
                54: ref[54] * mp.mpf(2) ** ex[54], 86: ref[86] * mp.mpf(2) ** (ex[86] + kk),
                91: ref[91] * mp.mpf(2) ** ex[91], 92: ref[94] * mp.mpf(2) ** ex[94]}
    Rv = tail_point(inputs(0, 0, 1))
    lb = [float(mp.log(abs(Rv[cs['bs']]), 2)) for cs in PINJ['cases'] if abs(Rv[cs['bs']]) > 0]
    kk = -int(round(statistics.median(lb))) if lb else 0
    km = km_of_kk(kk)
    Rv = tail_point(inputs(kk, km, 1))
    mu = mp.mpf(2) ** km
    r = Rv[PINJ['names']['r']].real
    lo, hi = [], []
    for cs in PINJ['cases']:
        sg = sigma_of(cs)
        N = Rv[cs['D']].imag / 4
        ima = sg * Rv[PINJ['names']['Ya_%s%+d' % (cs['zeta'], cs['alpha'])]].imag / 2
        izs = Rv[cs['Zs']].imag
        if -sg * N > 0 and ima > 0:
            cmin = ((1 + r) ** 3 * izs ** 4 / (mu * ima)) ** (mp.mpf(1) / 3)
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


# ---------------- D3 restriction ----------------
LW = K.L.w
NIN = K.L.D * K.L.w3 + 1
OIN = T.oin(K)
HALF = 1 << (LW - 1)
MON = T.monos(K.L.D)
NB = LW // 8


def unpack(pm):
    x = pm.v + OIN
    b = x.to_bytes(NIN * NB + NB, 'little')
    out = {}
    for t in MON:
        k = T.pexp(K.L, t)
        out[t] = int.from_bytes(b[k * NB:(k + 1) * NB], 'little') - HALF
    return out, pm.e


def child_map(suffix):
    o = [Fr(0)] * 3
    lam = [Fr(1)] * 3
    for st in suffix.split(','):
        k, up = int(st[0]), st[1] == '+'
        o[k] = o[k] + lam[k] * (Fr(1, 2) if up else Fr(-1, 2))
        lam[k] = lam[k] / 2
    return o, lam


def expansions(o, lam):
    return [[[comb(t, j) * o[k] ** (t - j) * lam[k] ** j for j in range(t + 1)] for t in range(K.L.D + 1)] for k in range(3)]


def restrict_hull(pm, Ex):
    cf, e = unpack(pm)
    acc = {}
    for t, c in cf.items():
        if c == 0:
            continue
        e0, e1, e2 = Ex[0][t[0]], Ex[1][t[1]], Ex[2][t[2]]
        for u0, a0 in enumerate(e0):
            if a0 == 0:
                continue
            for u1, a1 in enumerate(e1):
                if a1 == 0:
                    continue
                a01 = a0 * a1
                for u2, a2 in enumerate(e2):
                    if a2 == 0:
                        continue
                    key = (u0, u1, u2)
                    acc[key] = acc.get(key, 0) + c * a01 * a2
    c0 = acc.get((0, 0, 0), 0)
    rad = sum(abs(v) for kk, v in acc.items() if kk != (0, 0, 0)) + e
    return float(c0) / SCF, float(rad) / SCF


def verdicts(hullf, mu_exp):
    """label verdicts from a hull function slot -> (cr, rr, ci, ri)"""
    def atom(a):
        cr, rr, ci, ri = hullf(a // 4)
        kind = a % 4
        c, rad = (cr, rr) if kind < 2 else (ci, ri)
        return c - rad > 0 if kind in (0, 2) else c + rad < 0
    tz = {}
    for li in TZ_EPSM:
        tz[li] = any(all(atom(a) for a in cl) for cl in TZJ['atoms'][li])
    pin = {}
    for ci_, cs in enumerate(PINJ['cases']):
        f = PINJ['atoms'][ci_]
        cl = [all(atom(a) for a in c) for c in f]
        pin[cs['label']] = ''.join(ch for ch, ok in zip(('+', '+', '+', 'n', 't', 'c'), cl) if ok) or '-'
    return tz, pin


def summarize(tz, pin):
    ntz = sum(1 for v in tz.values() if v)
    npin = sum(1 for v in pin.values() if v != '-')
    return ntz, npin


def run_box(rec, lift, suffixes=(), kc=None, verbose=True, grand=False, keep=False):
    t0 = time.process_time()
    chart = rec.get('chart', 'factored_mix1').split('_')[0]
    pc, h = [int(v) for v in rec['box']['pc']], [int(v) for v in rec['box']['h']]
    x0 = [tuple(int(u) for u in v) for v in rec['seed']['x0']]
    y0 = [[tuple(int(u) for u in w) for w in row] for row in rec['seed']['Y0']]
    rR, rI = [int(v) for v in rec['radii']['rR']], [int(v) for v in rec['radii']['rI']]
    rprog, rout = rows(chart)
    X, Y = C.newton(Ks, 3, 6, 8, 4, pc, h, x0, y0, rprog, rout)
    env = E.envMof(Ks[12], Ks[7], 6, pc, h, rR, rI, E.xR(Ks[12], Ks[8], X))
    t_env = time.process_time() - t0
    # centre point: front (km = kc = 0) -> R5c0t exact values -> grade table
    envp = [mp.mpf(pc[0]) / 2 ** 64, mp.mpf(pc[1]) / 2 ** 64, mp.mpf(pc[2]) / 2 ** 64] + \
        [mp.mpc(mp.mpf(u[0]) / 2 ** 64, mp.mpf(u[1]) / 2 ** 64) for u in x0]
    FR0, outs0, _ = front(chart, lift, 0, 0)
    V0 = front_point(FR0, envp)
    ref = {i: V0[outs0[i]] for i in range(24)}
    EL.run_pt(R5B, ref)
    g = GR.grade_lean(R5B, 24, ref, ties=[(91, 94)])
    ex = g['ex']
    kk, km, kc_auto, win = choose_kk_kc(ref, ex, lambda kk: 3 * (ex[86] + kk) + 3 * ex[91] - 4 * ex[54])
    if kc is None:
        kc = kc_auto
    kins2, regof2 = KC.compile_prog(g['gsteps'], 24)
    t_grade = time.process_time() - t0 - t_env
    # stage 1 (front V2 with km, kc), stage 2 (graded), stage 3 (tail V3)
    FR, outs2, fM = front(chart, lift, km, kc)
    regs1, f1, ff1 = run_kins(env, FR)
    hd = F.hull_data(K, C.tget(O, regs1, fM))
    offM = abs(hd[0]) > hd[3]
    env2 = [C.tget(O, regs1, r) for r in outs2]
    regs2, f2, ff2 = run_kins(env2, [tuple(x) for x in kins2])
    kmul, _, _ = run_kins([C.tget(O, regs2, regof2[86])], [('v', 0), ('d', 1 << (80 + kk), 0, 80), ('m', 0, 1)])
    env3 = [C.tget(O, regs2, regof2[2])] * 94
    for sl, src in ((2, 2), (8, 8), (9, 15), (10, 16), (11, 20), (12, 12), (54, 54), (91, 91), (92, 94)):
        env3[sl] = C.tget(O, regs2, regof2[src] if src >= 24 else src)
    env3[86] = C.tget(O, kmul, 2)
    regs3, f3, ff3 = run_kins(env3, PROG3)
    t_chain = time.process_time() - t0 - t_env - t_grade
    kgc, kgr, _, _ = hull(regs2, regof2[86])
    cf86, e86 = unpack(C.tget(O, regs2, regof2[86])[0])
    rem86 = (e86 / SCF) / abs(kgc) if kgc != 0 else float('inf')
    out = dict(chart=chart, lift=lift, ex86=ex[86], ex91=ex[91], ex54=ex[54], kk=kk, km=km, kc=kc, kc_window=win,
               flags=[f1, f2, f3], first_fail=[ff1, ff2, ff3], offM=offM, rem86_rel=rem86, kg_rel=(kgr / abs(kgc) if kgc else None),
               t_env=round(t_env, 2), t_grade=round(t_grade, 2), t_chain=round(t_chain, 2))
    if f1 and f2 and f3:
        tz, pin = verdicts(lambda sl: hull(regs3, R3[sl]), km)
        out['tz'], out['pin'] = tz, pin
        out['n_tz'], out['n_pin'] = summarize(tz, pin)
    if verbose:
        print(json.dumps({k: v for k, v in out.items() if k not in ('tz', 'pin')}), flush=True)
        if 'pin' in out:
            print('TZ', ' '.join('%d%s' % (k, '+' if v else '-') for k, v in out['tz'].items()))
            print('PIN', ' '.join('%d%s' % (k, v) for k, v in out['pin'].items()), flush=True)
    kids = []
    if f1 and f2 and f3:
        for sfx in suffixes:
            t1 = time.process_time()
            Ex = expansions(*child_map(sfx))
            cache = {}

            def hr(sl, Ex=Ex, cache=cache):
                v = cache.get(sl)
                if v is None:
                    z = C.tget(O, regs3, R3[sl])
                    cr, rr = restrict_hull(z[0], Ex)
                    ci, ri = restrict_hull(z[1], Ex)
                    v = (cr, rr, ci, ri)
                    cache[sl] = v
                return v
            tz, pin = verdicts(hr, km)
            n_tz, n_pin = summarize(tz, pin)
            kd = dict(suffix=sfx, n_tz=n_tz, n_pin=n_pin, tz=tz, pin=pin, t=round(time.process_time() - t1, 2))
            if grand and (n_tz < 8 or n_pin < 16):
                gl = []
                for g8 in ['0%s,1%s,2%s' % (a_, b_, c_) for a_ in '-+' for b_ in '-+' for c_ in '-+']:
                    t2 = time.process_time()
                    Ex2 = expansions(*child_map(sfx + ',' + g8))
                    cache2 = {}

                    def hr2(sl, Ex2=Ex2, cache2=cache2):
                        v = cache2.get(sl)
                        if v is None:
                            z = C.tget(O, regs3, R3[sl])
                            cr, rr = restrict_hull(z[0], Ex2)
                            ci, ri = restrict_hull(z[1], Ex2)
                            v = (cr, rr, ci, ri)
                            cache2[sl] = v
                        return v
                    tz2, pin2 = verdicts(hr2, km)
                    n2 = summarize(tz2, pin2)
                    gl.append(dict(suffix=sfx + ',' + g8, n_tz=n2[0], n_pin=n2[1], t=round(time.process_time() - t2, 2),
                                   fail=[k for k, v in tz2.items() if not v] + [k for k, v in pin2.items() if v == '-']))
                kd['grand'] = gl
            kids.append(kd)
            if verbose:
                print('CHILD %s: TZ %d/8 PIN %d/16 (%.2f s) %s' % (sfx, n_tz, n_pin, kd['t'],
                                                                 ' '.join('%d%s' % (k, v) for k, v in pin.items())), flush=True)
    out['kids'] = kids
    out['t_total'] = round(time.process_time() - t0, 2)
    if keep:
        out['_keep'] = dict(FR=FR, outs2=outs2, fM=fM, regs1=regs1, regs2=regs2, regs3=regs3, ex=ex, exlist=g['exlist'],
                            shs=g['shs'], kins2=kins2, regof2=regof2)
    return out


if __name__ == '__main__':
    fn, line, lift = sys.argv[1], int(sys.argv[2]), sys.argv[3]
    sfx = [x for x in (sys.argv[4].split(';') if len(sys.argv) > 4 else []) if x.strip()]
    rec = json.loads(open(fn).read().splitlines()[line])['record']
    res = run_box(rec, lift, sfx)
    print('TOTAL %.2f s' % res['t_total'])
