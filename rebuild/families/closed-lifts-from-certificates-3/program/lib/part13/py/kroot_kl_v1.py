import json
import os
import sys
import time
from fractions import Fraction as Q

MODE = sys.argv[1]
ARGS = sys.argv[2:]
assert MODE in ('search', 'module15', 'modph1', 'modk16', 'probeopen', 'complete', 'modkl17', 'spec', 'modzn'), MODE

if MODE == 'spec':
    SPEC_OUT = ARGS[0]
    RESULTS = ARGS[1:]
    KMD = '7'
elif MODE == 'probeopen':
    PROBE_OUT = ARGS[0]
    PROBE_IN = ARGS[1:]
    KMD = '7'
elif MODE == 'complete':
    CP_OUT = ARGS[0]
    CP_IN = ARGS[1:]
    MAXD = int(os.environ.get('KR_MAXD', '13'))
    MAXN = int(os.environ.get('KR_MAXN', '3000'))
    CP_ONLY = set(x for x in os.environ.get('KR_ONLY', '').split(',') if x)
    KMD = '7'
elif MODE == 'search':
    LIFTS, OUT = ARGS[0], ARGS[1]
    SHARD, NSHARD = int(ARGS[2]), int(ARGS[3])
    MAXD = int(ARGS[4]) if len(ARGS) > 4 else 18
    MAXN = int(ARGS[5]) if len(ARGS) > 5 else 600
    KMD = ARGS[6] if len(ARGS) > 6 else '7'
else:
    import re
    OUTSRC, MAN, CHUNK, PKG = ARGS[0], ARGS[1], int(ARGS[2]), ARGS[3]
    RESULTS = ARGS[4:]
    assert CHUNK >= 1 and re.match(r'^[A-Z][A-Za-z0-9]*$', PKG), PKG
    KMD = '7'
KINDS = os.environ.get('KR_KINDS', 'rml5')
assert set(KINDS) <= set('fmlr5bpBkKnNe') and KINDS
KMIN = int(os.environ.get('KR_KMIN', '0'))
EN, ED = (int(x) for x in os.environ.get('KR_E', '1/4').split('/'))
CONT = os.environ.get('KR_CONT', '0') == '1'
FACE = os.environ.get('KR_FACE', '0') == '1'
KITSW = tuple(int(x) for x in os.environ.get('KR_KIT', '64:192').split(':'))
assert FACE or 'f' not in KINDS
os.environ['KR_KINDS'] = 'ml'
sys.argv = ['kroot_gen_v3.py', 'search', '/dev/null', '/dev/null', '0', '1', '4', '31', KMD]
sys.path.insert(0, __import__('os').environ['LIBROOT'] + '/part03/py')
import kroot_gen_v3 as G
mp = G.mp
D40 = G.D40

KTAB = [(Q(0), Q(129, 200)), (Q(1, 10), Q(167, 250)), (Q(3, 25), Q(169, 250)), (Q(7, 50), Q(343, 500)), (Q(4, 25), Q(697, 1000)),
        (Q(9, 50), Q(353, 500)), (Q(1, 5), Q(18, 25)), (Q(11, 50), Q(92, 125)), (Q(6, 25), Q(377, 500)), (Q(13, 50), Q(773, 1000)),
        (Q(7, 25), Q(393, 500)), (Q(3, 10), Q(101, 125)), (Q(8, 25), Q(104, 125)), (Q(17, 50), Q(17, 20)), (Q(9, 25), Q(873, 1000)),
        (Q(19, 50), Q(451, 500)), (Q(2, 5), Q(233, 250)), (Q(21, 50), Q(19, 20)), (Q(11, 25), Q(981, 1000)), (Q(23, 50), Q(127, 125)),
        (Q(12, 25), Q(263, 250)), (Q(1, 2), Q(109, 100)), (Q(13, 25), Q(277, 250)), (Q(27, 50), Q(573, 500)), (Q(14, 25), Q(297, 250)),
        (Q(29, 50), Q(1231, 1000)), (Q(3, 5), Q(51, 40)), (Q(31, 50), Q(1321, 1000)), (Q(16, 25), Q(171, 125)), (Q(33, 50), Q(177, 125)),
        (Q(17, 25), Q(293, 200)), (Q(7, 10), Q(303, 200)), (Q(18, 25), Q(783, 500)), (Q(37, 50), Q(1617, 1000)), (Q(19, 25), Q(417, 250)),
        (Q(39, 50), Q(43, 25)), (Q(4, 5), Q(1771, 1000)), (Q(41, 50), Q(921, 500)), (Q(21, 25), Q(241, 125)), (Q(43, 50), Q(1993, 1000)),
        (Q(22, 25), Q(1023, 500)), (Q(9, 10), Q(2099, 1000)), (Q(23, 25), Q(441, 200)), (Q(47, 50), Q(1141, 500)), (Q(24, 25), Q(2333, 1000)),
        (Q(49, 50), Q(2389, 1000))]
X20 = 1 << 20

def k5ok(lc, kk, x0n):
    S0, S1, X0, K = Q(lc['sl'], D40), Q(lc['sh'], D40), Q(x0n, X20), Q(kk, 1000)
    wlo = G.wlo_q(lc['klo'], lc['alo'], lc['mB'], lc['qa'], lc['sh'], lc['bb'])
    ok = (S0 > 0 and S1 <= 1 and X0 > 0 and X0 ** 3 * (1 + X0) * (1 + S0 ** 2) ** 3 <= wlo * (S0 ** 2) ** 6 and
          Q(EN, ED) ** 3 * (1 + S1 ** 2) ** 3 * S1 ** 3 * (1 + X0) < K * X0 ** 3)
    return ok and any(lo <= S0 and K <= Kr for lo, Kr in KTAB)

def pick_k5(lc):
    S0, S1 = Q(lc['sl'], D40), Q(lc['sh'], D40)
    Ks = [Kr for lo, Kr in KTAB if lo <= S0]
    if not Ks or S0 <= 0:
        return None
    K = max(Ks)
    kk = K * 1000
    assert kk.denominator == 1
    kk = int(kk)
    c1 = Q(EN, ED) ** 3 * (1 + S1 ** 2) ** 3 * S1 ** 3
    f = lambda n: Q(kk, 1000) * Q(n, X20) ** 3 - c1 * (1 + Q(n, X20))
    lo_, hi_ = 0, 16 * X20
    if f(hi_) <= 0:
        return None
    while hi_ - lo_ > 1:
        mid = (lo_ + hi_) // 2
        if f(mid) > 0:
            hi_ = mid
        else:
            lo_ = mid
    x0n = hi_
    wlo = G.wlo_q(lc['klo'], lc['alo'], lc['mB'], lc['qa'], lc['sh'], lc['bb'])
    X0 = Q(x0n, X20)
    need = X0 ** 3 * (1 + X0) * (1 + S0 ** 2) ** 3 / (S0 ** 2) ** 6
    return kk, x0n, wlo, need

def l2(z):
    return float(mp.log(mp.mpf(z.numerator) / z.denominator, 2)) if z > 0 else None

def need_f(sl, sh):
    S0, S1 = mp.mpf(sl) / D40, mp.mpf(sh) / D40
    Ks = [Kr for lo, Kr in KTAB if lo <= Q(sl, D40)]
    if not Ks or S0 <= 0:
        return None
    K = mp.mpf(max(Ks).numerator) / max(Ks).denominator
    c1 = (mp.mpf(EN) / ED) ** 3 * (1 + S1 ** 2) ** 3 * S1 ** 3
    a, b = mp.mpf(0), mp.mpf(16)
    for _ in range(80):
        m = (a + b) / 2
        if K * m ** 3 > c1 * (1 + m):
            b = m
        else:
            a = m
    return b ** 3 * (1 + b) * (1 + S0 ** 2) ** 3 / S0 ** 12

def wstage_k5(KM, O, env, path, sgn, info, rounds=5):
    S = KM.S
    base = G.dfm_steps(sgn)
    st0, sl0 = G.wb_steps(sgn, 0, 0, 0, 0, 0, 0, 0, low=(0, 0, 0, 0))
    R = G.run9(KM, O, env, base + st0)
    if R is None:
        info['why'] = 'probe flag'
        return None
    gr, regof, regs = R
    g = lambda k: G.abs_iv(KM, O, regs, regof, gr, k)
    kn, kd, an, bn, n5, Gt = g(sl0['Knum']), g(sl0['Kden']), g(sl0['n5yh']), g(sl0['Bn']), g(25), g(sl0['Gt'])
    q = g(97)
    oms = [g(k)[0] for k in sl0['om']]
    if kd[0] <= 0 or Gt[0] <= 0 or n5[0] <= 0 or min(oms) <= 0 or kn[0] <= 0 or an[0] <= 0:
        info['why'] = 'bounds kd %s kn %s an %s G %s' % tuple(mp.nstr(x, 2) for x in (kd[0], kn[0], an[0], Gt[0]))
        return None
    c0, _, _, r0, _ = G.F.hull_data(KM, env[2])
    s_lo, s_hi = (c0 - r0) * mp.mpf(2) ** (-S), (c0 + r0) * mp.mpf(2) ** (-S)
    if s_lo <= 0:
        info['why'] = 's range'
        return None
    up = dict(K=kn[1] / kd[0], A=an[1] / Gt[0] ** 2, B=bn[1] / Gt[0] ** 2, m=n5[0] / Gt[1], o=min(oms))
    lo = dict(k=kn[0] / kd[1], a=an[0] / Gt[1] ** 2, M=n5[1] / Gt[0], q=q[1])
    sl = int(mp.floor(s_lo * D40)) - 1
    sh = int(mp.ceil(s_hi * D40)) + 1
    S1f = mp.mpf(sh) / D40
    flo = (lo['a'] * mp.mpf('0.9306') / S1f - S1f ** 2 * up['B'] * mp.mpf('1.155')) / ((1 + S1f ** 6) * (1 + lo['q']) ** 2)
    nd = need_f(sl, sh)
    if flo <= 0 or nd is None:
        info['why'] = 'pre flo %s' % mp.nstr(flo, 3)
        return None
    west = (lo['k'] * flo) ** 3 / lo['M'] ** 4
    info.update(lWest=float(mp.log(west, 2)), lneed=float(mp.log(nd, 2)))
    if west < 2 * nd:
        info['why'] = 'pre (log2 Wlo~ %.1f, need %.1f)' % (info['lWest'], info['lneed'])
        return None
    fac = {k: mp.mpf(4) for k in ('K', 'A', 'B', 'm', 'o')}
    fac.update({k: mp.mpf('1.02') for k in ('k', 'a', 'M', 'q')})
    step = {k: (16 if k in 'KABmo' else 2) for k in fac}
    keys = ['K', 'A', 'B', 'm'] + ['o'] * 6 + ['s', 's', 'k', 'a', 'M', 'q']
    bad = [0]
    for it in range(rounds):
        kb = int(mp.ceil(up['K'] * fac['K'] * D40)) + 1
        ab = int(mp.ceil(up['A'] * fac['A'] * D40)) + 1
        bb = int(mp.ceil(up['B'] * fac['B'] * D40)) + 1
        mb = int(mp.floor(up['m'] / fac['m'] * D40)) - 1
        om = int(mp.floor(up['o'] / fac['o'] * D40)) - 1
        klo = int(mp.floor(lo['k'] / fac['k'] * D40)) - 1
        alo = int(mp.floor(lo['a'] / fac['a'] * D40)) - 1
        mB = int(mp.ceil(lo['M'] * fac['M'] * D40)) + 1
        qa = int(mp.ceil(lo['q'] * fac['q'] * D40)) + 1
        if min(mb, om, sl, klo, alo) <= 0:
            info['why'] = 'constants'
            return None
        st2, sl2 = G.wb_steps(sgn, kb, ab, bb, mb, om, sl, sh, low=(klo, alo, mB, qa))
        R = G.run9(KM, O, env, base + st2)
        if R is None:
            info['why'] = 'final flag'
            return None
        gr2, regof2, regs2 = R
        hds = {k: G.hd_of(KM, O, regs2, regof2, k) for k in sl2['atoms']}
        bad = [i for i, k in enumerate(sl2['atoms']) if not G.TW.sign_ok(S, hds[k], 0)]
        if not bad:
            break
        if any(keys[i] == 's' for i in bad):
            info['why'] = 'atoms s'
            return None
        for kk_ in set(keys[i] for i in bad):
            fac[kk_] *= step[kk_]
        info['why'] = 'atoms %s after %d rounds' % (sorted(set(keys[i] for i in bad)), it + 1)
    if bad:
        return None
    if not G.lowok(alo, sh, bb, om):
        info['why'] = 'lowOK'
        return None
    lw2 = ('{ exL := %s, shs := %s, rows := [%s], kb := %d, ab := %d, bb := %d, mb := %d, om := %d, sl := %d, sh := %d, '
           'klo := %d, alo := %d, mB := %d, qa := %d }') % (
        G.ilist(gr2['exlist']), json.dumps(gr2['shs']), ', '.join(G.hull([regof2[k]] + list(hds[k])) for k in sl2['atoms']),
        kb, ab, bb, mb, om, sl, sh, klo, alo, mB, qa)
    return dict(lw2=lw2, consts=dict(kb=kb, ab=ab, bb=bb, mb=mb, om=om, sl=sl, sh=sh, klo=klo, alo=alo, mB=mB, qa=qa), rounds=it + 1)

def try_k5(KM, O, env, path, sgn, info):
    t0 = time.time()
    r = wstage_k5(KM, O, env, path, sgn, info)
    if r is None:
        return None
    lc = r['consts']
    pk = pick_k5(lc)
    if pk is None:
        info['why'] = 'k5 pick'
        return None
    kk, x0n, wlo, need = pk
    info.update(kk=kk, x0=x0n, lWlo=l2(wlo), lneed=l2(need))
    if not k5ok(lc, kk, x0n):
        info['why'] = 'k5ok (log2 Wlo %s < need %s)' % (info['lWlo'], info['lneed'])
        return None
    info.update(form='k5', secs=round(time.time() - t0, 2))
    txt = '.k5 { path := %s, lw := %s, kk := %d, x0 := %d }' % (G.lpath(path), r['lw2'], kk, x0n)
    return txt

FM3 = [106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119, 120, 121, 123]
SC80 = G.SC80

SC20 = 2 ** 20 * G.SC80

def renorm4(st):
    V = G.V
    m = lambda x, y: ['mul', x, y]
    a = lambda x, y: ['add', x, y]
    sb = lambda x, y: ['sub', x, y]
    c3, c3n, c1n = ['cst', 3 * G.SC80, 0], ['cst', 3 * SC20, 0], ['cst', SC20, 0]
    old = {72: m(c3, m(V(1), a(V(71), m(V(32), a(V(52), V(53)))))),
           86: sb(m(V(85), m(V(67), V(80))), m(c3, m(V(1), m(V(32), V(76))))),
           87: m(V(85), m(m(V(32), V(33)), m(V(25), V(83)))),
           88: m(V(45), a(m(V(72), V(75)), m(V(85), m(m(V(58), V(59)), m(sb(V(41), V(40)), V(84))))))}
    new = {72: m(c3n, m(V(1), a(V(71), m(V(32), a(V(52), V(53)))))),
           86: sb(m(c1n, m(V(85), m(V(67), V(80)))), m(c3n, m(V(1), m(V(32), V(76))))),
           87: m(c1n, m(V(85), m(m(V(32), V(33)), m(V(25), V(83))))),
           88: m(V(45), a(m(V(72), V(75)), m(c1n, m(V(85), m(m(V(58), V(59)), m(sb(V(41), V(40)), V(84)))))))}
    out = []
    for s in st:
        k = s['slot']
        if k in new:
            assert s['kind'] == 'ce' and s['x'] == old[k], ('renorm4: unexpected form of slot', k, s['x'])
            out.append(dict(slot=k, kind='ce', x=new[k]))
        else:
            out.append(s)
    return out

def wb_steps3(sgn, cs, lk):
    st, sl = G.wb_steps(sgn, cs['kb'], cs['ab'], cs['bb'], cs['mb'], cs['om'], cs['sl'], cs['sh'],
                        low=(cs['klo'], cs['alo'], cs['mB'], cs['qa']))
    assert sl['Knum'] == 90 and sl['Kden'] == 91 and st[-1]['slot'] == 119, (sl['Knum'], sl['Kden'], st[-1]['slot'])
    st = renorm4(st)
    st = st + [G.ce(120, ['sub', ['mul', G.V(90), ['cst', lk['wNr'], lk['wNi']]], ['cst', lk['tN'], 0]]),
               G.ce(121, ['sub', ['mul', G.V(91), ['cst', lk['wDr'], lk['wDi']]], ['cst', lk['tD'], 0]]),
               G.ce(122, ['mul', ['cst', 2 ** 30 * G.SC80, 0], G.V(91)]),
               G.ce(123, ['sub', ['cst', lk['dK'], 0], ['mul', G.V(122), ['conj', G.V(122)]]])]
    return st, sl

def klook(klo, lk):
    return lk['tN'] > 0 and klo ** 2 * (lk['wNr'] ** 2 + lk['wNi'] ** 2) * lk['dK'] < lk['tN'] ** 2 * 2 ** 180

def isqrt_floor(n):
    import math as _m
    return _m.isqrt(n) if n > 0 else 0

def lin_consts(c, rel, shrink):
    k = max(int(mp.nint(mp.log(abs(c), 2))), -60)
    w = mp.mpf(2) ** k / c
    wr, wi = int(mp.nint(w.real * SC80)), int(mp.nint(w.imag * SC80))
    tq = mp.mpf(2) ** k * (1 - shrink * rel - mp.mpf('0.01'))
    t = int(mp.floor(tq * SC80)) if tq > 0 else 0
    return wr, wi, t

def wstage_k5c(KM, O, env, path, sgn, info, rounds=4):
    S = KM.S
    base = G.dfm_steps(sgn)
    st0, sl0 = G.wb_steps(sgn, 0, 0, 0, 0, 0, 0, 0, low=(0, 0, 0, 0))
    st0 = renorm4(st0)
    R = G.run9(KM, O, env, base + st0)
    if R is None:
        info['why'] = 'probe flag'
        return None
    gr, regof, regs = R
    g = lambda k: G.abs_iv(KM, O, regs, regof, gr, k)

    def cen(k):
        cr, ci_, e_, rr, ri = G.hd_of(KM, O, regs, regof, k)
        sc = mp.mpf(2) ** (-gr['ex'][k] - S)
        c = mp.mpc(cr, ci_) * sc
        return c, mp.sqrt(mp.mpf(rr) ** 2 + mp.mpf(ri) ** 2) * sc
    cN, rN = cen(90)
    cD, rD = cen(91)
    relN = rN / abs(cN) if abs(cN) > 0 else mp.inf
    relD = rD / abs(cD) if abs(cD) > 0 else mp.inf
    info.update(relN=float(relN), relD=float(relD), lcN=float(mp.log(abs(cN), 2)) if abs(cN) > 0 else None,
                lcD=float(mp.log(abs(cD), 2)) if abs(cD) > 0 else None)
    if relN >= mp.mpf('0.9') or relD >= mp.mpf('0.9'):
        info['why'] = 'rel N %.2f D %.2f' % (float(relN), float(relD))
        return None
    an, bn, n5, Gt = g(sl0['n5yh']), g(sl0['Bn']), g(25), g(sl0['Gt'])
    q = g(97)
    oms = [g(k)[0] for k in sl0['om']]
    if Gt[0] <= 0 or n5[0] <= 0 or min(oms) <= 0 or an[0] <= 0:
        info['why'] = 'bounds an %s G %s n5 %s' % tuple(mp.nstr(x, 2) for x in (an[0], Gt[0], n5[0]))
        return None
    c0, _, _, r0, _ = G.F.hull_data(KM, env[2])
    s_lo, s_hi = (c0 - r0) * mp.mpf(2) ** (-S), (c0 + r0) * mp.mpf(2) ** (-S)
    if s_lo <= 0:
        info['why'] = 's range'
        return None
    up = dict(B=bn[1] / Gt[0] ** 2, m=n5[0] / Gt[1], o=min(oms))
    lo = dict(a=an[0] / Gt[1] ** 2, M=n5[1] / Gt[0], q=q[1])
    sl = int(mp.floor(s_lo * D40)) - 1
    sh = int(mp.ceil(s_hi * D40)) + 1

    klo_f = (1 - relN) * abs(cN) / ((1 + relD) * abs(cD)) / 2 ** 20
    S1f = mp.mpf(sh) / D40
    flo = (lo['a'] * mp.mpf('0.9306') / S1f - S1f ** 2 * up['B'] * mp.mpf('1.155')) / ((1 + S1f ** 6) * (1 + lo['q']) ** 2)
    nd = need_f(sl, sh)
    if flo <= 0 or nd is None:
        info['why'] = 'pre flo %s' % mp.nstr(flo, 3)
        return None
    west = (klo_f * flo) ** 3 / lo['M'] ** 4
    info.update(lWest=float(mp.log(west, 2)), lneed=float(mp.log(nd, 2)))
    if west < 2 * nd:
        info['why'] = 'pre (log2 Wlo~ %.1f, need %.1f)' % (info['lWest'], info['lneed'])
        return None
    fac = dict(B=mp.mpf(4), m=mp.mpf(4), o=mp.mpf(4), a=mp.mpf('1.02'), M=mp.mpf('1.02'), q=mp.mpf('1.02'), N=mp.mpf('1.1'), D=mp.mpf('1.05'))
    keys = {106: 'B', 107: 'm', 108: 'o', 109: 'o', 110: 'o', 111: 'o', 112: 'o', 113: 'o', 114: 's', 115: 's', 117: 'a', 118: 'M', 119: 'q',
            120: 'N', 121: 'D', 123: 'D'}
    bad = [0]
    for it in range(rounds):
        bb = int(mp.ceil(up['B'] * fac['B'] * D40)) + 1
        mb = int(mp.floor(up['m'] / fac['m'] * D40)) - 1
        om = int(mp.floor(up['o'] / fac['o'] * D40)) - 1
        alo = int(mp.floor(lo['a'] / fac['a'] * D40)) - 1
        mB = int(mp.ceil(lo['M'] * fac['M'] * D40)) + 1
        qa = int(mp.ceil(lo['q'] * fac['q'] * D40)) + 1
        wNr, wNi, tN = lin_consts(cN, relN, fac['N'])
        wDr, wDi, _ = lin_consts(cD, relD, fac['D'])
        dK = int(mp.ceil((abs(cD) + rD) ** 2 * 2 ** 60 * fac['D'] * SC80)) + 1
        lk = dict(wNr=wNr, wNi=wNi, tN=tN, wDr=wDr, wDi=wDi, tD=0, dK=dK)
        if not G.lowok(alo, sh, bb, om):
            info['why'] = 'lowOK'
            return None
        if min(mb, om, sl, alo, tN) <= 0:
            info['why'] = 'constants'
            return None
        den = (wNr ** 2 + wNi ** 2) * dK
        klo = isqrt_floor((tN ** 2 << 180) // den) - 1 if den > 0 else 0
        while klo > 0 and not klook(klo, lk):
            klo -= 1
        if klo <= 0:
            info['why'] = 'klo'
            return None
        cs = dict(kb=0, ab=0, bb=bb, mb=mb, om=om, sl=sl, sh=sh, klo=klo, alo=alo, mB=mB, qa=qa)
        st2, sl2 = wb_steps3(sgn, cs, lk)
        R = G.run9(KM, O, env, base + st2)
        if R is None:
            info['why'] = 'final flag'
            return None
        gr2, regof2, regs2 = R
        hds = {k: G.hd_of(KM, O, regs2, regof2, k) for k in FM3}
        bad = [k for k in FM3 if not G.TW.sign_ok(S, hds[k], 0)]
        if not bad:
            break
        if any(keys[k] == 's' for k in bad):
            info['why'] = 'atoms s'
            return None
        for kk_ in set(keys[k] for k in bad):
            fac[kk_] *= {'B': 16, 'm': 16, 'o': 16, 'a': 2, 'M': 2, 'q': 2, 'N': mp.mpf('1.3'), 'D': mp.mpf('1.3')}[kk_]
        info['why'] = 'atoms %s after %d rounds' % (sorted(set(keys[k] for k in bad)), it + 1)
        info['bad'] = [(k, [int(x) for x in hds[k][:2]], [int(x) for x in hds[k][3:]]) for k in bad][:4]
    if bad:
        return None
    if not G.lowok(alo, sh, bb, om):
        info['why'] = 'lowOK'
        return None
    lw2 = ('{ exL := %s, shs := %s, rows := [%s], kb := %d, ab := %d, bb := %d, mb := %d, om := %d, sl := %d, sh := %d, '
           'klo := %d, alo := %d, mB := %d, qa := %d }') % (
        G.ilist(gr2['exlist']), json.dumps(gr2['shs']), ', '.join(G.hull([regof2[k]] + list(hds[k])) for k in FM3),
        0, 0, bb, mb, om, sl, sh, klo, alo, mB, qa)
    lkt = '{ wNr := %s, wNi := %s, tN := %d, wDr := %s, wDi := %s, tD := %d, dK := %d }' % (
        G.num(wNr), G.num(wNi), tN, G.num(wDr), G.num(wDi), 0, dK)
    return dict(lw2=lw2, lk=lkt, consts=cs, rounds=it + 1)

FM7 = [(k, 0) for k in FM3 if k != 123] + [(105, 0), (124, 0), (125, 0), (126, 2), (127, 2), (128, 0), (129, 0), (130, 2), (131, 2)]
KEY7 = {106: 'B', 107: 'm', 108: 'o', 109: 'o', 110: 'o', 111: 'o', 112: 'o', 113: 'o', 114: 's', 115: 's', 117: 'a', 118: 'M', 119: 'q',
        120: 'N', 121: 'D', 105: 'A', 124: 'X', 125: 'X', 126: 'X', 127: 'X', 128: 'Y', 129: 'Y', 130: 'Y', 131: 'Y'}

def box_consts(KM, O, regs, regof, gr, k, fac):
    cr, ci_, e_, rr, ri = G.hd_of(KM, O, regs, regof, k)
    sc = mp.mpf(2) ** (-gr['ex'][k] - KM.S)
    X = int(mp.ceil((abs(mp.mpf(cr)) + mp.mpf(rr)) * sc * fac * SC80)) + 1
    Y = int(mp.ceil((abs(mp.mpf(ci_)) + mp.mpf(ri)) * sc * fac * SC80)) + 1
    return X, Y

def wb_steps7(sgn, cs, lk, ub):
    st, sl = wb_steps3(sgn, cs, lk)
    V = G.V
    st = st + [G.ce(124, ['sub', ['cst', ub['XN'], 0], V(90)]), G.ce(125, ['add', ['cst', ub['XN'], 0], V(90)]),
               G.ce(126, ['sub', ['cst', 0, ub['YN']], V(90)]), G.ce(127, ['add', ['cst', 0, ub['YN']], V(90)]),
               G.ce(128, ['sub', ['cst', ub['XD'], 0], V(91)]), G.ce(129, ['add', ['cst', ub['XD'], 0], V(91)]),
               G.ce(130, ['sub', ['cst', 0, ub['YD']], V(91)]), G.ce(131, ['add', ['cst', 0, ub['YD']], V(91)])]
    return st, sl

def klook7(klo, lk, ub):
    return lk['tN'] > 0 and klo ** 2 * (lk['wNr'] ** 2 + lk['wNi'] ** 2) * (ub['XD'] ** 2 + ub['YD'] ** 2) <= lk['tN'] ** 2 * 2 ** 200

def wstage_k5v7(KM, O, env, path, sgn, info, rounds=5):
    S = KM.S
    base = G.dfm_steps(sgn)
    st0, sl0 = G.wb_steps(sgn, 0, 0, 0, 0, 0, 0, 0, low=(0, 0, 0, 0))
    st0 = renorm4(st0)
    R = G.run9(KM, O, env, base + st0)
    if R is None:
        info['why'] = 'probe flag'
        return None
    gr, regof, regs = R
    g = lambda k: G.abs_iv(KM, O, regs, regof, gr, k)

    def cen(k):
        cr, ci_, e_, rr, ri = G.hd_of(KM, O, regs, regof, k)
        sc = mp.mpf(2) ** (-gr['ex'][k] - S)
        return mp.mpc(cr, ci_) * sc, mp.sqrt(mp.mpf(rr) ** 2 + mp.mpf(ri) ** 2) * sc
    cN, rN = cen(90)
    cD, rD = cen(91)
    relN = rN / abs(cN) if abs(cN) > 0 else mp.inf
    relD = rD / abs(cD) if abs(cD) > 0 else mp.inf
    info.update(relN=float(relN), relD=float(relD), lcN=float(mp.log(abs(cN), 2)) if abs(cN) > 0 else None,
                lcD=float(mp.log(abs(cD), 2)) if abs(cD) > 0 else None)
    if relN >= mp.mpf('0.9') or relD >= mp.mpf('0.95'):
        info['why'] = 'rel N %.2f D %.2f' % (float(relN), float(relD))
        return None
    an, bn, n5, Gt = g(sl0['n5yh']), g(sl0['Bn']), g(25), g(sl0['Gt'])
    q = g(97)
    oms = [g(k)[0] for k in sl0['om']]
    if Gt[0] <= 0 or n5[0] <= 0 or min(oms) <= 0 or an[0] <= 0:
        info['why'] = 'bounds an %s G %s n5 %s' % tuple(mp.nstr(x, 2) for x in (an[0], Gt[0], n5[0]))
        return None
    c0, _, _, r0, _ = G.F.hull_data(KM, env[2])
    s_lo, s_hi = (c0 - r0) * mp.mpf(2) ** (-S), (c0 + r0) * mp.mpf(2) ** (-S)
    if s_lo <= 0:
        info['why'] = 's range'
        return None
    up = dict(B=bn[1] / Gt[0] ** 2, m=n5[0] / Gt[1], o=min(oms), A=an[1] / Gt[0] ** 2)
    lo = dict(a=an[0] / Gt[1] ** 2, M=n5[1] / Gt[0], q=q[1])
    sl = int(mp.floor(s_lo * D40)) - 1
    sh = int(mp.ceil(s_hi * D40)) + 1

    klo_f = (1 - relN) * abs(cN) / (abs(cD) + rD) / 2 ** 20
    S1f = mp.mpf(sh) / D40
    flo = (lo['a'] * mp.mpf('0.9306') / S1f - S1f ** 2 * up['B'] * mp.mpf('1.155')) / ((1 + S1f ** 6) * (1 + lo['q']) ** 2)
    nd = need_f(sl, sh)
    if flo <= 0 or nd is None:
        info['why'] = 'pre flo %s' % mp.nstr(flo, 3)
        return None
    west = (klo_f * flo) ** 3 / lo['M'] ** 4
    info.update(lWest=float(mp.log(west, 2)), lneed=float(mp.log(nd, 2)))
    if west < 2 * nd:
        info['why'] = 'pre (log2 Wlo~ %.1f, need %.1f)' % (info['lWest'], info['lneed'])
        return None
    fac = dict(B=mp.mpf(4), m=mp.mpf(4), o=mp.mpf(4), a=mp.mpf('1.02'), M=mp.mpf('1.02'), q=mp.mpf('1.02'), N=mp.mpf('1.1'), D=mp.mpf('1.05'),
               A=mp.mpf(4), X=mp.mpf('1.25'), Y=mp.mpf('1.05'))
    bad = [0]
    for it in range(rounds):
        bb = int(mp.ceil(up['B'] * fac['B'] * D40)) + 1
        mb = int(mp.floor(up['m'] / fac['m'] * D40)) - 1
        om = int(mp.floor(up['o'] / fac['o'] * D40)) - 1
        alo = int(mp.floor(lo['a'] / fac['a'] * D40)) - 1
        mB = int(mp.ceil(lo['M'] * fac['M'] * D40)) + 1
        qa = int(mp.ceil(lo['q'] * fac['q'] * D40)) + 1
        ab = int(mp.ceil(up['A'] * fac['A'] * D40)) + 1
        if not G.lowok(alo, sh, bb, om):
            info['why'] = 'lowOK'
            return None
        wNr, wNi, tN = lin_consts(cN, relN, fac['N'])
        wDr, wDi, _ = lin_consts(cD, relD, fac['D'])
        XN, YN = box_consts(KM, O, regs, regof, gr, 90, fac['X'])
        XD, YD = box_consts(KM, O, regs, regof, gr, 91, fac['Y'])
        lk = dict(wNr=wNr, wNi=wNi, tN=tN, wDr=wDr, wDi=wDi, tD=0, dK=0)
        ub = dict(XN=XN, YN=YN, kh=0, XD=XD, YD=YD)
        if min(mb, om, sl, alo, tN) <= 0:
            info['why'] = 'constants'
            return None
        den = (wNr ** 2 + wNi ** 2) * (XD ** 2 + YD ** 2)
        klo = isqrt_floor((tN ** 2 << 200) // den) if den > 0 else 0
        while klo > 0 and not klook7(klo, lk, ub):
            klo -= 1
        if klo <= 0:
            info['why'] = 'klo'
            return None
        cs = dict(kb=0, ab=ab, bb=bb, mb=mb, om=om, sl=sl, sh=sh, klo=klo, alo=alo, mB=mB, qa=qa)
        st2, sl2 = wb_steps7(sgn, cs, lk, ub)
        R = G.run9(KM, O, env, base + st2)
        if R is None:
            info['why'] = 'final flag'
            return None
        gr2, regof2, regs2 = R
        hds = {k: G.hd_of(KM, O, regs2, regof2, k) for k, _ in FM7}
        bad = [k for k, kd in FM7 if not G.TW.sign_ok(S, hds[k], kd)]
        if not bad:
            break
        if any(KEY7[k] == 's' for k in bad):
            info['why'] = 'atoms s'
            return None
        for kk_ in set(KEY7[k] for k in bad):
            fac[kk_] *= {'B': 16, 'm': 16, 'o': 16, 'a': 2, 'M': 2, 'q': 2, 'N': mp.mpf('1.3'), 'D': mp.mpf('1.3'), 'A': 4, 'X': 2, 'Y': 2}[kk_]
        info['why'] = 'atoms %s after %d rounds' % (sorted(set(KEY7[k] for k in bad)), it + 1)
        info['bad'] = [(k, [int(x) for x in hds[k][:2]], [int(x) for x in hds[k][3:]]) for k in bad][:4]
    if bad:
        return None
    lw2 = ('{ exL := %s, shs := %s, rows := [%s], kb := %d, ab := %d, bb := %d, mb := %d, om := %d, sl := %d, sh := %d, '
           'klo := %d, alo := %d, mB := %d, qa := %d }') % (
        G.ilist(gr2['exlist']), json.dumps(gr2['shs']), ', '.join(G.hull([regof2[k]] + list(hds[k])) for k, _ in FM7),
        0, ab, bb, mb, om, sl, sh, klo, alo, mB, qa)
    lkt = '{ wNr := %s, wNi := %s, tN := %d, wDr := %s, wDi := %s, tD := %d, dK := %d }' % (
        G.num(wNr), G.num(wNi), tN, G.num(wDr), G.num(wDi), 0, 0)
    ubt = '{ XN := %d, YN := %d, kh := %d, XD := %d, YD := %d }' % (XN, YN, 0, XD, YD)
    return dict(lw2=lw2, lk=lkt, ub=ubt, consts=cs, rounds=it + 1)

def try_k5c(KM, O, env, path, sgn, info):
    t0 = time.time()
    c0s, _, _, r0s, _ = G.F.hull_data(KM, env[2])
    info.update(slo=float((c0s - r0s) * mp.mpf(2) ** (-KM.S)), shi=float((c0s + r0s) * mp.mpf(2) ** (-KM.S)))
    r = wstage_k5v7(KM, O, env, path, sgn, info)
    if r is None:
        return None
    lc = r['consts']
    pk = pick_k5(lc)
    if pk is None:
        info['why'] = 'k5 pick'
        return None
    kk, x0n, wlo, need = pk
    info.update(kk=kk, x0=x0n, lWlo=l2(wlo), lneed=l2(need))
    if not k5ok(lc, kk, x0n):
        info['why'] = 'k5ok (log2 Wlo %s < need %s)' % (info['lWlo'], info['lneed'])
        return None
    info.update(form='k5c', secs=round(time.time() - t0, 2))
    return '.k5 { path := %s, lw := %s, lk := %s, ub := %s, kk := %d, x0 := %d }' % (G.lpath(path), r['lw2'], r['lk'], r['ub'], kk, x0n)

from fractions import Fraction as _Fr
C20 = ['cst', 2 ** 20 * G.SC80, 0]

def rat_steps(k2, s0):
    V = G.V
    m = lambda x, y: ['mul', x, y]
    X = m(m(m(m(m(m(C20, V(35)), V(33)), V(33)), V(33)), m(C20, V(34))), m(C20, V(34)))
    Y = m(m(m(C20, V(36)), m(C20, V(36))), m(C20, V(36)))
    return [G.ce(46, ['sub', m(['cst', k2, 0], X), Y]), G.ce(47, ['sub', V(2), ['cst', s0 * 2 ** 40, 0]])]

def try_r(KM, O, env, path, sgn, info):
    S = KM.S
    c0, _, _, r0, _ = G.F.hull_data(KM, env[2])
    s_lo = (c0 - r0) * mp.mpf(2) ** (-S)
    s0 = int(mp.floor(s_lo * D40)) - 1
    S0q = _Fr(s0, D40)
    if S0q >= _Fr(8, 25):
        st, K = True, _Fr(1)
    elif S0q >= _Fr(3, 10):
        st, K = False, _Fr(15625, 12167)
    else:
        return None
    k2 = -(-(K * K * G.SC80).numerator // (K * K * G.SC80).denominator)
    assert K * K <= _Fr(k2, G.SC80)
    R = G.run9(KM, O, env, G.dfm_steps(sgn) + G.DFX + rat_steps(k2, s0))
    if R is None:
        info['why_r'] = 'flag'
        return None
    gr, regof, regs = R
    h46, h47 = G.hd_of(KM, O, regs, regof, 46), G.hd_of(KM, O, regs, regof, 47)
    if not (G.TW.sign_ok(S, h46, 1) and G.TW.sign_ok(S, h47, 0)):
        info['why_r'] = 'atoms'
        return None
    return '.r { path := %s, exL := %s, shs := %s, rows := [%s], k2 := %d, s0 := %d, st := %s }' % (
        G.lpath(path), G.ilist(gr['exlist']), json.dumps(gr['shs']), ', '.join(G.hull([regof[k]] + list(h)) for k, h in ((46, h46), (47, h47))),
        k2, s0, 'true' if st else 'false')

def try_f(KM, O, env, path, sgn, info):
    S = KM.S
    c0, _, _, r0, _ = G.F.hull_data(KM, env[2])
    if (c0 + r0) * mp.mpf(2) ** (-S) >= 1:
        return None
    R = G.run9(KM, O, env, [G.ce(9, ['sub', G.V(2), ['cst', G.SC80, 0]])])
    if R is None:
        return None
    gr, regof, regs = R
    h9 = G.hd_of(KM, O, regs, regof, 9)
    if not G.TW.sign_ok(S, h9, 1):
        return None
    return '.f { path := %s, exL := %s, shs := %s, rows := [%s] }' % (
        G.lpath(path), G.ilist(gr['exlist']), json.dumps(gr['shs']), G.hull([regof[9]] + list(h9)))

FM8 = [(k, kd) for k, kd in FM7 if k != 117] + [(132, 0)]
KEY8 = dict(KEY7)
KEY8[132] = 'b'

def wb_steps8(sgn, cs, lk, ub):
    st, sl = wb_steps7(sgn, cs, lk, ub)
    V = G.V
    st = st + [G.ce(132, ['sub', ['mul', V(96), ['conj', V(96)]], ['mul', ['cst', ub['blo'] ** 2, 0], ['mul', ['mul', V(39), ['conj', V(39)]], ['mul', V(39), ['conj', V(39)]]]]])]
    return st, sl

def wlo_bq(lc, ub, z1, n1h):
    S0, S1 = Q(lc['sl'], D40), Q(lc['sh'], D40)
    num = Q(z1, D40) * (S0 ** 2 * Q(ub['blo'], D40) - (1 + S1 ** 2) * Q(n1h, D40) * Q(lc['ab'], D40) * ((1 + S1 ** 2) / S0))
    den = (1 + S1 ** 2) * Q(n1h, D40) * ((1 + S1 ** 6) * (1 + Q(lc['qa'], D40)) ** 2)
    return (Q(lc['klo'], D40) * (num / den)) ** 3 / Q(lc['mB'], D40) ** 4

def lowokb(lc, ub, z1, n1h):
    S0, S1, Z1, N1 = Q(lc['sl'], D40), Q(lc['sh'], D40), Q(z1, D40), Q(n1h, D40)
    return (lc['sl'] > 0 and lc['sh'] > 0 and lc['om'] > 0 and Z1 ** 2 <= 1 + S0 ** 4 + S0 ** 8 and 1 - S0 ** 2 + S1 ** 4 <= N1 ** 2 and
            S0 ** 2 * Q(ub['blo'], D40) - (1 + S1 ** 2) * N1 * Q(lc['ab'], D40) * ((1 + S1 ** 2) / S0) > 0)

def k5okb(lc, ub, z1, n1h, kk, x0n):
    S0, X0, K = Q(lc['sl'], D40), Q(x0n, X20), Q(kk, 1000)
    wlo = wlo_bq(lc, ub, z1, n1h)
    ok = (S0 > 0 and X0 > 0 and X0 ** 3 * (1 + X0) * (1 + S0 ** 2) ** 3 <= wlo * (S0 ** 2) ** 6 and Q(EN, ED) ** 3 * 8 * (1 + X0) < K * X0 ** 3)
    return ok and any(lo <= S0 and K <= Kr for lo, Kr in KTAB)

def pick_k5b(lc):
    S0 = Q(lc['sl'], D40)
    Ks = [Kr for lo, Kr in KTAB if lo <= S0]
    if not Ks or S0 <= 0:
        return None
    K = max(Ks)
    kk = int(K * 1000)
    c1 = Q(EN, ED) ** 3 * 8
    f = lambda n: Q(kk, 1000) * Q(n, X20) ** 3 - c1 * (1 + Q(n, X20))
    lo_, hi_ = 0, 16 * X20
    if f(hi_) <= 0:
        return None
    while hi_ - lo_ > 1:
        mid = (lo_ + hi_) // 2
        if f(mid) > 0:
            hi_ = mid
        else:
            lo_ = mid
    return kk, hi_

def try_k5b(KM, O, env, path, sgn, info, rounds=5):
    S = KM.S
    base = G.dfm_steps(sgn)
    st0, sl0 = G.wb_steps(sgn, 0, 0, 0, 0, 0, 0, 0, low=(0, 0, 0, 0))
    st0 = renorm4(st0)
    R = G.run9(KM, O, env, base + st0)
    if R is None:
        info['why'] = 'probe flag'
        return None
    gr, regof, regs = R
    g = lambda k: G.abs_iv(KM, O, regs, regof, gr, k)

    def cen(k):
        cr, ci_, e_, rr, ri = G.hd_of(KM, O, regs, regof, k)
        sc = mp.mpf(2) ** (-gr['ex'][k] - S)
        return mp.mpc(cr, ci_) * sc, mp.sqrt(mp.mpf(rr) ** 2 + mp.mpf(ri) ** 2) * sc
    cN, rN = cen(90)
    cD, rD = cen(91)
    relN = rN / abs(cN) if abs(cN) > 0 else mp.inf
    relD = rD / abs(cD) if abs(cD) > 0 else mp.inf
    if relN >= mp.mpf('0.9') or relD >= mp.mpf('0.95'):
        info['why'] = 'rel N %.2f D %.2f' % (float(relN), float(relD))
        return None
    an, bn, n5, Gt, q = g(sl0['n5yh']), g(sl0['Bn']), g(25), g(sl0['Gt']), g(97)
    oms = [g(k)[0] for k in sl0['om']]
    if Gt[0] <= 0 or n5[0] <= 0 or min(oms) <= 0 or bn[0] <= 0:
        info['why'] = 'bounds B %s G %s n5 %s' % tuple(mp.nstr(x, 2) for x in (bn[0], Gt[0], n5[0]))
        return None
    c0, _, _, r0, _ = G.F.hull_data(KM, env[2])
    s_lo, s_hi = (c0 - r0) * mp.mpf(2) ** (-S), (c0 + r0) * mp.mpf(2) ** (-S)
    if s_lo <= 0:
        info['why'] = 's range'
        return None
    up = dict(B=bn[1] / Gt[0] ** 2, m=n5[0] / Gt[1], o=min(oms), A=an[1] / Gt[0] ** 2)
    lo = dict(M=n5[1] / Gt[0], q=q[1], b=bn[0] / Gt[1] ** 2)
    sl = int(mp.floor(s_lo * D40)) - 1
    sh = int(mp.ceil(s_hi * D40)) + 1
    S0q, S1q = Q(sl, D40), Q(sh, D40)
    z1 = isqrt_floor(int((1 + S0q ** 4 + S0q ** 8) * D40 ** 2))
    while z1 > 0 and not Q(z1, D40) ** 2 <= 1 + S0q ** 4 + S0q ** 8:
        z1 -= 1
    n1h = isqrt_floor(int((1 - S0q ** 2 + S1q ** 4) * D40 ** 2)) + 1
    while not 1 - S0q ** 2 + S1q ** 4 <= Q(n1h, D40) ** 2:
        n1h += 1
    pk = pick_k5b(dict(sl=sl))
    if pk is None:
        info['why'] = 'k5 pick'
        return None
    kk, x0n = pk
    fac = dict(B=mp.mpf(4), m=mp.mpf(4), o=mp.mpf(4), M=mp.mpf('1.02'), q=mp.mpf('1.02'), N=mp.mpf('1.1'), D=mp.mpf('1.05'),
               A=mp.mpf('1.5'), X=mp.mpf('1.25'), Y=mp.mpf('1.05'), b=mp.mpf('1.02'))
    bad = [0]
    for it in range(rounds):
        bb = int(mp.ceil(up['B'] * fac['B'] * D40)) + 1
        mb = int(mp.floor(up['m'] / fac['m'] * D40)) - 1
        om = int(mp.floor(up['o'] / fac['o'] * D40)) - 1
        mB = int(mp.ceil(lo['M'] * fac['M'] * D40)) + 1
        qa = int(mp.ceil(lo['q'] * fac['q'] * D40)) + 1
        abmax = mp.mpf('0.1') * (mp.mpf(sl) / D40) ** 2 * lo['b'] / fac['b'] / ((1 + (mp.mpf(sh) / D40) ** 2) * (mp.mpf(n1h) / D40) * ((1 + (mp.mpf(sh) / D40) ** 2) / (mp.mpf(sl) / D40)))
        ab = int(mp.floor(abmax * D40))
        if ab <= int(mp.ceil(up['A'] * D40)):
            info['why'] = 'A not small'
            return None
        blo = int(mp.floor(lo['b'] / fac['b'] * D40)) - 1
        wNr, wNi, tN = lin_consts(cN, relN, fac['N'])
        wDr, wDi, _ = lin_consts(cD, relD, fac['D'])
        XN, YN = box_consts(KM, O, regs, regof, gr, 90, fac['X'])
        XD, YD = box_consts(KM, O, regs, regof, gr, 91, fac['Y'])
        lk = dict(wNr=wNr, wNi=wNi, tN=tN, wDr=wDr, wDi=wDi, tD=0, dK=0)
        ub = dict(XN=XN, YN=YN, kh=0, XD=XD, YD=YD, blo=blo)
        if min(mb, om, sl, tN, blo) <= 0:
            info['why'] = 'constants'
            return None
        den = (wNr ** 2 + wNi ** 2) * (XD ** 2 + YD ** 2)
        klo = isqrt_floor((tN ** 2 << 200) // den) if den > 0 else 0
        while klo > 0 and not klook7(klo, lk, ub):
            klo -= 1
        if klo <= 0:
            info['why'] = 'klo'
            return None
        cs = dict(kb=0, ab=ab, bb=bb, mb=mb, om=om, sl=sl, sh=sh, klo=klo, alo=0, mB=mB, qa=qa)
        if not lowokb(cs, ub, z1, n1h):
            info['why'] = 'lowOKB'
            return None
        if not k5okb(cs, ub, z1, n1h, kk, x0n):
            wl = wlo_bq(cs, ub, z1, n1h)
            info['why'] = 'k5okB (log2 WloB %.2f)' % (float(mp.log(mp.mpf(wl.numerator) / wl.denominator, 2)) if wl > 0 else -999)
            return None
        st2, sl2 = wb_steps8(sgn, cs, lk, ub)
        R = G.run9(KM, O, env, base + st2)
        if R is None:
            info['why'] = 'final flag'
            return None
        gr2, regof2, regs2 = R
        hds = {k: G.hd_of(KM, O, regs2, regof2, k) for k, _ in FM8}
        bad = [k for k, kd in FM8 if not G.TW.sign_ok(S, hds[k], kd)]
        if not bad:
            break
        if any(KEY8[k] == 's' for k in bad):
            info['why'] = 'atoms s'
            return None
        for kk_ in set(KEY8[k] for k in bad):
            fac[kk_] *= {'B': 16, 'm': 16, 'o': 16, 'M': 2, 'q': 2, 'N': mp.mpf('1.3'), 'D': mp.mpf('1.3'), 'A': 2, 'X': 2, 'Y': 2, 'b': 2,
                         'a': 2}.get(kk_, 2)
        info['why'] = 'atoms %s after %d rounds' % (sorted(set(KEY8[k] for k in bad)), it + 1)
        info['bad'] = [(k, [int(x) for x in hds[k][:3]], [int(x) for x in hds[k][3:]]) for k in bad][:3]
    if bad:
        return None
    lw2 = ('{ exL := %s, shs := %s, rows := [%s], kb := %d, ab := %d, bb := %d, mb := %d, om := %d, sl := %d, sh := %d, '
           'klo := %d, alo := %d, mB := %d, qa := %d }') % (
        G.ilist(gr2['exlist']), json.dumps(gr2['shs']), ', '.join(G.hull([regof2[k]] + list(hds[k])) for k, _ in FM8),
        0, ab, bb, mb, om, sl, sh, klo, 0, mB, qa)
    lkt = '{ wNr := %s, wNi := %s, tN := %d, wDr := %s, wDi := %s, tD := %d, dK := %d }' % (G.num(wNr), G.num(wNi), tN, G.num(wDr), G.num(wDi), 0, 0)
    ubt = '{ XN := %d, YN := %d, kh := %d, XD := %d, YD := %d, blo := %d }' % (XN, YN, 0, XD, YD, blo)
    info.update(form='k5b')
    return '.kb { path := %s, lw := %s, lk := %s, ub := %s, z1 := %d, n1h := %d, kk := %d, x0 := %d }' % (G.lpath(path), lw2, lkt, ubt, z1, n1h, kk, x0n)

def wb_steps9(sgn, cs, lk, ub):
    st, sl = wb_steps8(sgn, cs, lk, ub)
    V = G.V
    st = st + [G.ce(133, ['mul', V(95), V(43)]), G.ce(134, ['mul', V(133), V(43)]),
               G.ce(135, ['sub', ['cst', ub['XA'], 0], V(134)]), G.ce(136, ['add', ['cst', ub['XA'], 0], V(134)]),
               G.ce(137, ['sub', ['cst', 0, ub['YA']], V(134)]), G.ce(138, ['add', ['cst', 0, ub['YA']], V(134)])]
    return st, sl

FM9 = [(k, kd) for k, kd in FM8 if k != 105] + [(135, 0), (136, 0), (137, 2), (138, 2)]
KEY9 = dict(KEY8)
for _k in (135, 136, 137, 138):
    KEY9[_k] = 'P'

def lowokb9(lc, ub, z1, n1h):
    return lowokb(lc, ub, z1, n1h) and ub['XA'] ** 2 + ub['YA'] ** 2 <= lc['ab'] ** 2 * 2 ** 80

def try_k5b9(KM, O, env, path, sgn, info, rounds=5):
    S = KM.S
    base = G.dfm_steps(sgn)
    st0, sl0 = G.wb_steps(sgn, 0, 0, 0, 0, 0, 0, 0, low=(0, 0, 0, 0))
    st0 = renorm4(st0) + [G.ce(120, ['mul', G.V(95), G.V(43)]), G.ce(121, ['mul', G.V(120), G.V(43)])]
    R = G.run9(KM, O, env, base + st0)
    if R is None:
        info['why'] = 'probe flag'
        return None
    gr, regof, regs = R
    g = lambda k: G.abs_iv(KM, O, regs, regof, gr, k)

    def cen(k):
        cr, ci_, e_, rr, ri = G.hd_of(KM, O, regs, regof, k)
        sc = mp.mpf(2) ** (-gr['ex'][k] - S)
        return mp.mpc(cr, ci_) * sc, mp.sqrt(mp.mpf(rr) ** 2 + mp.mpf(ri) ** 2) * sc
    cN, rN = cen(90)
    cD, rD = cen(91)
    relN = rN / abs(cN) if abs(cN) > 0 else mp.inf
    relD = rD / abs(cD) if abs(cD) > 0 else mp.inf
    if relN >= mp.mpf('0.9') or relD >= mp.mpf('0.95'):
        info['why'] = 'rel N %.2f D %.2f' % (float(relN), float(relD))
        return None
    an, bn, n5, Gt, q = g(sl0['n5yh']), g(sl0['Bn']), g(25), g(sl0['Gt']), g(97)
    oms = [g(k)[0] for k in sl0['om']]
    if Gt[0] <= 0 or n5[0] <= 0 or min(oms) <= 0 or bn[0] <= 0:
        info['why'] = 'bounds B %s G %s n5 %s' % tuple(mp.nstr(x, 2) for x in (bn[0], Gt[0], n5[0]))
        return None
    c0, _, _, r0, _ = G.F.hull_data(KM, env[2])
    s_lo, s_hi = (c0 - r0) * mp.mpf(2) ** (-S), (c0 + r0) * mp.mpf(2) ** (-S)
    if s_lo <= 0:
        info['why'] = 's range'
        return None
    up = dict(B=bn[1] / Gt[0] ** 2, m=n5[0] / Gt[1], o=min(oms), A=an[1] / Gt[0] ** 2)
    lo = dict(M=n5[1] / Gt[0], q=q[1], b=bn[0] / Gt[1] ** 2)
    sl = int(mp.floor(s_lo * D40)) - 1
    sh = int(mp.ceil(s_hi * D40)) + 1
    S0q, S1q = Q(sl, D40), Q(sh, D40)
    z1 = isqrt_floor(int((1 + S0q ** 4 + S0q ** 8) * D40 ** 2))
    while z1 > 0 and not Q(z1, D40) ** 2 <= 1 + S0q ** 4 + S0q ** 8:
        z1 -= 1
    n1h = isqrt_floor(int((1 - S0q ** 2 + S1q ** 4) * D40 ** 2)) + 1
    while not 1 - S0q ** 2 + S1q ** 4 <= Q(n1h, D40) ** 2:
        n1h += 1
    pk = pick_k5b(dict(sl=sl))
    if pk is None:
        info['why'] = 'k5 pick'
        return None
    kk, x0n = pk
    fac = dict(B=mp.mpf(4), m=mp.mpf(4), o=mp.mpf(4), M=mp.mpf('1.02'), q=mp.mpf('1.02'), N=mp.mpf('1.1'), D=mp.mpf('1.05'),
               A=mp.mpf('1.5'), X=mp.mpf('1.25'), Y=mp.mpf('1.05'), b=mp.mpf('1.02'), P=mp.mpf('1.25'))
    bad = [0]
    for it in range(rounds):
        bb = int(mp.ceil(up['B'] * fac['B'] * D40)) + 1
        mb = int(mp.floor(up['m'] / fac['m'] * D40)) - 1
        om = int(mp.floor(up['o'] / fac['o'] * D40)) - 1
        mB = int(mp.ceil(lo['M'] * fac['M'] * D40)) + 1
        qa = int(mp.ceil(lo['q'] * fac['q'] * D40)) + 1
        XA, YA = box_consts(KM, O, regs, regof, gr, 121, fac['P'])
        ab = isqrt_floor(XA ** 2 + YA ** 2) // 2 ** 40 + 2
        while not XA ** 2 + YA ** 2 <= ab ** 2 * 2 ** 80:
            ab += 1
        blo = int(mp.floor(lo['b'] / fac['b'] * D40)) - 1
        wNr, wNi, tN = lin_consts(cN, relN, fac['N'])
        wDr, wDi, _ = lin_consts(cD, relD, fac['D'])
        XN, YN = box_consts(KM, O, regs, regof, gr, 90, fac['X'])
        XD, YD = box_consts(KM, O, regs, regof, gr, 91, fac['Y'])
        lk = dict(wNr=wNr, wNi=wNi, tN=tN, wDr=wDr, wDi=wDi, tD=0, dK=0)
        ub = dict(XN=XN, YN=YN, kh=0, XD=XD, YD=YD, blo=blo, XA=XA, YA=YA)
        if min(mb, om, sl, tN, blo) <= 0:
            info['why'] = 'constants'
            return None
        den = (wNr ** 2 + wNi ** 2) * (XD ** 2 + YD ** 2)
        klo = isqrt_floor((tN ** 2 << 200) // den) if den > 0 else 0
        while klo > 0 and not klook7(klo, lk, ub):
            klo -= 1
        if klo <= 0:
            info['why'] = 'klo'
            return None
        cs = dict(kb=0, ab=ab, bb=bb, mb=mb, om=om, sl=sl, sh=sh, klo=klo, alo=0, mB=mB, qa=qa)
        if not lowokb9(cs, ub, z1, n1h):
            info['why'] = 'lowOKB'
            return None
        if not k5okb(cs, ub, z1, n1h, kk, x0n):
            wl = wlo_bq(cs, ub, z1, n1h)
            info['why'] = 'k5okB (log2 WloB %.2f)' % (float(mp.log(mp.mpf(wl.numerator) / wl.denominator, 2)) if wl > 0 else -999)
            return None
        st2, sl2 = wb_steps9(sgn, cs, lk, ub)
        R = G.run9(KM, O, env, base + st2)
        if R is None:
            info['why'] = 'final flag'
            return None
        gr2, regof2, regs2 = R
        hds = {k: G.hd_of(KM, O, regs2, regof2, k) for k, _ in FM9}
        bad = [k for k, kd in FM9 if not G.TW.sign_ok(S, hds[k], kd)]
        if not bad:
            break
        if any(KEY9[k] == 's' for k in bad):
            info['why'] = 'atoms s'
            return None
        for kk_ in set(KEY9[k] for k in bad):
            fac[kk_] *= {'B': 16, 'm': 16, 'o': 16, 'M': 2, 'q': 2, 'N': mp.mpf('1.3'), 'D': mp.mpf('1.3'), 'A': 2, 'X': 2, 'Y': 2, 'b': 2,
                         'a': 2}.get(kk_, 2)
        info['why'] = 'atoms %s after %d rounds' % (sorted(set(KEY9[k] for k in bad)), it + 1)
        info['bad'] = [(k, [int(x) for x in hds[k][:3]], [int(x) for x in hds[k][3:]]) for k in bad][:3]
    if bad:
        return None
    lw2 = ('{ exL := %s, shs := %s, rows := [%s], kb := %d, ab := %d, bb := %d, mb := %d, om := %d, sl := %d, sh := %d, '
           'klo := %d, alo := %d, mB := %d, qa := %d }') % (
        G.ilist(gr2['exlist']), json.dumps(gr2['shs']), ', '.join(G.hull([regof2[k]] + list(hds[k])) for k, _ in FM9),
        0, ab, bb, mb, om, sl, sh, klo, 0, mB, qa)
    lkt = '{ wNr := %s, wNi := %s, tN := %d, wDr := %s, wDi := %s, tD := %d, dK := %d }' % (G.num(wNr), G.num(wNi), tN, G.num(wDr), G.num(wDi), 0, 0)
    ubt = '{ XN := %d, YN := %d, kh := %d, XD := %d, YD := %d, blo := %d, XA := %d, YA := %d }' % (XN, YN, 0, XD, YD, blo, XA, YA)
    info.update(form='k5b9')
    return '.kb { path := %s, lw := %s, lk := %s, ub := %s, z1 := %d, n1h := %d, kk := %d, x0 := %d }' % (G.lpath(path), lw2, lkt, ubt, z1, n1h, kk, x0n)

SH = 64
_KW = {}

def wide_kit():
    if 'K' not in _KW:
        _KW['K'] = G.T.mk_kit(int(KMD), 128, 512)
        _KW['O'] = G.C.rops(_KW['K'])
    return _KW['K'], _KW['O']

def pwide(Ks, Kd, x, sh=SH):
    dg = G.T.digits(Ks, x)
    v = 0
    for t in G.T.monos(Kd.L.D):
        v += (dg.get(t, 0) << sh) << (Kd.L.w * G.T.pexp(Kd.L, t))
    return G.T.PM(v, x.e << sh, x.bd << sh)

def env_wide(KM, KW, env):
    return [(pwide(KM, KW, z[0]), pwide(KM, KW, z[1])) for z in env]

def uv_steps(ub):
    V, ce = G.V, G.ce
    ONE, TWO, THREE = ['cst', G.SC80, 0], ['cst', 2 * G.SC80, 0], ['cst', 3 * G.SC80, 0]
    return [ce(139, ['mul', V(2), V(2)]), ce(140, ['mul', V(139), V(139)]), ce(141, ['mul', V(140), V(139)]),
            ce(142, ['add', ONE, V(139)]), ce(143, ['mul', V(142), V(142)]), ce(144, ['mul', V(143), V(142)]),
            ce(145, ['mul', V(134), V(134)]), ce(146, ['mul', V(96), V(43)]), ce(147, ['mul', V(146), V(43)]),
            ce(148, ['mul', V(147), V(147)]), ce(149, ['mul', V(144), V(145)]), ce(150, ['mul', V(141), V(148)]),
            ce(151, ['sub', ['add', TWO, ['mul', TWO, V(141)]], ['mul', THREE, ['add', V(139), V(140)]]]),
            ce(152, ['mul', THREE, ['sub', V(139), V(140)]]),
            ce(153, ['sub', ['mul', V(149), V(151)], ['mul', TWO, V(150)]]),
            ce(154, ['mul', V(152), V(149)]),
            ce(155, ['sub', V(153), ['cst', ub['uRl'], 0]]), ce(156, ['sub', ['cst', ub['uRh'], 0], V(153)]),
            ce(157, ['sub', V(153), ['cst', 0, ub['uIl']]]), ce(158, ['sub', ['cst', 0, ub['uIh']], V(153)]),
            ce(159, ['sub', V(154), ['cst', ub['vRl'], 0]]), ce(160, ['sub', ['cst', ub['vRh'], 0], V(154)]),
            ce(161, ['sub', V(154), ['cst', 0, ub['vIl']]]), ce(162, ['sub', ['cst', 0, ub['vIh']], V(154)])] + \
        [ce(163 + i, ['sub', ['cst', ub['oh%d' % (i + 1)] ** 2, 0], ['mul', V(98 + i), ['conj', V(98 + i)]]]) for i in range(6)]

def w1_steps():
    V, ce = G.V, G.ce
    ONE = ['cst', G.SC80, 0]
    st = [dict(slot=169, kind='rcp', x=2),
          ce(170, ['mul', V(142), V(169)]),
          ce(171, ['mul', ['mul', V(143), V(134)], V(170)]),
          ce(172, ['mul', V(139), V(147)]),
          ce(173, ['sub', V(171), V(172)]),
          ce(174, ['sub', ['neg', V(171)], V(172)]),
          ce(175, ['sub', ONE, V(140)]),
          ce(176, ['add', ONE, V(10)]),
          ce(177, ['mul', V(176), V(99)]), ce(178, ['mul', V(176), V(98)]),
          ce(179, ['mul', V(11), V(99)]), ce(180, ['mul', V(11), V(98)]),
          dict(slot=181, kind='rcp', x=91),
          ce(182, ['mul', ['cst', 2 ** 60, 0], ['mul', V(90), V(181)]]),
          dict(slot=183, kind='rcp', x=143),
          dict(slot=184, kind='rcp', x=25),
          ce(185, ['mul', V(39), V(184)]),
          ce(186, ['mul', ['mul', V(182), V(175)], V(183)]),
          ce(187, ['mul', ['mul', V(186), V(186)], V(186)]),
          ce(188, ['mul', ['mul', V(185), V(185)], ['mul', V(185), V(185)]]),
          ce(189, ['mul', V(187), V(188)]),
          ce(190, ['mul', V(189), ['mul', ['mul', V(173), V(173)], V(173)]]),
          ce(191, ['mul', V(189), ['mul', ['mul', V(174), V(174)], V(174)]])]
    st += [dict(slot=192 + j, kind='rcp', x=x) for j, x in enumerate((177, 178, 100, 102, 179, 180, 101, 103))]
    st += [ce(200 + j, ['mul', ['mul', ['mul', V(192 + j), V(192 + j)], ['mul', V(192 + j), V(192 + j)]], ['mul', V(192 + j), V(192 + j)]])
           for j in range(8)]
    st += [ce(208 + c, ['mul', V(190 if c < 8 else 191), V(200 + c % 8)]) for c in range(16)]
    return st

UB0 = dict(XN=0, YN=0, kh=0, XD=0, YD=0, blo=0, XA=0, YA=0, uRl=0, uRh=0, uIl=0, uIh=0, vRl=0, vRh=0, vIl=0, vIh=0,
           oh1=0, oh2=0, oh3=0, oh4=0, oh5=0, oh6=0)
CS0 = dict(kb=0, ab=0, bb=0, mb=0, om=0, sl=0, sh=0, klo=0, alo=0, mB=0, qa=0)
LK0 = dict(wNr=0, wNi=0, tN=0, wDr=0, wDi=0, tD=0, dK=0)

def wb_steps10(sgn, cs, lk, ub):
    st, sl = wb_steps9(sgn, cs, lk, ub)
    return st + uv_steps(ub) + w1_steps(), sl

def try_ph(KM, O, env, path, sgn, info):
    KW, OW = wide_kit()
    envw = env_wide(KM, KW, env)
    st2, _ = wb_steps10(sgn, CS0, LK0, UB0)
    R = G.run9(KW, OW, envw, G.dfm_steps(sgn) + st2)
    if R is None:
        info['why'] = 'flag'
        return None
    gr2, regof2, regs2 = R
    S = KW.S
    sg, rows, worst = [], [], None
    for c in range(16):
        hd = G.hd_of(KW, OW, regs2, regof2, 208 + c)
        if G.TW.sign_ok(S, hd, 2):
            sg.append(False)
        elif G.TW.sign_ok(S, hd, 3):
            sg.append(True)
        else:
            cr, ci, e, rr, ri = hd
            q = abs(ci) / ri if ri > 0 else 0.0
            if worst is None or q < worst[1]:
                worst = (c, q)
            sg.append(None)
        rows.append(G.hull([regof2[208 + c]] + list(hd)))
    und = [c for c in range(16) if sg[c] is None]
    if und:
        info['why'] = 'undecided %d (worst label %d, |Im| / rad %.3f)' % (len(und), worst[0], worst[1])
        info['und'] = und
        return None
    lw2 = ('{ exL := %s, shs := %s, rows := [%s], kb := 0, ab := 0, bb := 0, mb := 0, om := 0, sl := 0, sh := 0, '
           'klo := 0, alo := 0, mB := 0, qa := 0 }') % (G.ilist(gr2['exlist']), json.dumps(gr2['shs']), ', '.join(rows))
    info.update(form='ph')
    return ('.ph { path := %s, lw := %s, sg := [%s] }' % (G.lpath(path), lw2, ', '.join('true' if b else 'false' for b in sg)))

FM10 = FM9 + [(155, 0), (156, 0), (157, 2), (158, 2), (159, 0), (160, 0), (161, 2), (162, 2),
              (163, 0), (164, 0), (165, 0), (166, 0), (167, 0), (168, 0)]
KEY10 = dict(KEY9)
for _k in range(155, 163):
    KEY10[_k] = 'U'
for _k in range(163, 169):
    KEY10[_k] = 'H'
sys.path.insert(0, __import__('os').environ['LIBROOT'] + '/part13/py')
import lab10_kit_v1 as LK
import e5_twin_v1 as E5T
BIG = 1 << 200

def uv_box(KM, O, regs, regof, gr, k, fac):
    cr, ci_, e_, rr, ri = G.hd_of(KM, O, regs, regof, k)
    sc = mp.mpf(2) ** (-gr['ex'][k] - KM.S)
    cR, cI, wR, wI = mp.mpf(cr) * sc, mp.mpf(ci_) * sc, mp.mpf(rr) * sc * fac, mp.mpf(ri) * sc * fac
    return (int(mp.floor((cR - wR) * SC80)) - 1, int(mp.ceil((cR + wR) * SC80)) + 1,
            int(mp.floor((cI - wI) * SC80)) - 1, int(mp.ceil((cI + wI) * SC80)) + 1)

def abs_hi(KM, O, regs, regof, gr, k, fac):
    cr, ci_, e_, rr, ri = G.hd_of(KM, O, regs, regof, k)
    sc = mp.mpf(2) ** (-gr['ex'][k] - KM.S)
    x = (abs(mp.mpf(cr)) + mp.mpf(rr)) * sc
    y = (abs(mp.mpf(ci_)) + mp.mpf(ri)) * sc
    return int(mp.ceil(mp.sqrt(x * x + y * y) * fac * D40)) + 1

def qtxt(x):
    x = Q(x)
    return '(%d / %d : ℚ)' % (x.numerator, x.denominator)

def try_kl10(KM, O, env, path, sgn, info, rounds=5, nb=False, e5=False):
    if e5:
        nb = True
    FMX = [x for x in FM10 if x[0] != 132] if nb else FM10
    S = KM.S
    base = G.dfm_steps(sgn)
    st0, sl0 = G.wb_steps(sgn, 0, 0, 0, 0, 0, 0, 0, low=(0, 0, 0, 0))
    st0 = renorm4(st0) + [G.ce(120, ['mul', G.V(95), G.V(43)]), G.ce(121, ['mul', G.V(120), G.V(43)])]
    R = G.run9(KM, O, env, base + st0)
    if R is None:
        info['why'] = 'probe flag'
        return None
    gr, regof, regs = R
    g = lambda k: G.abs_iv(KM, O, regs, regof, gr, k)

    def cen(k):
        cr, ci_, e_, rr, ri = G.hd_of(KM, O, regs, regof, k)
        sc = mp.mpf(2) ** (-gr['ex'][k] - S)
        return mp.mpc(cr, ci_) * sc, mp.sqrt(mp.mpf(rr) ** 2 + mp.mpf(ri) ** 2) * sc
    cN, rN = cen(90)
    cD, rD = cen(91)
    relN = rN / abs(cN) if abs(cN) > 0 else mp.inf
    relD = rD / abs(cD) if abs(cD) > 0 else mp.inf
    info.update(relN=float(relN) if relN != mp.inf else 1e99, relD=float(relD) if relD != mp.inf else 1e99)
    if relN >= mp.mpf('0.9') or relD >= mp.mpf('0.95'):
        info['why'] = 'rel N %.2f D %.2f' % (float(relN), float(relD))
        return None
    an, bn, n5, Gt, q = g(sl0['n5yh']), g(sl0['Bn']), g(25), g(sl0['Gt']), g(97)
    oms = [g(k)[0] for k in sl0['om']]
    if Gt[0] <= 0 or n5[0] <= 0 or min(oms) <= 0 or bn[0] <= 0:
        info['why'] = 'bounds B %s G %s n5 %s' % tuple(mp.nstr(x, 2) for x in (bn[0], Gt[0], n5[0]))
        return None
    c0, _, _, r0, _ = G.F.hull_data(KM, env[2])
    s_lo, s_hi = (c0 - r0) * mp.mpf(2) ** (-S), (c0 + r0) * mp.mpf(2) ** (-S)
    if s_lo <= 0:
        info['why'] = 's range'
        return None
    up = dict(B=bn[1] / Gt[0] ** 2, m=n5[0] / Gt[1], o=min(oms), A=an[1] / Gt[0] ** 2)
    lo = dict(M=n5[1] / Gt[0], q=q[1], b=bn[0] / Gt[1] ** 2)
    sl = int(mp.floor(s_lo * D40)) - 1
    sh = int(mp.ceil(s_hi * D40)) + 1
    info.update(slo=float(s_lo), shi=float(s_hi))
    fac = dict(B=mp.mpf(os.environ.get('KL_FB', '1.05')),
                m=mp.mpf(4), o=mp.mpf(4), M=mp.mpf('1.02'), q=mp.mpf('1.02'), N=mp.mpf('1.1'), D=mp.mpf('1.05'),
               A=mp.mpf('1.5'), X=mp.mpf('1.25'), Y=mp.mpf('1.05'), b=mp.mpf('1.02'), P=mp.mpf('1.25'), U=mp.mpf('1.25'), H=mp.mpf('1.25'))
    if e5:
        en = E5T.en_run2(G, KM, O, env, sgn, info)
        if en is None:
            return None
        entxt, eval_, ensc = en
    bad = [0]
    for it in range(rounds):
        bb = int(mp.ceil(up['B'] * fac['B'] * D40)) + 1
        mb = int(mp.floor(up['m'] / fac['m'] * D40)) - 1
        om = int(mp.floor(up['o'] / fac['o'] * D40)) - 1
        mB = int(mp.ceil(lo['M'] * fac['M'] * D40)) + 1
        qa = int(mp.ceil(lo['q'] * fac['q'] * D40)) + 1
        XA, YA = box_consts(KM, O, regs, regof, gr, 121, fac['P'])
        ab = isqrt_floor(XA ** 2 + YA ** 2) // 2 ** 40 + 2
        while not XA ** 2 + YA ** 2 <= ab ** 2 * 2 ** 80:
            ab += 1
        blo = int(mp.floor(lo['b'] / fac['b'] * D40)) - 1
        if nb:
            blo = max(blo, 0)
        wNr, wNi, tN = lin_consts(cN, relN, fac['N'])
        wDr, wDi, tDv = lin_consts(cD, relD, fac['D'])
        XN, YN = box_consts(KM, O, regs, regof, gr, 90, fac['X'])
        XD, YD = box_consts(KM, O, regs, regof, gr, 91, fac['Y'])
        lk = dict(wNr=wNr, wNi=wNi, tN=tN, wDr=wDr, wDi=wDi, tD=(max(int(tDv), 0) if e5 else 0), dK=0)
        if min(mb, om, sl, tN, blo) <= 0:
            info['why'] = 'constants'
            return None
        den = (wNr ** 2 + wNi ** 2) * (XD ** 2 + YD ** 2)
        klo = isqrt_floor((tN ** 2 << 200) // den) if den > 0 else 0
        ub9 = dict(XN=XN, YN=YN, kh=0, XD=XD, YD=YD, blo=blo, XA=XA, YA=YA)
        while klo > 0 and not klook7(klo, lk, ub9):
            klo -= 1
        if klo <= 0:
            info['why'] = 'klo'
            return None
        cs = dict(kb=0, ab=ab, bb=bb, mb=mb, om=om, sl=sl, sh=sh, klo=klo, alo=0, mB=mB, qa=qa)

        ubA = dict(ub9, uRl=-BIG, uRh=BIG, uIl=-BIG, uIh=BIG, vRl=-BIG, vRh=BIG, vIl=-BIG, vIh=BIG,
                   oh1=1 << 100, oh2=1 << 100, oh3=1 << 100, oh4=1 << 100, oh5=1 << 100, oh6=1 << 100)
        stA, _ = wb_steps10(sgn, cs, lk, ubA)
        RA = G.run9(KM, O, env, base + stA)
        if RA is None:
            info['why'] = 'pass A flag'
            return None
        grA, regofA, regsA = RA
        uRl, uRh, uIl, uIh = uv_box(KM, O, regsA, regofA, grA, 153, fac['U'])
        vRl, vRh, vIl, vIh = uv_box(KM, O, regsA, regofA, grA, 154, fac['U'])
        ohs = [abs_hi(KM, O, regsA, regofA, grA, 98 + i, fac['H']) for i in range(6)]
        ub10 = dict(ub9, uRl=uRl, uRh=uRh, uIl=uIl, uIh=uIh, vRl=vRl, vRh=vRh, vIl=vIl, vIh=vIh,
                    oh1=ohs[0], oh2=ohs[1], oh3=ohs[2], oh4=ohs[3], oh5=ohs[4], oh6=ohs[5])

        lwd = dict(sl=sl, sh=sh, klo=klo, mB=mB, ab=ab, bb=bb, qa=qa, om=om)
        lkd = dict(wNr=wNr, wNi=wNi, tN=tN)
        d, ok, inf2 = LK.build_lab(lwd, lkd, ub10, Q(EN, ED))
        if e5:
            ext, ok5, why5 = E5T.build_e5(dict(lwd, mb=mb), dict(XN=XN, YN=YN), d, lk['tD'], wDr, wDi, eval_, ensc)
            if os.environ.get('KR_E5V3', '0') == '1' and ext is not None:
                E5T.probe_v3(dict(lwd, mb=mb), ub10, d, mb, ext['KH'], float(eval_), info.get('hosts', [(0.0, float('inf'))] * 3), info)
            if not ok5:
                info['why'] = 'e5: ' + why5
                return None
            ok = True
        if not ok:
            w0 = inf2.get('W0', 0)
            info['why'] = 'labOK (L %.3g, log2 W0 %.2f, X0 %.3g)' % (float(d['L']), float(mp.log(mp.mpf(w0.numerator) / w0.denominator, 2)) if w0 > 0 else -999,
                                                                     float(d['X0']))
            return None
        st2, sl2 = wb_steps10(sgn, cs, lk, ub10)
        R = G.run9(KM, O, env, base + st2)
        if R is None:
            info['why'] = 'final flag'
            return None
        gr2, regof2, regs2 = R
        hds = {k: G.hd_of(KM, O, regs2, regof2, k) for k, _ in FMX}
        bad = [k for k, kd in FMX if not G.TW.sign_ok(S, hds[k], kd)]
        if not bad:
            break
        if any(KEY10[k] == 's' for k in bad):
            info['why'] = 'atoms s'
            return None
        for kk_ in set(KEY10[k] for k in bad):
            fac[kk_] *= {'B': 16, 'm': 16, 'o': 16, 'M': 2, 'q': 2, 'N': mp.mpf('1.3'), 'D': mp.mpf('1.3'), 'A': 2, 'X': 2, 'Y': 2, 'b': 2,
                         'a': 2, 'U': 2, 'H': 2}.get(kk_, 2)
        info['why'] = 'atoms %s after %d rounds' % (sorted(set(KEY10[k] for k in bad)), it + 1)
    if bad:
        return None
    if e5:
        lwe = dict(lwd, mb=mb)
        lke = dict(lkd, tD=lk['tD'])
        S0e, S1e = LK.q40(sl), LK.q40(sh)
        envok = (LK.klo_ok10(lwe, lke, ub10) and 0 < sl and 0 < om and ub10['XA'] ** 2 + ub10['YA'] ** 2 <= ab ** 2 * 2 ** 80 and
                 LK.uv_ok(LK.q80(ub10['uRl']), LK.q80(ub10['uRh']), LK.q80(ub10['uIl']), LK.q80(ub10['uIh']), LK.q80(ub10['vRl']),
                          LK.q80(ub10['vRh']), LK.q80(ub10['vIl']), LK.q80(ub10['vIh']), d['lre1'], d['lim1'], d['lre2'], d['lim2'], d['L']) and
                 1 - S0e ** 2 + S1e ** 4 <= d['n1h'] ** 2 and 0 <= d['n1h'] and
                 (1 + S1e ** 2) ** 3 * d['n1h'] ** 3 * LK.q40(ab) ** 2 <= d['xh'] ** 2 * S0e ** 2 and 0 <= d['xh'] and
                 0 < d['xh'] + S1e ** 2 * LK.q40(bb) and
                 0 < lk['tD'] and (XN ** 2 + YN ** 2) * (wDr ** 2 + wDi ** 2) <= ext['KH'] ** 2 * lk['tD'] ** 2 * 2 ** 120 and
                 ext['n1l'] ** 2 <= 1 - S1e ** 2 + S0e ** 4 and 0 < ext['n1l'] and 0 < mb)
        if not envok:
            info['why'] = 'e5 envOK10 recheck'
            return None
    elif not LK.lab_ok10(lwd, lkd, ub10, d):
        info['why'] = 'labOK recheck'
        return None
    lw2 = ('{ exL := %s, shs := %s, rows := [%s], kb := %d, ab := %d, bb := %d, mb := %d, om := %d, sl := %d, sh := %d, '
           'klo := %d, alo := %d, mB := %d, qa := %d }') % (
        G.ilist(gr2['exlist']), json.dumps(gr2['shs']), ', '.join(G.hull([regof2[k]] + list(hds[k])) for k, _ in FMX),
        0, ab, bb, mb, om, sl, sh, klo, 0, mB, qa)
    lkt = '{ wNr := %s, wNi := %s, tN := %d, wDr := %s, wDi := %s, tD := %d, dK := %d }' % (G.num(wNr), G.num(wNi), tN, G.num(wDr), G.num(wDi), lk['tD'], 0)
    ubt = ('{ XN := %d, YN := %d, kh := %d, XD := %d, YD := %d, blo := %d, XA := %d, YA := %d, uRl := %s, uRh := %s, uIl := %s, uIh := %s, '
           'vRl := %s, vRh := %s, vIl := %s, vIh := %s, oh1 := %d, oh2 := %d, oh3 := %d, oh4 := %d, oh5 := %d, oh6 := %d }') % (
        XN, YN, 0, XD, YD, blo, XA, YA, G.num(uRl), G.num(uRh), G.num(uIl), G.num(uIh), G.num(vRl), G.num(vRh), G.num(vIl), G.num(vIh),
        ohs[0], ohs[1], ohs[2], ohs[3], ohs[4], ohs[5])
    dt = '{ n1h := %s, xh := %s, L := %s, lre1 := %s, lim1 := %s, lre2 := %s, lim2 := %s, X0 := %s, Kr := %s, e := %s }' % tuple(
        qtxt(d[k]) for k in ('n1h', 'xh', 'L', 'lre1', 'lim1', 'lre2', 'lim2', 'X0', 'Kr', 'e'))
    info.update(form='kl10', L=float(d['L']), slack=float(inf2['slack']) if inf2.get('slack') else None)
    if e5:
        info.update(form='e5')
        return ('.e5 { path := %s, lw := %s, lk := %s, ub := %s, d := %s, KH := %d, n1l := %s, en := %s, e := %s, chi := %s, w1 := %s, w2 := %s, '
                'q := %s }') % (G.lpath(path), lw2, lkt, ubt, dt, ext['KH'], qtxt(ext['n1l']), entxt, qtxt(eval_), qtxt(ext['chi']),
                                qtxt(ext['w1']), qtxt(ext['w2']), qtxt(ext['q']))
    return '.kl { path := %s, lw := %s, lk := %s, ub := %s, d := %s }' % (G.lpath(path), lw2, lkt, ubt, dt)

def parse_path(ps):
    return [[int(ps[i]), ps[i + 1] == 'h'] for i in range(0, len(ps), 2)]

def main_probeopen():
    nopen = int(os.environ.get('KR_NOPEN', '8'))
    with open(PROBE_OUT, 'a') as fo:
        for fn in PROBE_IN:
            for line in open(fn):
                r = json.loads(line)
                if r.get('ok') or not r.get('open'):
                    continue
                t0 = time.time()
                src, const, lift = r['src'], r['constant'], r['lift']
                ci = const.split('.')[1].rsplit('_', 1)[0]
                if src.startswith('REC:'):
                    rp, rix = src[4:].rsplit(':', 1)
                    dd = json.loads(open(rp).read().splitlines()[1 + int(rix)])
                    c = dict(pc=dd['box']['pc'], h=dd['box']['h'], x0=dd['seed']['x0'], y0=dd['seed']['Y0'], rR=dd['radii']['rR'],
                             rI=dd['radii']['rI'], ctor='rec ' + str(dd.get('part', '')))
                    S, W = 64, 192
                else:
                    (S, W), certs = G.census(src)
                    c = certs[ci]
                KM, O, env0 = G.root_env(c, G.kits(64, 192))
                sgn = 1 if lift == 'A' else -1
                res = []
                for ps in r['open'][:nopen]:
                    env = env0
                    for ax, b in parse_path(ps):
                        env = [G.RT.cres(KM, ax, b, z) for z in env]
                    for kind in KINDS:
                        info = dict(path=ps, kind=kind)
                        t1 = time.time()
                        try:
                            if kind == 'K':
                                KW, OW = wide_kit()
                                t = try_kl10(KW, OW, env_wide(KM, KW, env), parse_path(ps), sgn, info)
                            else:
                                t = try_kl10(KM, O, env, parse_path(ps), sgn, info)
                        except Exception as e:
                            t = None
                            info['why'] = 'exception ' + repr(e)[:160]
                        info.update(ok=t is not None, secs=round(time.time() - t1, 2))
                        res.append(info)
                        print(r['cert'], lift, ps, kind, info['ok'], info.get('why', ''), info['secs'], flush=True)
                fo.write(json.dumps(dict(cert=r['cert'], lift=lift, src=src, constant=const, n_open=len(r['open']), probes=res,
                                         secs=round(time.time() - t0, 2))) + '\n')
                fo.flush()

class Budget(Exception):
    pass

def search(KM, O, env, path, sgn, lift, st, skip5=0):
    nxt = skip5 - 1 if skip5 > 0 else 0
    st['nodes'] += 1
    if st['nodes'] > MAXN:
        raise Budget()
    if st['nodes'] % 25 == 0:
        print('  progress nodes %d depth %d m/l/k %d/%d/%d ktries %d secs %.0f' % (
            st['nodes'], len(path), st['n_m'], st['n_l'], st['n_k'], len(st['ktries']), time.time() - st['t0']), flush=True)
    for kind in KINDS:
        if kind == 'm':
            t = G.try_m(KM, O, env, path, sgn)
        elif kind == 'l':
            t = G.try_l(KM, O, env, path, sgn)
        elif kind == 'f':
            t = try_f(KM, O, env, path, sgn, {})
        elif kind == 'b':
            info = dict(path=''.join('%d%s' % (a, 'h' if b else 'l') for a, b in path), kind=kind)
            t = try_k5b9(KM, O, env, path, sgn, info)
            st['ktries'].append(info)
        elif kind == 'r':
            t = try_r(KM, O, env, path, sgn, {})
        elif kind == 'p':
            info = dict(path=''.join('%d%s' % (a, 'h' if b else 'l') for a, b in path), kind=kind)
            t = try_ph(KM, O, env, path, sgn, info)
            st['ktries'].append(info)
        elif kind == 'B':
            if len(path) < KMIN:
                continue
            info = dict(path=''.join('%d%s' % (a, 'h' if b else 'l') for a, b in path), kind=kind)
            KW, OW = wide_kit()
            t = try_k5b9(KW, OW, env_wide(KM, KW, env), path, sgn, info)
            if t is not None:
                assert t.startswith('.kb ')
                t = '.kbw ' + t[4:]
            st['ktries'].append(info)
        elif kind == 'k':
            if len(path) < KMIN:
                continue
            info = dict(path=''.join('%d%s' % (a, 'h' if b else 'l') for a, b in path), kind=kind)
            t = try_kl10(KM, O, env, path, sgn, info)
            st['ktries'].append(info)
        elif kind == 'e':
            if len(path) < KMIN:
                continue
            info = dict(path=''.join('%d%s' % (a, 'h' if b else 'l') for a, b in path), kind=kind)
            t = try_kl10(KM, O, env, path, sgn, info, e5=True)
            if t is not None:
                assert t.startswith('.e5 ')
            st['ktries'].append(info)
        elif kind in 'nN':
            if len(path) < KMIN:
                continue
            info = dict(path=''.join('%d%s' % (a, 'h' if b else 'l') for a, b in path), kind=kind)
            if kind == 'n':
                t = try_kl10(KM, O, env, path, sgn, info, nb=True)
            else:
                KW, OW = wide_kit()
                t = try_kl10(KW, OW, env_wide(KM, KW, env), path, sgn, info, nb=True)
            if t is not None:
                assert t.startswith('.kl ')
                t = ('.kn ' if kind == 'n' else '.knw ') + t[4:]
            st['ktries'].append(info)
        elif kind == 'K':
            if len(path) < KMIN:
                continue
            info = dict(path=''.join('%d%s' % (a, 'h' if b else 'l') for a, b in path), kind=kind)
            KW, OW = wide_kit()
            t = try_kl10(KW, OW, env_wide(KM, KW, env), path, sgn, info)
            if t is not None:
                t = '.klw ' + t[4:]
            st['ktries'].append(info)
        else:
            if len(path) < KMIN or skip5 > 0:
                continue
            info = dict(path=''.join('%d%s' % (a, 'h' if b else 'l') for a, b in path), kind=kind)
            t = try_k5c(KM, O, env, path, sgn, info)
            st['ktries'].append(info)
            if t is None:
                w = info.get('why', '')
                if w.startswith('pre (') and 'lWest' in info:
                    nxt = max(nxt, int((info['lneed'] + 1 - info['lWest']) // 3))
                elif w.startswith('rel N'):
                    nxt = max(nxt, 2)
        if t is not None:
            st['n_' + ('k' if kind == '5' else kind)] = st.get('n_' + ('k' if kind == '5' else kind), 0) + 1
            st['depth'] = max(st['depth'], len(path))
            return 'L', [t]
    if len(path) >= MAXD:
        st['open'].append(''.join('%d%s' % (a, 'h' if b else 'l') for a, b in path))
        return ('O', []) if CONT else None
    ax = len(path) % 3
    lo = search(KM, O, [G.RT.cres(KM, ax, False, z) for z in env], path + [[ax, False]], sgn, lift, st, nxt)
    if lo is None:
        return None
    hi = search(KM, O, [G.RT.cres(KM, ax, True, z) for z in env], path + [[ax, True]], sgn, lift, st, nxt)
    if hi is None:
        return None
    st['split'] += 1
    return [ax, lo[0], hi[0]], lo[1] + hi[1]

def main_search():
    rows = [ln.rstrip('\n').split('\t') for ln in open(LIFTS) if ln.strip() and not ln.startswith('#')][SHARD::NSHARD]
    with open(OUT, 'a') as fo:
        for f in rows:
            t0 = time.time()
            cert, lift, cls, const, src = f[0], f[1], f[2], f[3], f[15]
            ci = const.split('.')[1].rsplit('_', 1)[0]
            r = dict(cert=cert, lift=lift, cls=cls, constant=const, src=src, maxd=MAXD, maxn=MAXN, km=int(KMD), kinds=KINDS, kmin=KMIN)
            st = dict(nodes=0, split=0, depth=0, open=[], n_m=0, n_l=0, n_k=0, n_r=0, n_f=0, ktries=[], t0=time.time())
            print('LIFT', cert, lift, flush=True)
            try:
                if src.startswith('REC:'):
                    rp, rix = src[4:].rsplit(':', 1)
                    dd = json.loads(open(rp).read().splitlines()[1 + int(rix)])
                    c = dict(pc=dd['box']['pc'], h=dd['box']['h'], x0=dd['seed']['x0'], y0=dd['seed']['Y0'], rR=dd['radii']['rR'],
                             rI=dd['radii']['rI'], ctor='rec ' + str(dd.get('part', '')))
                    S, W = 64, 192
                else:
                    (S, W), certs = G.census(src)
                    c = certs[ci]
                if KITSW[0] != S:
                    sh_ = KITSW[0] - S
                    s_ = lambda q: [int(x) << sh_ for x in q]
                    c = dict(c, pc=s_(c['pc']), h=s_(c['h']), x0=[s_(v) for v in c['x0']], y0=[[s_(w) for w in row] for row in c['y0']],
                             rR=s_(c['rR']), rI=s_(c['rI']))
                r.update(W=W, S=S, kit=list(KITSW), ctor=c.get('ctor', '?'))
                KM, O, env0 = G.root_env(c, G.kits(KITSW[0], KITSW[1]))
                res = search(KM, O, env0, [], 1 if lift == 'A' else -1, lift, st)
                if res is None:
                    r.update(ok=False, why='depth')
                else:
                    if st['open']:
                        r.update(ok=False, why='open %d' % len(st['open']), n_leaves=len(res[1]), n_open=len(st['open']), leaves=res[1])
                    else:
                        r.update(ok=True, tree=G.dt(res[0]), leaves=res[1], n_leaves=len(res[1]))
            except Budget:
                r.update(ok=False, why='nodes')
            except Exception as e:
                import traceback
                r.update(ok=False, why='exception', err=(repr(e)[:200] + ' | ' + traceback.format_exc().replace('\n', ' / ')[-700:]))
            kt = st['ktries']
            r.update(nodes=st['nodes'], n_split=st['split'], depth=st['depth'], n_m=st['n_m'], n_l=st['n_l'], n_k=st['n_k'], n_r=st['n_r'], n_f=st['n_f'], open=st['open'][:32],
                     k_ok=[{k: v for k, v in x.items() if k != 'text'} for x in kt if 'form' in x][:16],
                     k_fail=[x for x in kt if 'form' not in x][:400], n_ktries=len(kt), secs=round(time.time() - t0, 2))
            fo.write(json.dumps(r) + '\n')
            fo.flush()
            print(cert, lift, r.get('ok'), r.get('why', ''), 'm/l/k/r/f', st['n_m'], st['n_l'], st['n_k'], st['n_r'], st['n_f'], 'nodes', st['nodes'], 'depth', st['depth'],
                  'secs', r['secs'], flush=True)

KIT = {160: ('MixTMKitLok160V1', 'MixTMKits5'), 192: ('MixTMKitLok192V1', 'MixTMKitsW192')}

def main_module15():
    assert not os.path.exists(MAN), 'manifest exists'
    man = open(MAN, 'x')
    man.write('module\tcensus_module\tcert\tlift\ttheorem\tn_leaves\tn_m\tn_l\tn_k\tcert_term\tn_r\tn_f\tface\tuseK5\n')
    TY, CK, KL, IM = 'DQ1bBK.DFR15.BLeaf15', 'DQ1bBK.DFR15.bchk15', 'DQ1bBK.DFR15.certCell_kill_DF15', 'DQ1bBK.DFRootV15'
    for fn in RESULTS:
        for ln in open(fn):
            d = json.loads(ln)
            if not d.get('ok'):
                continue
            kmd = d.get('km', 7)
            ns, cterm = d['constant'].split('.')
            cn = cterm.rsplit('_', 1)[0]
            cmod = 'MixTMCensus' + ns[len('MixTMCert'):]
            imp, opn = KIT[d['W']]
            key = '%s_%s_%s%s' % (ns[len('MixTMCert'):], cn, d['lift'], '_face' if FACE else '')
            mod = '%s.%s' % (PKG, key)
            p = os.path.join(OUTSRC, PKG, key + '.lean')
            if os.path.exists(p):
                print('EXISTS', p, flush=True)
                continue
            texts = d['leaves']
            nl = len(texts)
            nk = sum(1 for tx in texts if tx.startswith('.k5') or tx.startswith('.kb'))
            nf = sum(1 for tx in texts if tx.startswith('.f'))
            assert FACE or nf == 0
            usek5 = 'true' if nk > 0 else 'false'
            face = 'true' if FACE else 'false'
            lf = 'false' if d['lift'] == 'A' else 'true'
            cst = 'DQ1bBK.DF.SCi' if d['lift'] == 'A' else '(-DQ1bBK.DF.SCi)'
            q = lambda x: '%s.%s_%s' % (ns, cn, x)
            fchk = CK + ' K12' + ' K%d K8 K%d_lok %s %s %s %s %s.1 %s %d %d %s %s' % (kmd, kmd, q('pc'), q('h'), q('rR'), q('rI'), q('nw'), cst, EN, ED,
                                                                                  face, usek5)
            cell = '(DQ1bBK.DFR.CellDF %s %s)' % (d['constant'], lf)
            hdr = ['import ' + IM, 'import %s' % cmod, 'import %s' % imp, '',
                   'set_option autoImplicit false', 'set_option maxRecDepth 200000', '',
                   '/-! %s (a maker, py/kroot_k5_v12.py): census root tree of %s (%s) lift %s: %d DFMASS + %d LIGHT + %d K5 + %d RATIO + %d OFF-FACE'
                   ' leaves, %d halvings,' % (mod, d['constant'], d['cert'], d['lift'], d['n_m'], d['n_l'], nk, d.get('n_r', 0), nf, d['n_split']),
                   'every leaf computed in the bit-exact TM twin; the whole certificate box (%s).' % KL]
            if FACE:
                hdr += ['FACE way (a maker): the points with rK = 1 and zetap /= 1; CellDF D lf = E0RQ.RC.CellS D lf = E0RQ.RC.CellZ (factCert D).Z',
                        '(factCert D).toPlain lf by rfl. %s' % ('No hypothesis (no K5 leaf).' if nk == 0 else
                                                                 'Hypothesis hU (|EinvG|^3 <= (%d/%d)^3 |bm5|^5) on the face points.' % (EN, ED))]
            else:
                hdr += ['The theorem takes h1 (zetap = 1 killed) and hU (|EinvG|^3 <= (%d/%d)^3 |bm5|^5) of the whole certificate (a maker).' % (EN, ED)]
            hdr += ['Split check: one theorem `c<i>` per %d leaves (its own kernel decide), glued in `chk` by rewriting. Standard axioms only. -/' % CHUNK, '',
                    'namespace %s' % mod, '', 'open MixTM5 MixTMS %s' % opn, '',
                    'def tree : CBL1.DeadNoDc.DT := %s' % d['tree'], '']
            out = hdr
            for i, tx in enumerate(texts):
                out += ['def l%d : %s := %s' % (i, TY, tx)]
            out += ['', 'def leaves : List %s := [%s]' % (TY, ', '.join('l%d' % i for i in range(nl))), '',
                    'theorem hl : %s.length = 3 ∧ %s.1.length = 6 ∧ %s.length = 6 ∧ %s.length = 6 := by decide +kernel' % (q('pc'), q('nw'), q('rR'), q('rI')), '',
                    'set_option maxHeartbeats 0 in',
                    'theorem cov : (CBL1.DeadNoDc.leafPaths tree).all (fun p => leaves.any (fun lf => decide (lf.path = p))) = true := by decide +kernel', '']
            chunks = [list(range(i, min(i + CHUNK, nl))) for i in range(0, nl, CHUNK)]
            lits = ['[%s]' % ', '.join('l%d' % i for i in ch) for ch in chunks]
            for ci_, lt in enumerate(lits):
                out += ['set_option maxHeartbeats 0 in', 'theorem c%d : %s.all (%s) = true := by decide +kernel' % (ci_, lt, fchk)]
            out += ['', 'theorem chk : leaves.all (%s) = true := by' % fchk,
                    '  have e : leaves = %s := rfl' % ' ++ '.join(lits),
                    '  simp only [e, List.all_append, Bool.and_true, Bool.and_self, %s]' % ', '.join('c%d' % ci_ for ci_ in range(len(lits))), '']
            args = '%s K12 K8 K%d K12_lok K%d_lok rfl rfl %s %s %s %s %s.1 hl (fun _ _ _ _ h => h) %s tree leaves cov %d %d %s %s chk' % (
                d['constant'], kmd, kmd, q('pc'), q('h'), q('rR'), q('rI'), q('nw'), lf, EN, ED, face, usek5)
            hU = '‖GBHolder4.EinvG p‖ ^ 3 ≤ (((%d : ℕ) : ℝ) / ((%d : ℕ) : ℝ)) ^ 3 * ‖p.1.bm5‖ ^ 5' % (EN, ED)
            if FACE:
                fset = '(%s ∩ {p | p.2.2.2.2 = 1} ∩ {p | RCF2.zetap p ≠ 1})' % cell
                thm = 'killFace'
                if nk == 0:
                    out += ['/-- **no end at the points of the face rK = 1 with zetap /= 1** of the certificate box of %s, lift %s (no hypothesis) -/' % (
                        d['constant'], d['lift']),
                            'theorem killFace : RG.RestBoxKillAll %s :=' % fset,
                            '  %s %s _ (DQ1bBK.DFR12.face_sub _) (DQ1bBK.DFR12.h1_of_ne _) (fun h => absurd h (by decide)) (fun _ => DQ1bBK.DFR12.face_on _)' % (
                                KL, args), '']
                else:
                    out += ['/-- **no end at the points of the face rK = 1 with zetap /= 1** of the certificate box of %s, lift %s, given hU there -/' % (
                        d['constant'], d['lift']),
                            'theorem killFace (hU : ∀ p ∈ %s, p.1.Rel → C127EBM.MassReal p → %s) : RG.RestBoxKillAll %s :=' % (fset, hU, fset),
                            '  %s %s _ (DQ1bBK.DFR12.face_sub _) (DQ1bBK.DFR12.h1_of_ne _) (fun _ p hp _ => hU p hp) (fun _ => DQ1bBK.DFR12.face_on _)' % (
                                KL, args), '']
            else:
                thm = 'kill'
                out += ['/-- **no end over the whole certificate box of %s, lift %s**, given h1 and hU -/' % (d['constant'], d['lift']),
                        'theorem kill (h1 : RG.RestBoxKillAll {p | p ∈ %s ∧ RCF2.zetap p = 1})' % cell,
                        '    (hU : ∀ p ∈ %s, p.1.Rel → C127EBM.MassReal p → %s) :' % (cell, hU),
                        '    RG.RestBoxKillAll %s :=' % cell,
                        '  %s %s _ (Set.Subset.refl _) h1 (fun _ p hp _ => hU p hp) (fun h => absurd h (by decide))' % (KL, args), '']
            out += ['end %s' % mod, '', '#print axioms %s.%s' % (mod, thm), '']
            os.makedirs(os.path.dirname(p), exist_ok=True)
            fd = os.open(p, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o644)
            os.write(fd, ('\n'.join(out) + '\n').encode())
            os.close(fd)
            man.write('%s\t%s\t%s\t%s\t%s.%s\t%d\t%d\t%d\t%d\t%s\t%d\t%d\t%s\t%s\n' % (mod, cmod, d['cert'], d['lift'], mod, thm, nl, d['n_m'], d['n_l'], nk,
                                                                          d['constant'], d.get('n_r', 0), nf, face, usek5))
            man.flush()
            print(mod, nl, flush=True)
    man.close()

def main_modph1():
    assert not os.path.exists(MAN), 'manifest exists'
    man = open(MAN, 'x')
    man.write('module\tcensus_module\tcert\tlift\ttheorem\tn_leaves\tn_m\tn_ph\tcert_term\n')
    TY, CK, KL, IM = 'DQ1bBK.PH1.PLeaf', 'DQ1bBK.PH1.pchk', 'DQ1bBK.PH1.certCell_kill_ph', 'DQ1bBK.PhLeafV1'
    KWN = 'MixTMKitsS128W512.K7'
    for fn in RESULTS:
        for ln in open(fn):
            d = json.loads(ln)
            if not d.get('ok'):
                continue
            kmd = d.get('km', 7)
            assert kmd == 7, kmd
            ns, cterm = d['constant'].split('.')
            cn = cterm.rsplit('_', 1)[0]
            cmod = 'MixTMCensus' + ns[len('MixTMCert'):]
            imp, opn = KIT[d['W']]
            key = '%s_%s_%s_z1' % (ns[len('MixTMCert'):], cn, d['lift'])
            mod = '%s.%s' % (PKG, key)
            p = os.path.join(OUTSRC, PKG, key + '.lean')
            if os.path.exists(p):
                print('EXISTS', p, flush=True)
                continue
            texts = d['leaves']
            nl = len(texts)
            nph = sum(1 for tx in texts if tx.startswith('.ph'))
            assert all(tx.startswith('.ph') or tx.startswith('.m') for tx in texts)
            lf = 'false' if d['lift'] == 'A' else 'true'
            cst = 'DQ1bBK.DF.SCi' if d['lift'] == 'A' else '(-DQ1bBK.DF.SCi)'
            q = lambda x: '%s.%s_%s' % (ns, cn, x)
            fchk = '%s K12 K%d K8 %s K%d_lok %s_lok %s %s %s %s %s.1 %s' % (CK, kmd, KWN, kmd, KWN, q('pc'), q('h'), q('rR'), q('rI'), q('nw'), cst)
            cell = '(DQ1bBK.DFR.CellDF %s %s)' % (d['constant'], lf)
            out = ['import ' + IM, 'import %s' % cmod, 'import %s' % imp, 'import MixTMKitLokS128W512V1', '',
                   'set_option autoImplicit false', 'set_option maxRecDepth 200000', '',
                   '/-! %s (a maker, py/kroot_ph_v1.py; main LINE 194): census root tree of %s (%s) lift %s for the points with zetap = 1:'
                   ' %d DFMASS + %d PHASE leaves, %d halvings, every leaf computed in the bit-exact TM twin (PHASE leaves: program v10 on the env'
                   ' repacked exactly into MixTMKitsS128W512.K7, DQ1bBK.WD.envWide). Theorem killZ1 = DQ1bBK.PH1.certCell_kill_ph on the whole'
                   ' certificate box. Split check: one theorem `c<i>` per %d leaves. Standard axioms only. -/' % (
                       mod, d['constant'], d['cert'], d['lift'], d['n_m'], nph, d['n_split'], CHUNK), '',
                   'namespace %s' % mod, '', 'open MixTM5 MixTMS %s' % opn, '',
                   'def tree : CBL1.DeadNoDc.DT := %s' % d['tree'], '']
            for i, tx in enumerate(texts):
                out += ['def l%d : %s := %s' % (i, TY, tx)]
            out += ['', 'def leaves : List %s := [%s]' % (TY, ', '.join('l%d' % i for i in range(nl))), '',
                    'theorem hl : %s.length = 3 ∧ %s.1.length = 6 ∧ %s.length = 6 ∧ %s.length = 6 := by decide +kernel' % (q('pc'), q('nw'), q('rR'), q('rI')), '',
                    'set_option maxHeartbeats 0 in',
                    'theorem cov : (CBL1.DeadNoDc.leafPaths tree).all (fun p => leaves.any (fun lf => decide (lf.path = p))) = true := by decide +kernel', '']
            chunks = [list(range(i, min(i + CHUNK, nl))) for i in range(0, nl, CHUNK)]
            lits = ['[%s]' % ', '.join('l%d' % i for i in ch) for ch in chunks]
            for ci_, lt in enumerate(lits):
                out += ['set_option maxHeartbeats 0 in', 'theorem c%d : %s.all (%s) = true := by decide +kernel' % (ci_, lt, fchk)]
            out += ['', 'theorem chk : leaves.all (%s) = true := by' % fchk,
                    '  have e : leaves = %s := rfl' % ' ++ '.join(lits),
                    '  simp only [e, List.all_append, Bool.and_true, Bool.and_self, %s]' % ', '.join('c%d' % ci_ for ci_ in range(len(lits))), '']
            args = '%s K12 K8 K%d %s K12_lok K%d_lok %s_lok rfl rfl DQ1bBK.WD.wideOK_K7 %s %s %s %s %s.1 hl (fun _ _ _ _ h => h) %s tree leaves cov chk' % (
                d['constant'], kmd, KWN, kmd, KWN, q('pc'), q('h'), q('rR'), q('rI'), q('nw'), lf)
            out += ['/-- **no end at the points with zetap = 1** of the certificate box of %s, lift %s (no hypothesis) -/' % (d['constant'], d['lift']),
                    'theorem killZ1 : RG.RestBoxKillAll {p | p ∈ %s ∧ RCF2.zetap p = 1} :=' % cell,
                    '  %s %s _ (Set.Subset.refl _)' % (KL, args), '',
                    'end %s' % mod, '', '#print axioms %s.killZ1' % mod, '']
            os.makedirs(os.path.dirname(p), exist_ok=True)
            fd = os.open(p, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o644)
            os.write(fd, ('\n'.join(out) + '\n').encode())
            os.close(fd)
            man.write('%s\t%s\t%s\t%s\t%s.killZ1\t%d\t%d\t%d\t%s\n' % (mod, cmod, d['cert'], d['lift'], mod, nl, d['n_m'], nph, d['constant']))
            man.flush()
            print(mod, nl, flush=True)
    man.close()

def main_modk16():
    assert not os.path.exists(MAN), 'manifest exists'
    man = open(MAN, 'x')
    man.write('module\tcensus_module\tcert\tlift\ttheorem\tn_leaves\tn_m\tn_l\tn_k\tcert_term\tn_r\tn_f\tface\tuseK5\n')
    TY, CK, KL, IM = 'DQ1bBK.DFR16.BLeaf16', 'DQ1bBK.DFR16.bchk16', 'DQ1bBK.DFR16.certCell_kill_DF16', 'DQ1bBK.DFRootV16'
    KWN = 'MixTMKitsS128W512.K7'
    for fn in RESULTS:
        for ln in open(fn):
            d = json.loads(ln)
            if not d.get('ok'):
                continue
            kmd = d.get('km', 7)
            assert kmd == 7, kmd
            ns, cterm = d['constant'].split('.')
            cn = cterm.rsplit('_', 1)[0]
            cmod = 'MixTMCensus' + ns[len('MixTMCert'):]
            imp, opn = KIT[d['W']]
            key = '%s_%s_%s%s' % (ns[len('MixTMCert'):], cn, d['lift'], '_facew' if FACE else '_w')
            mod = '%s.%s' % (PKG, key)
            p = os.path.join(OUTSRC, PKG, key + '.lean')
            if os.path.exists(p):
                print('EXISTS', p, flush=True)
                continue
            texts = d['leaves']
            nl = len(texts)
            nk = sum(1 for tx in texts if tx.split(' ', 1)[0] in ('.k5', '.kb', '.k5w', '.kbw'))
            nf = sum(1 for tx in texts if tx.startswith('.f'))
            assert FACE or nf == 0
            usek5 = 'true' if nk > 0 else 'false'
            face = 'true' if FACE else 'false'
            lf = 'false' if d['lift'] == 'A' else 'true'
            cst = 'DQ1bBK.DF.SCi' if d['lift'] == 'A' else '(-DQ1bBK.DF.SCi)'
            q = lambda x: '%s.%s_%s' % (ns, cn, x)
            fchk = '%s K12 K%d K8 %s K%d_lok %s_lok %s %s %s %s %s.1 %s %d %d %s %s' % (CK, kmd, KWN, kmd, KWN, q('pc'), q('h'), q('rR'), q('rI'), q('nw'),
                                                                                   cst, EN, ED, face, usek5)
            cell = '(DQ1bBK.DFR.CellDF %s %s)' % (d['constant'], lf)
            out = ['import ' + IM, 'import %s' % cmod, 'import %s' % imp, 'import MixTMKitLokS128W512V1', '',
                   'set_option autoImplicit false', 'set_option maxRecDepth 200000', '',
                   '/-! %s (a maker, py/kroot_ph_v1.py): census root tree of %s (%s) lift %s: %d DFMASS + %d LIGHT + %d K5 (wide kit %s) + %d RATIO'
                   ' + %d OFF-FACE leaves, %d halvings, every leaf computed in the bit-exact TM twin; the whole certificate box (%s).' % (
                       mod, d['constant'], d['cert'], d['lift'], d['n_m'], d['n_l'], nk, KWN, d.get('n_r', 0), nf, d['n_split'], KL)]
            if FACE:
                out += ['FACE way (a maker): the points with rK = 1 and zetap /= 1; CellDF D lf = E0RQ.RC.CellS D lf = E0RQ.RC.CellZ (factCert D).Z',
                        '(factCert D).toPlain lf by rfl. %s' % ('No hypothesis (no K5 leaf).' if nk == 0 else
                                                                 'Hypothesis hU (|EinvG|^3 <= (%d/%d)^3 |bm5|^5) on the face points.' % (EN, ED))]
            else:
                out += ['The theorem takes h1 (zetap = 1 killed) and hU (|EinvG|^3 <= (%d/%d)^3 |bm5|^5) of the whole certificate (a maker).' % (EN, ED)]
            out += ['Split check: one theorem `c<i>` per %d leaves (its own kernel decide), glued in `chk` by rewriting. Standard axioms only. -/' % CHUNK, '',
                    'namespace %s' % mod, '', 'open MixTM5 MixTMS %s' % opn, '',
                    'def tree : CBL1.DeadNoDc.DT := %s' % d['tree'], '']
            for i, tx in enumerate(texts):
                out += ['def l%d : %s := %s' % (i, TY, tx)]
            out += ['', 'def leaves : List %s := [%s]' % (TY, ', '.join('l%d' % i for i in range(nl))), '',
                    'theorem hl : %s.length = 3 ∧ %s.1.length = 6 ∧ %s.length = 6 ∧ %s.length = 6 := by decide +kernel' % (q('pc'), q('nw'), q('rR'), q('rI')), '',
                    'set_option maxHeartbeats 0 in',
                    'theorem cov : (CBL1.DeadNoDc.leafPaths tree).all (fun p => leaves.any (fun lf => decide (lf.path = p))) = true := by decide +kernel', '']
            chunks = [list(range(i, min(i + CHUNK, nl))) for i in range(0, nl, CHUNK)]
            lits = ['[%s]' % ', '.join('l%d' % i for i in ch) for ch in chunks]
            for ci_, lt in enumerate(lits):
                out += ['set_option maxHeartbeats 0 in', 'theorem c%d : %s.all (%s) = true := by decide +kernel' % (ci_, lt, fchk)]
            out += ['', 'theorem chk : leaves.all (%s) = true := by' % fchk,
                    '  have e : leaves = %s := rfl' % ' ++ '.join(lits),
                    '  simp only [e, List.all_append, Bool.and_true, Bool.and_self, %s]' % ', '.join('c%d' % ci_ for ci_ in range(len(lits))), '']
            args = ('%s K12 K8 K%d %s K12_lok K%d_lok %s_lok rfl rfl DQ1bBK.WD.wideOK_K7 %s %s %s %s %s.1 hl (fun _ _ _ _ h => h) %s tree leaves cov %d %d %s %s'
                    ' chk') % (d['constant'], kmd, KWN, kmd, KWN, q('pc'), q('h'), q('rR'), q('rI'), q('nw'), lf, EN, ED, face, usek5)
            hU = '‖GBHolder4.EinvG p‖ ^ 3 ≤ (((%d : ℕ) : ℝ) / ((%d : ℕ) : ℝ)) ^ 3 * ‖p.1.bm5‖ ^ 5' % (EN, ED)
            if FACE:
                fset = '(%s ∩ {p | p.2.2.2.2 = 1} ∩ {p | RCF2.zetap p ≠ 1})' % cell
                thm = 'killFace'
                if nk == 0:
                    out += ['/-- **no end at the points of the face rK = 1 with zetap /= 1** of the certificate box of %s, lift %s (no hypothesis) -/' % (
                        d['constant'], d['lift']),
                            'theorem killFace : RG.RestBoxKillAll %s :=' % fset,
                            '  %s %s _ (DQ1bBK.DFR12.face_sub _) (DQ1bBK.DFR12.h1_of_ne _) (fun h => absurd h (by decide)) (fun _ => DQ1bBK.DFR12.face_on _)' % (
                                KL, args), '']
                else:
                    out += ['/-- **no end at the points of the face rK = 1 with zetap /= 1** of the certificate box of %s, lift %s, given hU there -/' % (
                        d['constant'], d['lift']),
                            'theorem killFace (hU : ∀ p ∈ %s, p.1.Rel → C127EBM.MassReal p → %s) : RG.RestBoxKillAll %s :=' % (fset, hU, fset),
                            '  %s %s _ (DQ1bBK.DFR12.face_sub _) (DQ1bBK.DFR12.h1_of_ne _) (fun _ p hp _ => hU p hp) (fun _ => DQ1bBK.DFR12.face_on _)' % (
                                KL, args), '']
            else:
                thm = 'kill'
                out += ['/-- **no end over the whole certificate box of %s, lift %s**, given h1 and hU -/' % (d['constant'], d['lift']),
                        'theorem kill (h1 : RG.RestBoxKillAll {p | p ∈ %s ∧ RCF2.zetap p = 1})' % cell,
                        '    (hU : ∀ p ∈ %s, p.1.Rel → C127EBM.MassReal p → %s) :' % (cell, hU),
                        '    RG.RestBoxKillAll %s :=' % cell,
                        '  %s %s _ (Set.Subset.refl _) h1 (fun _ p hp _ => hU p hp) (fun h => absurd h (by decide))' % (KL, args), '']
            out += ['end %s' % mod, '', '#print axioms %s.%s' % (mod, thm), '']
            os.makedirs(os.path.dirname(p), exist_ok=True)
            fd = os.open(p, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o644)
            os.write(fd, ('\n'.join(out) + '\n').encode())
            os.close(fd)
            man.write('%s\t%s\t%s\t%s\t%s.%s\t%d\t%d\t%d\t%d\t%s\t%d\t%d\t%s\t%s\n' % (mod, cmod, d['cert'], d['lift'], mod, thm, nl, d['n_m'], d['n_l'], nk,
                                                                          d['constant'], d.get('n_r', 0), nf, face, usek5))
            man.flush()
            print(mod, nl, flush=True)
    man.close()

def leaf_ps(tx):
    import re as _re
    m = _re.search(r'path := \[([^\]]*)\]', tx)
    s = m.group(1).strip()
    if not s:
        return ''
    out = []
    for a, b in _re.findall(r'\((\d+), (true|false)\)', s):
        out.append(a + ('h' if b == 'true' else 'l'))
    return ''.join(out)

def child(ps, b):
    ax = (len(ps) // 2) % 3
    return ps + '%d%s' % (ax, 'h' if b else 'l')

def build_dt(lset, ps=''):
    if ps in lset:
        return '.leaf'
    ax = (len(ps) // 2) % 3
    return '(.node %d %s %s)' % (ax, build_dt(lset, child(ps, False)), build_dt(lset, child(ps, True)))

def frontier_of(lset):
    if not lset:
        return ['']
    pfx = set()
    for ps in lset:
        for i in range(0, len(ps), 2):
            pfx.add(ps[:i])
    fr = []
    for q in sorted(pfx, key=lambda x: (len(x), x)):
        for b in (False, True):
            c = child(q, b)
            if c not in lset and c not in pfx:
                fr.append(c)
    return fr

KEEP = ('.m', '.l', '.r', '.f', '.kb', '.k5', '.kbw', '.k5w', '.kl', '.klw', '.kn', '.knw', '.e5', '.wq')

def main_complete():
    with open(CP_OUT, 'a') as fo:
        for fn in CP_IN:
            for line in open(fn):
                if not line.strip():
                    continue
                r = json.loads(line)
                if r.get('ok') or 'leaves' not in r:
                    continue
                if CP_ONLY and r['cert'] + ':' + r['lift'] not in CP_ONLY:
                    continue
                t0 = time.time()
                v10 = 'kit' in r
                keep = [tx for tx in r['leaves'] if tx.split(' ', 1)[0] in KEEP and (v10 or tx.split(' ', 1)[0] != '.k5')]
                lset = set(leaf_ps(tx) for tx in keep)
                fr = frontier_of(lset)
                src, const, lift = r['src'], r['constant'], r['lift']
                ci = const.split('.')[1].rsplit('_', 1)[0]
                if src.startswith('REC:'):
                    rp, rix = src[4:].rsplit(':', 1)
                    dd = json.loads(open(rp).read().splitlines()[1 + int(rix)])
                    c = dict(pc=dd['box']['pc'], h=dd['box']['h'], x0=dd['seed']['x0'], y0=dd['seed']['Y0'], rR=dd['radii']['rR'],
                             rI=dd['radii']['rI'], ctor='rec ' + str(dd.get('part', '')))
                    S, W = 64, 192
                else:
                    (S, W), certs = G.census(src)
                    c = certs[ci]
                KM, O, env0 = G.root_env(c, G.kits(64, 192))
                sgn = 1 if lift == 'A' else -1
                st = dict(nodes=0, split=0, depth=0, open=[], n_m=0, n_l=0, n_k=0, n_r=0, n_f=0, ktries=[], t0=time.time())
                print('COMPLETE', r['cert'], lift, 'kept', len(keep), 'of', len(r['leaves']), 'frontier', len(fr), flush=True)
                new = []
                why = ''
                try:
                    for ps in fr:
                        env = env0
                        for ax, b in parse_path(ps):
                            env = [G.RT.cres(KM, ax, b, z) for z in env]
                        res = search(KM, O, env, parse_path(ps), sgn, lift, st)
                        if res is None:
                            why = 'depth'
                            break
                        new += res[1]
                except Budget:
                    why = 'nodes'
                allv = keep + new
                lall = set(leaf_ps(tx) for tx in allv)
                rr = dict(cert=r['cert'], lift=lift, cls=r.get('cls', 'none'), constant=const, src=src, maxd=MAXD, maxn=MAXN, km=7, kinds=KINDS,
                          kmin=KMIN, W=W, S=S, kit=[64, 192], ctor=r.get('ctor', '?'), base_kinds=r.get('kinds'), n_kept=len(keep), n_new=len(new),
                          frontier=len(fr), nodes=st['nodes'], n_ktries=len(st['ktries']), secs=round(time.time() - t0, 2),
                          k_fail=[x for x in st['ktries'] if 'form' not in x][:200])
                kinds_of = [tx.split(' ', 1)[0] for tx in allv]
                rr.update(n_m=kinds_of.count('.m'), n_l=kinds_of.count('.l'), n_r=kinds_of.count('.r'), n_f=kinds_of.count('.f'),
                          n_k=sum(kinds_of.count(k) for k in ('.k5', '.kb', '.k5w', '.kbw', '.kl', '.klw')),
                          n_kl=kinds_of.count('.kl') + kinds_of.count('.klw'))
                if why or st['open'] or not lall or frontier_of(lall):
                    rr.update(ok=False, why=why or ('open %d' % len(st['open'])), open=st['open'][:64], leaves=allv)
                else:
                    pf = set()
                    for ps in lall:
                        for i in range(0, len(ps), 2):
                            pf.add(ps[:i])
                    rr.update(ok=True, tree=build_dt(lall), leaves=allv, n_leaves=len(allv), n_split=len(pf),
                              depth=max(len(ps) // 2 for ps in lall))
                fo.write(json.dumps(rr) + '\n')
                fo.flush()
                print(r['cert'], lift, rr['ok'], rr.get('why', ''), 'kept', len(keep), 'new', len(new), 'kl', rr['n_kl'], 'nodes', st['nodes'],
                      'secs', rr['secs'], flush=True)

def main_modkl17():
    assert not os.path.exists(MAN), 'manifest exists'
    man = open(MAN, 'x')
    man.write('module\tcensus_module\tcert\tlift\ttheorem\tn_leaves\tn_m\tn_l\tn_k\tcert_term\tn_r\tn_f\tface\tuseK5\n')
    TY, CK, KL, IM = 'P2HB.DFR17.BLeaf17', 'P2HB.DFR17.bchk17', 'P2HB.DFR17.certCell_kill_DF17', 'P2HB.DFRootV17'
    KWN = 'MixTMKitsS128W512.K7'
    for fn in RESULTS:
        for ln in open(fn):
            d = json.loads(ln)
            if not d.get('ok'):
                continue
            kmd = d.get('km', 7)
            assert kmd == 7, kmd
            ns, cterm = d['constant'].split('.')
            cn = cterm.rsplit('_', 1)[0]
            cmod = 'MixTMCensus' + ns[len('MixTMCert'):]
            imp, opn = KIT[d['W']]
            key = '%s_%s_%s%s' % (ns[len('MixTMCert'):], cn, d['lift'], '_facel' if FACE else '_l')
            mod = '%s.%s' % (PKG, key)
            p = os.path.join(OUTSRC, PKG, key + '.lean')
            if os.path.exists(p):
                print('EXISTS', p, flush=True)
                continue
            texts = d['leaves']
            nl = len(texts)
            nk = sum(1 for tx in texts if tx.split(' ', 1)[0] in ('.k5', '.kb', '.k5w', '.kbw', '.kl', '.klw'))
            nf = sum(1 for tx in texts if tx.startswith('.f'))
            assert FACE or nf == 0
            usek5 = 'true' if nk > 0 else 'false'
            face = 'true' if FACE else 'false'
            lf = 'false' if d['lift'] == 'A' else 'true'
            cst = 'DQ1bBK.DF.SCi' if d['lift'] == 'A' else '(-DQ1bBK.DF.SCi)'
            q = lambda x: '%s.%s_%s' % (ns, cn, x)
            fchk = '%s K12 K%d K8 %s K%d_lok %s_lok %s %s %s %s %s.1 %s %d %d %s %s' % (CK, kmd, KWN, kmd, KWN, q('pc'), q('h'), q('rR'), q('rI'), q('nw'),
                                                                                   cst, EN, ED, face, usek5)
            cell = '(DQ1bBK.DFR.CellDF %s %s)' % (d['constant'], lf)
            out = ['import ' + IM, 'import %s' % cmod, 'import %s' % imp, 'import MixTMKitLokS128W512V1', '',
                   'set_option autoImplicit false', 'set_option maxRecDepth 200000', '',
                   '/-! %s (a maker, py/kroot_kl_v1.py modkl17): census root tree of %s (%s) lift %s: %d DFMASS + %d LIGHT + %d K5 (of them %d label-exact'
                   ' .kl / .klw, P2HB.K5L10.kCellK5L10; wide kit %s) + %d RATIO + %d OFF-FACE leaves, every leaf computed in the bit-exact TM twin;'
                   ' the whole certificate box (%s).' % (mod, d['constant'], d['cert'], d['lift'], d['n_m'], d['n_l'], nk, d.get('n_kl', 0), KWN,
                                                         d.get('n_r', 0), nf, KL)]
            out += ['The theorem takes h1 (zetap = 1 killed) and hU (|EinvG|^3 <= (%d/%d)^3 |bm5|^5) of the whole certificate (a maker).' % (EN, ED)]
            out += ['Split check: one theorem `c<i>` per %d leaves (its own kernel decide), glued in `chk` by rewriting. Standard axioms only. -/' % CHUNK, '',
                    'namespace %s' % mod, '', 'open MixTM5 MixTMS %s' % opn, '',
                    'def tree : CBL1.DeadNoDc.DT := %s' % d['tree'], '']
            for i, tx in enumerate(texts):
                out += ['def l%d : %s := %s' % (i, TY, tx)]
            out += ['', 'def leaves : List %s := [%s]' % (TY, ', '.join('l%d' % i for i in range(nl))), '',
                    'theorem hl : %s.length = 3 ∧ %s.1.length = 6 ∧ %s.length = 6 ∧ %s.length = 6 := by decide +kernel' % (q('pc'), q('nw'), q('rR'), q('rI')), '',
                    'set_option maxHeartbeats 0 in',
                    'theorem cov : (CBL1.DeadNoDc.leafPaths tree).all (fun p => leaves.any (fun lf => decide (lf.path = p))) = true := by decide +kernel', '']
            chunks = [list(range(i, min(i + CHUNK, nl))) for i in range(0, nl, CHUNK)]
            lits = ['[%s]' % ', '.join('l%d' % i for i in ch) for ch in chunks]
            for ci_, lt in enumerate(lits):
                out += ['set_option maxHeartbeats 0 in', 'theorem c%d : %s.all (%s) = true := by decide +kernel' % (ci_, lt, fchk)]
            out += ['', 'theorem chk : leaves.all (%s) = true := by' % fchk,
                    '  have e : leaves = %s := rfl' % ' ++ '.join(lits),
                    '  simp only [e, List.all_append, Bool.and_true, Bool.and_self, %s]' % ', '.join('c%d' % ci_ for ci_ in range(len(lits))), '']
            args = ('%s K12 K8 K%d %s K12_lok K%d_lok %s_lok rfl rfl DQ1bBK.WD.wideOK_K7 %s %s %s %s %s.1 hl (fun _ _ _ _ h => h) %s tree leaves cov %d %d %s %s'
                    ' chk') % (d['constant'], kmd, KWN, kmd, KWN, q('pc'), q('h'), q('rR'), q('rI'), q('nw'), lf, EN, ED, face, usek5)
            hU = '‖GBHolder4.EinvG p‖ ^ 3 ≤ (((%d : ℕ) : ℝ) / ((%d : ℕ) : ℝ)) ^ 3 * ‖p.1.bm5‖ ^ 5' % (EN, ED)
            thm = 'kill'
            out += ['/-- **no end over the whole certificate box of %s, lift %s**, given h1 and hU -/' % (d['constant'], d['lift']),
                    'theorem kill (h1 : RG.RestBoxKillAll {p | p ∈ %s ∧ RCF2.zetap p = 1})' % cell,
                    '    (hU : ∀ p ∈ %s, p.1.Rel → C127EBM.MassReal p → %s) :' % (cell, hU),
                    '    RG.RestBoxKillAll %s :=' % cell,
                    '  %s %s _ (Set.Subset.refl _) h1 (fun _ p hp _ => hU p hp) (fun h => absurd h (by decide))' % (KL, args), '']
            out += ['end %s' % mod, '', '#print axioms %s.%s' % (mod, thm), '']
            os.makedirs(os.path.dirname(p), exist_ok=True)
            fd = os.open(p, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o644)
            os.write(fd, ('\n'.join(out) + '\n').encode())
            os.close(fd)
            man.write('%s\t%s\t%s\t%s\t%s.%s\t%d\t%d\t%d\t%d\t%s\t%d\t%d\t%s\t%s\n' % (mod, cmod, d['cert'], d['lift'], mod, thm, nl, d['n_m'], d['n_l'], nk,
                                                                          d['constant'], d.get('n_r', 0), nf, face, usek5))
            man.flush()
            print(mod, nl, flush=True)
    man.close()

def _part_path(part):
    out = []
    for tok in str(part).split(','):
        tok = tok.strip()
        if not tok:
            continue
        assert tok[-1] in '+-' and tok[:-1].isdigit(), part
        out.append([int(tok[:-1]), tok[-1] == '+'])
    return out

def main_spec():
    assert not os.path.exists(SPEC_OUT), 'spec exists'
    lifts, order = {}, []
    for fn in RESULTS:
        for ln in open(fn):
            d = json.loads(ln)
            src = d.get('src', '')
            assert src.startswith('REC:'), src
            rf, ri = src[4:].rsplit(':', 1)
            rec = json.loads(open(rf).read().splitlines()[1 + int(ri)])
            assert rec['id'] == d['cert'], (rec['id'], d['cert'])
            k = (d['cert'], d['lift'])
            if k not in lifts:
                lifts[k] = dict(cert=d['cert'], lift=d['lift'], constant=d['constant'], W=d.get('W', 192), cls=d.get('cls'), pieces=[])
                order.append(k)
            lifts[k]['pieces'].append(dict(path=_part_path(rec.get('part', '')), part=rec.get('part', ''), rec=rec, res_zn=d))
    n = 0
    with open(SPEC_OUT, 'x') as g:
        for k in order:
            L = lifts[k]
            L['pieces'].sort(key=lambda pc: [(a, 1 if h else 0) for a, h in pc['path']])
            L['all_ok'] = all(pc['res_zn'].get('ok') for pc in L['pieces'])
            g.write(json.dumps(L) + '\n')
            n += 1
            print('SPEC', L['cert'], L['lift'], len(L['pieces']), 'all_ok', L['all_ok'], flush=True)
    print('lifts', n, flush=True)

def _subt(paths):
    idx = {pth: i for i, pth in enumerate(paths)}

    def go(prefix):
        if prefix in idx:
            return '.leaf', '⟨_, _, _, _, _, _, _, p%d⟩' % idx[prefix]
        below = [pth for pth in paths if pth[:len(prefix)] == prefix and len(pth) > len(prefix)]
        assert below, prefix
        axes = set(pth[len(prefix)][0] for pth in below)
        assert len(axes) == 1, (prefix, axes)
        ax = axes.pop()
        lo_t, lo_p = go(prefix + ((ax, False),))
        hi_t, hi_p = go(prefix + ((ax, True),))
        return '(.split %d %s %s)' % (ax, lo_t, hi_t), '⟨%s, %s⟩' % (lo_p, hi_p)
    return go(())

def main_modzn():
    assert not os.path.exists(MAN), 'manifest exists'
    conc = {}
    cfile = os.environ.get('KR_CONCL', '')
    if cfile:
        for ln in open(cfile):
            f = ln.rstrip('\n').split('\t')
            if f[0] == 'cert' or len(f) < 7:
                continue
            conc[(f[0], f[1])] = (f[3], f[4], f[6])
    man = open(MAN, 'x')
    man.write('module\tcensus_module\tcert\tlift\ttheorem\tn_pieces\tn_leaves\tn_m\tn_l\tn_k\tn_kl\tn_r\tn_f\tuseK5\tcert_term\tglue_module\tconcl_module'
              '\tconcl_constant\tsearch_s\tdepth\n')
    GENL = os.environ.get('KR_GEN', '3')
    GEN = GENL in ('1', '2', '3')
    IMPK = {'3': 'P2HB.WqKindV1', '2': 'P2HB.E5LeafV2', '1': 'P2HB.KnKindV1'}.get(GENL)
    if GENL == '3':
        TY, CK, KL = ('((P2HB.DFR17.BLeaf17 ⊕ (P2HB.DFR16.LeafKL ⊕ P2HB.DFR16.LeafKL)) ⊕ P2HB.E5L2.LeafE5) ⊕ JK2Red.WQ.LeafWQ',
                      'P2HB.KSG.subKlG P2HB.WQK.Kall3', 'P2HB.KSG.certCell_kill_klSG P2HB.WQK.Kall3')
        TYL = 'P2HB.WQK.Kall3.L'
    elif GENL == '2':
        TY, CK, KL = ('(P2HB.DFR17.BLeaf17 ⊕ (P2HB.DFR16.LeafKL ⊕ P2HB.DFR16.LeafKL)) ⊕ P2HB.E5L2.LeafE5', 'P2HB.KSG.subKlG P2HB.E5L2.Kall2',
                      'P2HB.KSG.certCell_kill_klSG P2HB.E5L2.Kall2')
        TYL = 'P2HB.E5L2.Kall2.L'
    elif GENL == '1':
        TY, CK, KL = 'P2HB.DFR17.BLeaf17 ⊕ (P2HB.DFR16.LeafKL ⊕ P2HB.DFR16.LeafKL)', 'P2HB.KSG.subKlG P2HB.KN.Kall', 'P2HB.KSG.certCell_kill_klSG P2HB.KN.Kall'
        TYL = 'P2HB.KN.Kall.L'
    else:
        TY, CK, KL = 'P2HB.DFR17.BLeaf17', 'P2HB.KLS.subKl', 'P2HB.KLS.certCell_kill_klS'
        TYL = TY

    def wrap(tx):
        if not GEN:
            assert not tx.startswith('.kn') and not tx.startswith('.e5'), 'a .kn / .e5 leaf needs KR_GEN=1 / 2'
            return tx
        if tx.startswith('.wq '):
            assert GENL == '3', 'a .wq leaf needs KR_GEN=3'
            return 'Sum.inr %s' % tx[4:]
        if tx.startswith('.e5 '):
            assert GENL in ('2', '3'), 'a .e5 leaf needs KR_GEN=2 or 3'
            x = 'Sum.inr %s' % tx[4:]
        else:
            if tx.startswith('.kn '):
                x = 'Sum.inr (Sum.inl %s)' % tx[4:]
            elif tx.startswith('.knw '):
                x = 'Sum.inr (Sum.inr %s)' % tx[5:]
            else:
                x = 'Sum.inl (%s)' % tx
            if GENL in ('2', '3'):
                x = 'Sum.inl (%s)' % x
        return 'Sum.inl (%s)' % x if GENL == '3' else x
    KWN = 'MixTMKitsS128W512.K7'
    GP = PKG + 'G'
    for fn in RESULTS:
        for ln in open(fn):
            d = json.loads(ln)
            pieces = d['pieces']
            if not all(pc_['res_zn'].get('ok') for pc_ in pieces):
                print('NOT_OK', d['cert'], d['lift'], flush=True)
                continue
            ns, cterm = d['constant'].split('.')
            cn = cterm.rsplit('_', 1)[0]
            cmod = 'MixTMCensus' + ns[len('MixTMCert'):]
            imp, opn = KIT[d.get('W', 192)]
            key = '%s_%s_%s_zn' % (ns[len('MixTMCert'):], cn, d['lift'])
            mod, gmod = '%s.%s' % (PKG, key), '%s.%s' % (GP, key)
            p = os.path.join(OUTSRC, PKG, key + '.lean')
            if os.path.exists(p):
                print('EXISTS', p, flush=True)
                continue
            lf = 'false' if d['lift'] == 'A' else 'true'
            cst = 'DQ1bBK.DF.SCi' if d['lift'] == 'A' else '(-DQ1bBK.DF.SCi)'
            q = lambda x: '%s.%s_%s' % (ns, cn, x)
            paths = [tuple((int(a), bool(h)) for a, h in pc_['path']) for pc_ in pieces]
            T, Tp = _subt(paths)
            texts = [tx for pc_ in pieces for tx in pc_['res_zn']['leaves']]
            kk = ('.k5', '.kb', '.k5w', '.kbw', '.kl', '.klw', '.kn', '.knw')
            nk = sum(1 for tx in texts if tx.split(' ', 1)[0] in kk)
            nkl = sum(1 for tx in texts if tx.split(' ', 1)[0] in ('.kl', '.klw', '.kn', '.knw'))
            nm = sum(1 for tx in texts if tx.startswith('.m'))
            nl_ = sum(1 for tx in texts if tx.startswith('.l'))
            nr = sum(1 for tx in texts if tx.startswith('.r'))
            nf = sum(1 for tx in texts if tx.startswith('.f'))
            assert nf == 0
            usek5 = 'true' if nk > 0 else 'false'
            par = '%s %s %s %s %s.1' % (q('pc'), q('h'), q('rR'), q('rI'), q('nw'))
            kits = 'K12 K7 K8 K4 %s K12_lok K7_lok %s_lok' % (KWN, KWN)
            tail = '%d %d false %s' % (EN, ED, usek5)
            secs = sum(float(pc_['res_zn'].get('secs', 0)) for pc_ in pieces)
            dep = max(len(pt) + int(pc_['res_zn'].get('depth', 0)) for pt, pc_ in zip(paths, pieces))
            cell = '(DQ1bBK.DFR.CellDF %s %s)' % (d['constant'], lf)
            hU = '‖GBHolder4.EinvG p‖ ^ 3 ≤ (((%d : ℕ) : ℝ) / ((%d : ℕ) : ℝ)) ^ 3 * ‖p.1.bm5‖ ^ 5' % (EN, ED)
            out = ['import P2HB.SubGlueV1'] + (['import %s' % IMPK] if GEN else []) + ['import %s' % cmod, 'import %s' % imp, 'import MixTMKitLokS128W512V1', '',
                   'set_option autoImplicit false', 'set_option maxRecDepth 200000', '',
                   '/-! %s (a maker, py/kroot_kl_v1.py modzn): the points with zetap /= 1 of %s (%s) lift %s on %d'
                   ' FRESH certificates of the pieces of a halving tree of the census box (a maker sub_rec_v6 records), each with a DF17 tree (%d'
                   ' DFMASS, %d LIGHT, %d K5 of them %d label-exact .kl / .klw, %d RATIO leaves), every leaf computed in the bit-exact TM twin; one'
                   ' decide per piece (P2HB.KLS.subKl); theorem killZn = P2HB.KLS.certCell_kill_klS with hU (|EinvG|^3 <= (%d/%d)^3 |bm5|^5).'
                   ' Standard axioms only. -/' % (mod, d['constant'], d['cert'], d['lift'], len(pieces), nm, nl_, nk, nkl, nr, EN, ED), '',
                   'namespace %s' % mod, '', 'open MixTM5 MixTMC6 MixTMS %s' % opn, '']
            for i, pc_ in enumerate(pieces):
                r = pc_['rec']
                rad = r.get('radii') or {}
                res = pc_['res_zn']
                out += ['noncomputable def p%d_pc : List ℤ := %s' % (i, G.ilist(r['box']['pc'])),
                        'noncomputable def p%d_h : List ℤ := %s' % (i, G.ilist(r['box']['h'])),
                        'noncomputable def p%d_x0 : List (ℤ × ℤ) := [%s]' % (i, ', '.join(_zzk(z) for z in r['seed']['x0'])),
                        'noncomputable def p%d_y0 : List (List (ℤ × ℤ)) := [%s]' % (i, ', '.join('[%s]' % ', '.join(_zzk(z) for z in row)
                                                                                                     for row in r['seed']['Y0'])),
                        'noncomputable def p%d_rR : List ℕ := %s' % (i, G.ilist(rad['rR'])),
                        'noncomputable def p%d_rI : List ℕ := %s' % (i, G.ilist(rad['rI'])),
                        'noncomputable def p%d_nw : List CT × List (List CT) := newton Ks 3 6 8 4 p%d_pc p%d_h p%d_x0 p%d_y0 MixHoTM.RowsFM1.prog '
                        'MixHoTM.RowsFM1.out' % (i, i, i, i, i),
                        'def p%d_t : CBL1.DeadNoDc.DT := %s' % (i, res['tree'])]
                for j, tx in enumerate(res['leaves']):
                    out += ['def p%d_l%d : %s := %s' % (i, j, TY, wrap(tx))]
                out += ['def p%d_leaves : List %s := [%s]' % (i, TYL, ', '.join('p%d_l%d' % (i, j) for j in range(len(res['leaves'])))),
                        '', 'set_option maxHeartbeats 0 in',
                        'theorem p%d : %s %s %s %s p%d_pc p%d_h p%d_rR p%d_rI p%d_nw %s %s p%d_t p%d_leaves = true := by decide +kernel' % (
                            i, CK, kits, par, G.lpath(pc_['path']), i, i, i, i, i, cst, tail, i, i), '']
            out += ['theorem hT : P2HB.KLS.SubT.All %s (fun path => ∃ pcs hs rR rI XY t leaves, %s %s %s path pcs hs rR rI XY %s %s t leaves = true) := by' % (
                        T, CK, kits, par, cst, tail),
                    '  simp only [P2HB.KLS.SubT.All]', '  exact %s' % Tp, '']
            if usek5 == 'true':
                out += ['/-- **no end at the points with zetap /= 1** of the certificate box of %s, lift %s, given hU -/' % (d['constant'], d['lift']),
                        'theorem killZn (hU : ∀ p ∈ %s, p.1.Rel → C127EBM.MassReal p → %s) :' % (cell, hU),
                        '    RG.RestBoxKillAll {p | p ∈ %s ∧ RCF2.zetap p ≠ 1} :=' % cell,
                        '  %s %s K12 K7 K8 K4 %s K12_lok K7_lok %s_lok rfl rfl DQ1bBK.WD.wideOK_K7 MixTMS.rowsFM1_ok %s %s.2 (P2HB.KLS.partF %s)'
                        ' (fun _ _ _ _ h => h) %s %s %s hT _ (Set.Subset.refl _) (fun _ p hp _ => hU p hp) (fun h => absurd h (by decide))' % (
                            KL, d['constant'], KWN, KWN, par, q('nw'), q('ok'), lf, tail, T), '']
            else:
                out += ['/-- **no end at the points with zetap /= 1** of the certificate box of %s, lift %s (no hypothesis) -/' % (d['constant'], d['lift']),
                        'theorem killZn :',
                        '    RG.RestBoxKillAll {p | p ∈ %s ∧ RCF2.zetap p ≠ 1} :=' % cell,
                        '  %s %s K12 K7 K8 K4 %s K12_lok K7_lok %s_lok rfl rfl DQ1bBK.WD.wideOK_K7 MixTMS.rowsFM1_ok %s %s.2 (P2HB.KLS.partF %s)'
                        ' (fun _ _ _ _ h => h) %s %s %s hT _ (Set.Subset.refl _) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))' % (
                            KL, d['constant'], KWN, KWN, par, q('nw'), q('ok'), lf, tail, T), '']
            out += ['end %s' % mod, '', '#print axioms %s.killZn' % mod, '']
            os.makedirs(os.path.dirname(p), exist_ok=True)
            fd = os.open(p, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o644)
            os.write(fd, ('\n'.join(out) + '\n').encode())
            os.close(fd)
            cm, cc = '-', '-'
            ck = conc.get((d['cert'], d['lift']))
            if ck is not None and ck[2] == d['constant']:
                cm, cc = ck[0], ck[1]
                gp = os.path.join(OUTSRC, GP, key + '.lean')
                gout = ['import DQ1bBK.K5GlueV2', 'import %s' % cm, 'import %s' % mod, '', 'set_option autoImplicit false', '',
                        '/-! %s (a maker, py/kroot_kl_v1.py modzn): **no end over the whole certificate box of %s lift %s** (%s). zetap = 1 and the'
                        ' U bound e = %d/%d by a maker (%s, row (%d, %d, 1, 21)); zetap /= 1 by %s.killZn on fresh pieces; union P2HB.SG.cell_of_z1_zn;'
                        ' DQ1bBK.K5G2.kill_of_concl_e. Standard axioms only. -/' % (gmod, d['constant'], d['lift'], d['cert'], EN, ED, cc, EN, ED, mod),
                        '', 'namespace %s' % gmod, '',
                        'theorem kill : RG.RestBoxKillAll %s :=' % cell,
                        '  DQ1bBK.K5G2.kill_of_concl_e %s %s %d %d 1 21 (fun h1 hU => P2HB.SG.cell_of_z1_zn _ h1 (%s.killZn%s)) %s' % (
                            d['constant'], lf, EN, ED, mod, ' hU' if usek5 == 'true' else '', cc), '',
                        'end %s' % gmod, '', '#print axioms %s.kill' % gmod, '']
                os.makedirs(os.path.dirname(gp), exist_ok=True)
                fd = os.open(gp, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o644)
                os.write(fd, ('\n'.join(gout) + '\n').encode())
                os.close(fd)
            man.write('%s\t%s\t%s\t%s\t%s.killZn\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%s\t%s\t%s\t%s\t%s\t%.2f\t%d\n' % (
                mod, cmod, d['cert'], d['lift'], mod, len(pieces), len(texts), nm, nl_, nk, nkl, nr, nf, usek5, d['constant'],
                gmod if cm != '-' else '-', cm, cc, secs, dep))
            man.flush()
            print(mod, len(pieces), len(texts), 'glue' if cm != '-' else 'no-constant', flush=True)
    man.close()

def _zzk(p):
    return '(%s, %s)' % (G.num(int(p[0])), G.num(int(p[1])))

if __name__ == '__main__':
    if MODE == 'spec':
        main_spec()
    elif MODE == 'modzn':
        main_modzn()
    elif MODE == 'probeopen':
        main_probeopen()
    elif MODE == 'complete':
        main_complete()
    elif MODE == 'modkl17':
        main_modkl17()
    elif MODE == 'search':
        main_search()
    elif MODE == 'modph1':
        main_modph1()
    elif MODE == 'modk16':
        main_modk16()
    else:
        main_module15()
    print('done', flush=True)
