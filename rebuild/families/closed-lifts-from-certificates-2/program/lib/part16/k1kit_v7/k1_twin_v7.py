import json
import math
import os
import sys
import time
from fractions import Fraction as F

import numpy as np

def load():
    save, ks = sys.argv, os.environ.get('KR_KINDS')
    os.environ['KR_KINDS'] = 'ml'
    sys.argv = ['kroot_kl_v1.py', 'search', '/dev/null', '/dev/null', '0', '1', '18', '600', '7']
    sys.path.insert(0, __import__('os').environ['LIBROOT'] + '/part13/py')
    import kroot_kl_v1 as KL
    sys.argv = save
    if ks is not None:
        os.environ['KR_KINDS'] = ks
    return KL

KL = load()
G, LK, E5T, mp = KL.G, KL.LK, KL.E5T, KL.mp
D40, SC80 = KL.D40, KL.SC80

def dyad(x, up, bits=40):
    x = F(x)
    if x == 0:
        return F(0)
    sh = bits - (x.numerator.bit_length() - x.denominator.bit_length())
    y = x * F(2) ** sh
    n = -((-y.numerator) // y.denominator) if up else y.numerator // y.denominator
    return F(n) / F(2) ** sh

def root(x, k, up, bits=40):
    x = F(x)
    if x <= 0:
        return F(0)
    ex = (x.numerator.bit_length() - x.denominator.bit_length()) // k
    sh = bits - ex
    y = x * F(2) ** (k * sh)
    lo, hi = 0, 1 << (bits + 4)
    n = y.numerator // y.denominator
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid ** k <= n:
            lo = mid
        else:
            hi = mid
    r = lo
    if up and F(r) ** k < y:
        r += 1
    return F(r) / F(2) ** sh

def ph_steps(kn, ql, m5h, sg, rf, mu=0):
    V, ce = G.V, G.ce
    si = SC80 if sg else -SC80
    j = 26 if rf else 25
    return [ce(40, ['mul', V(37), V(37)]), ce(41, ['mul', V(40), V(37)]), ce(42, ['mul', V(32), V(32)]),
            ce(43, ['conj', V(j)]), ce(44, ['mul', V(43), V(43)]), ce(45, ['mul', V(44), V(44)]), ce(46, ['mul', V(45), V(43)]),
            ce(47, ['mul', V(41), V(42)]), ce(48, ['mul', V(32), ['conj', V(32)]]), ce(49, ['mul', V(37), ['conj', V(37)]]),
            ce(50, ['mul', V(47), V(46)]),
            ce(51, ['mul', V(j), V(43)]), ce(52, ['mul', V(51), V(51)]), ce(53, ['mul', V(48), V(49)]), ce(54, ['mul', V(53), V(52)]),
            ce(55, ['mul', V(27), V(54)]),
            ce(56, ['add', ['mul', ['cst', -kn, -si], V(50)], ['mul', ['cst', 0, -mu], V(55)]]),
            ce(57, ['add', ['mul', ['cst', kn, -si], V(50)], ['mul', ['cst', 0, -mu], V(55)]]),
            ce(58, ['sub', V(49), ['mul', ['cst', ql, 0], V(48)]]),
            ce(59, ['sub', ['mul', ['cst', m5h, 0], V(48)], ['mul', V(25), ['conj', V(25)]]])]

def tm_of(O, regof, regs, k):
    return G.C.tget(O, regs, regof[k])

def arr(KM, z):
    ms = G.T.monos(KM.L.D)
    u = 2.0 ** (-KM.S)
    dr, di = G.T.digits(KM, z[0]), G.T.digits(KM, z[1])
    return np.array([float(dr[t]) for t in ms]) * u, np.array([float(di[t]) for t in ms]) * u, float(z[0].e) * u, float(z[1].e) * u

def best_lam(T, M):
    Tr, Ti, er, ei = T
    _, Mi, _, em = M
    rr = np.abs(Tr).sum() + er
    top = np.abs(Mi).max()
    if top > 0:
        ok = np.abs(Mi[1:]) > 1e-9 * top
        lam = np.concatenate(([0.0], -Ti[1:][ok] / Mi[1:][ok]))
    else:
        lam = np.zeros(1)
    c = Ti[0] + lam * Mi[0]
    r = np.abs(Ti[1:][None, :] + lam[:, None] * Mi[1:][None, :]).sum(axis=1) + ei + np.abs(lam) * em
    kap = (np.abs(c) - r) / rr
    i = int(np.argmax(kap))
    with np.errstate(divide='ignore', invalid='ignore'):
        w = np.where(np.abs(c) > 0, r / np.abs(c), 1e99)
    return float(kap[i]), float(lam[i]), bool(c[i] > 0), float(w.min())

def best_width(T, M):
    Ti, ei = T[1], T[3]
    Mi, em = M[1], M[3]
    top = np.abs(Mi).max()
    if top > 0:
        ok = np.abs(Mi[1:]) > 1e-9 * top
        lam = np.concatenate(([0.0], -Ti[1:][ok] / Mi[1:][ok]))
    else:
        lam = np.zeros(1)
    c = Ti[0] + lam * Mi[0]
    r = np.abs(Ti[1:][None, :] + lam[:, None] * Mi[1:][None, :]).sum(axis=1) + ei + np.abs(lam) * em
    with np.errstate(divide='ignore', invalid='ignore'):
        w = np.where(np.abs(c) > 0, r / np.abs(c), 1e99)
    i = int(np.argmin(w))
    return float(lam[i]), float(w[i])

def ph_probe(KM, O, env, sgn, info, node=None):
    base = G.dfm_steps(sgn) + E5T.en_base(G, sgn)
    best = None
    for rf in (True, False):
        R = G.run9(KM, O, env, base + ph_steps(1 << 78, 1 << 40, 1 << 90, True, rf)[:16])
        if R is None:
            continue
        gr, regof, regs = R
        zT, zM, z27 = tm_of(O, regof, regs, 50), tm_of(O, regof, regs, 55), tm_of(O, regof, regs, 27)
        b = best_lam(arr(KM, zT), arr(KM, zM))
        if node is not None:
            node.setdefault('TM', []).append((zT, zM))
            node['M'] = z27
            node['base'] = [tm_of(O, regof, regs, k) for k in (37, 32, 25, 26)]
        if best is None or b[0] > best[0][0]:
            best = (b, rf, R)
            if node is not None:
                node.update(T=zT, Mx=zM)
    if best is None:
        info['why'] = 'phase flag0'
        return None
    (kap, lam, pos, w), rf, (gr, regof, regs) = best
    info.update(ph_w=w, kap=kap)
    if kap <= 0:
        info['why'] = 'phase crosses 0 (width %.2f)' % w
        return None
    return best

def ph_run(KM, O, env, sgn, info, tries=7, node=None):
    base = G.dfm_steps(sgn) + E5T.en_base(G, sgn)
    S = KM.S
    pr = ph_probe(KM, O, env, sgn, info, node)
    if pr is None:
        return None
    (kap, lam, sg, w), rf, (gr, regof, regs) = pr

    def absr(k):
        cr, ci, ee, rr, ri = G.hd_of(KM, O, regs, regof, k)
        sc = mp.mpf(2) ** (-gr['ex'][k] - S)
        c, r = mp.hypot(mp.mpf(cr), mp.mpf(ci)) * sc, mp.hypot(mp.mpf(rr), mp.mpf(ri)) * sc
        return c - r, c + r
    Elo, _ = absr(37)
    Glo, Ghi = absr(32)
    _, Nhi = absr(25)
    if Elo <= 0 or Glo <= 0:
        info['why'] = 'phase: E or GG not away from 0'
        return None
    lt = mp.mpf(lam) * mp.mpf(2) ** (gr['ex'][55] - gr['ex'][50])
    mu = int(mp.nint((lt if sg else -lt) * SC80))
    kap = mp.mpf(kap)
    ql0, m50 = (Elo / Ghi) ** 2, (Nhi / Glo) ** 2
    info['L0_'] = float((ql0 ** 3 / m50 ** 5) ** (mp.mpf(1) / 6))
    if node is not None:
        node['pre'] = (kap, sg, rf, mu, ql0, m50)
        return True
    return ph_final(KM, O, env, sgn, info, (kap, sg, rf, mu, ql0, m50), tries)

def ph_final(KM, O, env, sgn, info, pre, tries=7):
    base = G.dfm_steps(sgn) + E5T.en_base(G, sgn)
    S = KM.S
    kap, sg, rf, mu, ql0, m50 = pre
    fk, fq, fm = mp.mpf('0.97'), mp.mpf('0.99'), mp.mpf('1.01')
    for _ in range(tries):
        kn = int(mp.floor(min(kap, mp.mpf(2) ** 60) * fk * SC80))
        ql = int(mp.floor(ql0 * fq * SC80))
        m5h = int(mp.ceil(m50 * fm * SC80)) + 1
        if kn <= 0 or ql <= 0:
            info['why'] = 'phase constants'
            return None
        R = G.run9(KM, O, env, base + ph_steps(kn, ql, m5h, sg, rf, mu))
        if R is None:
            info['why'] = 'phase flag'
            return None
        gr2, regof2, regs2 = R
        hd = {k: G.hd_of(KM, O, regs2, regof2, k) for k in (56, 57, 58, 59)}
        ok = {k: G.TW.sign_ok(S, hd[k], 0) for k in hd}
        if all(ok.values()):
            break
        if not (ok[56] and ok[57]):
            fk *= mp.mpf('0.8')
        if not ok[58]:
            fq *= mp.mpf('0.8')
        if not ok[59]:
            fm *= mp.mpf('1.3')
    else:
        info['why'] = 'phase atoms %s' % str(ok)
        return None
    info.update(rf=rf, sg=sg, mu=float(mu) / 2.0 ** 80)
    rows = [G.hull([regof2[k]] + list(hd[k])) for k in (56, 57, 58, 59)]
    txt = '{ exL := %s, shs := %s, rows := [%s], k := { kn := %d, ql := %d, m5h := %d, sg := %s, rf := %s, mu := %s } }' % (
        G.ilist(gr2['exlist']), '[%s]' % ', '.join(str(int(x)) for x in gr2['shs']), ', '.join(rows), kn, ql, m5h,
        'true' if sg else 'false', 'true' if rf else 'false', G.num(mu))
    return txt, kn, ql, m5h

def k1q(S0, S1, Wh, L0, chi, w0, P, kn, ql, m5h):
    if not (0 < S0 and 0 <= chi and 0 <= w0 and 0 <= P and 0 < L0):
        return False, 'ranges'
    if not ((1 + S1 ** 2) ** 2 * (1 - S0 ** 2 + S1 ** 4)) ** 3 <= chi ** 4 * S0 ** 12:
        return False, 'chi'
    if not 2 * chi <= w0:
        return False, 'w0 chi'
    if not 2 * (1 + S1 ** 2) ** 3 * Wh <= w0 ** 4:
        return False, 'w0 W'
    if not (S1 ** 2 / (1 + S1 ** 2)) ** 3 * ((w0 + chi) * Wh) <= P ** 3:
        return False, 'P'
    if not L0 ** 6 * F(m5h) ** 5 <= F(ql) ** 3 * F(2) ** 160:
        return False, 'L0'
    c = (1 + P / L0) ** 3 - 1
    if not c ** 2 * (F(2) ** 160 + F(kn) ** 2) < F(kn) ** 2:
        return False, 'K1: kap %.3g against %.3g (L0 %.3g P %.3g W %.3g)' % (kn / 2.0 ** 80, float(c), float(L0), float(P), float(Wh))
    return True, ''

INFL = {'N': '1.3', 'D': '1.3'}

UPFM = [(106, 0), (107, 0), (108, 0), (109, 0), (110, 0), (111, 0), (112, 0), (113, 0), (114, 0), (115, 0), (121, 0),
        (124, 0), (125, 0), (126, 2), (127, 2), (135, 0), (136, 0), (137, 2), (138, 2)]

def try_k1(KM, O, env, path, sgn, info, rounds=6, want_text=True, node=None):
    S = KM.S
    node = {} if node is None else node
    if ph_run(KM, O, env, sgn, info, node=node) is None:
        return None
    pre = node['pre']
    kn, ql, m5h = int(mp.floor(min(pre[0], mp.mpf(2) ** 60) * mp.mpf('0.95') * SC80)), int(mp.floor(pre[4] * mp.mpf('0.98') * SC80)), int(mp.ceil(pre[5] * mp.mpf('1.02') * SC80)) + 1
    if kn <= 0 or ql <= 0:
        info['why'] = 'phase constants'
        return None
    phtxt = None
    L0 = root(F(ql) ** 3 * F(2) ** 160 / F(m5h) ** 5, 6, False)
    info.update(L0=float(L0))
    base = G.dfm_steps(sgn)
    st0, sl0 = G.wb_steps(sgn, 0, 0, 0, 0, 0, 0, 0, low=(0, 0, 0, 0))
    st0 = KL.renorm4(st0) + [G.ce(120, ['mul', G.V(95), G.V(43)]), G.ce(121, ['mul', G.V(120), G.V(43)])]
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
    node['ND'] = [tm_of(O, regof, regs, k) for k in (90, 91, 25)]
    relD = rD / abs(cD) if abs(cD) > 0 else mp.inf
    info.update(relN=float(rN / abs(cN)) if abs(cN) > 0 else 1e99, relD=float(relD) if relD != mp.inf else 1e99)
    if relD >= mp.mpf('0.95'):
        info['why'] = 'rel D %.2f' % float(relD)
        return None
    bn, n5, Gt = g(sl0['Bn']), g(25), g(sl0['Gt'])
    oms = [g(k)[0] for k in sl0['om']]
    if Gt[0] <= 0 or n5[0] <= 0 or min(oms) <= 0:
        info['why'] = 'bounds G %s n5 %s om %s' % (mp.nstr(Gt[0], 2), mp.nstr(n5[0], 2), mp.nstr(min(oms), 2))
        return None
    c0, _, _, r0, _ = G.F.hull_data(KM, env[2])
    s_lo, s_hi = (c0 - r0) * mp.mpf(2) ** (-S), (c0 + r0) * mp.mpf(2) ** (-S)
    if s_lo <= 0:
        info['why'] = 's range'
        return None
    up = dict(B=bn[1] / Gt[0] ** 2, m=n5[0] / Gt[1], o=min(oms))
    sl = int(mp.floor(s_lo * D40)) - 1
    sh = int(mp.ceil(s_hi * D40)) + 1
    info.update(slo=float(s_lo), shi=float(s_hi))
    fac = {k: mp.mpf(v) for k, v in dict(B='1.03', m='1.02', o='1.02', D='1.05', X='1.02', P='1.02').items()}
    bad = [0]
    for it in range(rounds):
        bb = int(mp.ceil(up['B'] * fac['B'] * D40)) + 1
        mb = int(mp.floor(up['m'] / fac['m'] * D40)) - 1
        om = int(mp.floor(up['o'] / fac['o'] * D40)) - 1
        XA, YA = KL.box_consts(KM, O, regs, regof, gr, 121, fac['P'])
        ab = KL.isqrt_floor(XA ** 2 + YA ** 2) // 2 ** 40 + 2
        while not XA ** 2 + YA ** 2 <= ab ** 2 * 2 ** 80:
            ab += 1
        wDr, wDi, tDv = KL.lin_consts(cD, relD, fac['D'])
        tD = max(int(tDv), 0)
        XN, YN = KL.box_consts(KM, O, regs, regof, gr, 90, fac['X'])
        if min(mb, om, sl, tD) <= 0:
            info['why'] = 'constants mb %d om %d sl %d tD %d' % (mb, om, sl, tD)
            return None
        S0, S1 = LK.q40(sl), LK.q40(sh)
        n1h = LK.sqrt_ceil(1 - S0 ** 2 + S1 ** 4)
        Ab, Bb = LK.q40(ab), LK.q40(bb)
        xh = LK.sqrt_ceil((1 + S1 ** 2) ** 3 * n1h ** 3 * Ab ** 2 / S0 ** 2)
        num = (XN ** 2 + YN ** 2) * (wDr ** 2 + wDi ** 2)
        KH = E5T.isqrt_ceil(-(-num // (tD ** 2 * 2 ** 120))) + 1
        v = 1 - S1 ** 2 + S0 ** 4
        n1l = F(math.isqrt((v.numerator * E5T.S40 ** 2) // v.denominator), E5T.S40) if v > 0 else F(0)
        if n1l <= 0:
            info['why'] = 'n1l'
            return None
        Wh = E5T.whi_q(LK.q40(KH), LK.q40(mb), S0, S1, n1l, LK.q40(om), xh, Bb)
        S1b = S1
        chi = root(((1 + S1 ** 2) ** 2 * (1 - S0 ** 2 + S1 ** 4)) ** 3 / S0 ** 12, 4, True)
        w0 = max(2 * chi, root(2 * (1 + S1b ** 2) ** 3 * Wh, 4, True))
        P = root((S1b ** 2 / (1 + S1b ** 2)) ** 3 * ((w0 + chi) * Wh), 3, True)
        ok, why = k1q(S0, S1, Wh, L0, chi, w0, P, kn, ql, m5h)
        kp = kn / 2.0 ** 80
        node['need'] = float((1 + P / L0) ** 3 - 1)
        info.update(Wh=float(Wh), P=float(P), chi=float(chi), w0=float(w0), margin=kp / math.sqrt(1 + kp * kp) / float((1 + P / L0) ** 3 - 1))
        if not ok:
            info['why'] = why
            return None
        if not want_text:
            return 'ok'
        if phtxt is None:
            pf = ph_final(KM, O, env, sgn, info, pre)
            if pf is None:
                return None
            phtxt, kn, ql, m5h = pf
            L0 = root(F(ql) ** 3 * F(2) ** 160 / F(m5h) ** 5, 6, False)
            ok, why = k1q(S0, S1, Wh, L0, chi, w0, P, kn, ql, m5h)
            if not ok:
                info['why'] = why
                return None
        cs = dict(kb=0, ab=ab, bb=bb, mb=mb, om=om, sl=sl, sh=sh, klo=0, alo=0, mB=0, qa=0)
        lk = dict(wNr=0, wNi=0, tN=0, wDr=wDr, wDi=wDi, tD=tD, dK=0)
        ub9 = dict(XN=XN, YN=YN, kh=0, XD=0, YD=0, blo=0, XA=XA, YA=YA)
        st2, _ = KL.wb_steps9(sgn, cs, lk, ub9)
        R = G.run9(KM, O, env, base + st2)
        if R is None:
            info['why'] = 'final flag'
            return None
        gr2, regof2, regs2 = R
        hds = {k: G.hd_of(KM, O, regs2, regof2, k) for k, _ in UPFM}
        bad = [k for k, kd in UPFM if not G.TW.sign_ok(S, hds[k], kd)]
        if not bad:
            break
        if any(KL.KEY10[k] == 's' for k in bad):
            info['why'] = 'atoms s'
            return None
        for kk in set(KL.KEY10[k] for k in bad):
            fac[kk] = fac[kk] * mp.mpf(INFL[kk]) if kk in INFL else 1 + 4 * (fac[kk] - 1)
        info['why'] = 'atoms %s after %d rounds' % (sorted(set(KL.KEY10[k] for k in bad)), it + 1)
    if bad:
        return None

    envok = (0 < sl and 0 < om and XA ** 2 + YA ** 2 <= ab ** 2 * 2 ** 80 and 1 - S0 ** 2 + S1 ** 4 <= n1h ** 2 and 0 <= n1h and
             (1 + S1 ** 2) ** 3 * n1h ** 3 * Ab ** 2 <= xh ** 2 * S0 ** 2 and 0 <= xh and 0 < tD and num <= KH ** 2 * tD ** 2 * 2 ** 120 and
             n1l ** 2 <= 1 - S1 ** 2 + S0 ** 4 and 0 < n1l and 0 < mb)
    if not envok:
        info['why'] = 'envUp recheck'
        return None
    rows = ', '.join(G.hull([regof2[k]] + list(hds[k])) for k, _ in UPFM)
    qt = KL.qtxt
    info.update(form='k1')
    info.pop('why', None)
    return ('.k1 { path := %s, up := { exL := %s, shs := %s, rows := [%s], ab := %d, bb := %d, mb := %d, om := %d, sl := %d, sh := %d, wDr := %s, wDi := %s, '
            'tD := %d, XN := %d, YN := %d, XA := %d, YA := %d, KH := %d, n1h := %s, n1l := %s, xh := %s }, ph := %s, L0 := %s, chi := %s, '
            'w0 := %s, P := %s }') % (
        G.lpath(path), G.ilist(gr2['exlist']), json.dumps(gr2['shs']), rows, ab, bb, mb, om, sl, sh, G.num(wDr), G.num(wDi), tD, XN, YN, XA, YA, KH,
        qt(n1h), qt(n1l), qt(xh), phtxt, qt(L0), qt(chi), qt(w0), qt(P))

def read_rec(spec):
    fn, _, idx = spec.partition(':')
    import gzip
    op = gzip.open(fn, 'rt') if fn.endswith('.gz') else open(fn)
    lines = op.read().splitlines()
    return json.loads(lines[1 + int(idx or 0)]) if lines[0].startswith('{"header"') else json.loads(lines[int(idx or 0)])

def rec_env(r, W=192):
    c = dict(pc=r['box']['pc'], h=r['box']['h'], x0=r['seed']['x0'], y0=r['seed']['Y0'], rR=r['radii']['rR'], rI=r['radii']['rI'])
    return G.root_env(c, G.kits(64, W))

def tree(KM, O, env, path, sgn, kinds, maxd, st, depth=0):
    for kd in kinds:
        info, t0 = {}, time.time()
        if kd == 'm':
            t = G.try_m(KM, O, env, path, sgn)
        elif kd == 'l':
            t = G.try_l(KM, O, env, path, sgn)
        elif kd == '1':
            t = try_k1(KM, O, env, path, sgn, info)
        elif kd == 'e':
            t = KL.try_kl10(KM, O, env, path, sgn, info, e5=True)
        elif kd == 'k':
            t = KL.try_kl10(KM, O, env, path, sgn, info)
        elif kd == 'r':
            t = KL.try_r(KM, O, env, path, sgn, info)
        else:
            raise ValueError(kd)
        st['s_' + kd] = st.get('s_' + kd, 0) + time.time() - t0
        if t is not None:
            st['n_' + kd] = st.get('n_' + kd, 0) + 1
            st['depth'] = max(st.get('depth', 0), depth)
            if kd == '1':
                st['mg'] = min(st.get('mg', 1e99), info['margin'])
            return '.leaf', [t]
        if kd in '1e' and 'why' in info:
            st.setdefault('why', []).append([''.join('%d%s' % (a, 'h' if b else 'l') for a, b in path), kd, info['why'][:150]])
    if depth >= maxd:
        st.setdefault('open', []).append(''.join('%d%s' % (a, 'h' if b else 'l') for a, b in path))
        return None
    ax = depth % 3
    res = []
    for half in (False, True):
        r = tree(KM, O, [G.RT.cres(KM, ax, half, z) for z in env], path + [[ax, half]], sgn, kinds, maxd, st, depth + 1)
        if r is None and not st.get('cont'):
            return None
        res.append(r)
    if res[0] is None or res[1] is None:
        return None
    return '(.node %d %s %s)' % (ax, res[0][0], res[1][0]), res[0][1] + res[1][1]

def main():
    if sys.argv[1] == 'one':
        r = read_rec(sys.argv[2])
        sgn = 1 if sys.argv[3] == 'A' else -1
        W = int(os.environ.get('K1_W', '192'))
        KM, O, env = rec_env(r, W)
        path = []
        for tok in (sys.argv[4].split(',') if len(sys.argv) > 4 and sys.argv[4] else []):
            env = [G.RT.cres(KM, int(tok[0]), tok[1] == '+', z) for z in env]
            path.append([int(tok[0]), tok[1] == '+'])
        info, t0 = {}, time.time()
        t = try_k1(KM, O, env, path, sgn, info)
        print(r['id'], sys.argv[3], 'OK' if t else 'OPEN', 'secs %.1f' % (time.time() - t0), json.dumps(info))
        if t and len(sys.argv) > 5:
            with open(sys.argv[5], 'x') as g:
                g.write(t + '\n')
        return
    lst, out = sys.argv[2], sys.argv[3]
    maxd = int(sys.argv[4]) if len(sys.argv) > 4 else 6
    kinds = sys.argv[5] if len(sys.argv) > 5 else 'ml1'
    with open(out, 'a') as g:
        for ln in open(lst):
            if not ln.strip() or ln.startswith('#'):
                continue
            cert, lift, const, W, path, rec = ln.rstrip('\n').split('\t')
            r = read_rec(rec)
            KM, O, env = rec_env(r, int(W))
            pth = [[int(s[0]), s[1] == '+'] for s in path.split(',')] if path not in ('', '-') else []
            st, t0 = dict(cont=os.environ.get('K1_CONT', '1') == '1'), time.time()
            res = tree(KM, O, env, [], 1 if lift == 'A' else -1, kinds, maxd, st)
            row = dict(cert=cert, lift=lift, constant=const, W=int(W), path=pth, rec=r, ok=res is not None, tree=res[0] if res else None,
                       leaves=res[1] if res else [], stats=st, secs=round(time.time() - t0, 1), kinds=kinds, maxd=maxd)
            g.write(json.dumps(row) + '\n')
            g.flush()
            print(cert, lift, path, 'ok' if res else 'OPEN %d' % len(st.get('open', [])), 'leaves', len(res[1]) if res else '-',
                  {k: (round(v, 2) if isinstance(v, float) else v) for k, v in st.items() if k not in ('why', 'open')}, 'secs', row['secs'], flush=True)

if __name__ == '__main__':
    main()
