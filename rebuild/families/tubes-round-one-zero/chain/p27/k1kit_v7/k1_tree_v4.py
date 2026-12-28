import json
import math
import os
import sys
import time
from fractions import Fraction as F

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import k1_lift_v7 as L
K = L.K
G, LK, E5T, KL, mp = K.G, K.LK, K.E5T, K.KL, K.mp
D40, SC80 = K.D40, K.SC80
root, dyad, qt = K.root, K.dyad, KL.qtxt


def ph_steps(kn, ql, m5h, sg, rf, mus):
    V, ce = G.V, G.ce
    si = SC80 if sg else -SC80
    st = K.ph_steps(kn, ql, m5h, sg, rf)[:16]
    m, m0, m1, m2 = (int(x) for x in mus)
    x = ['add', ['add', ['add', ['cst', 0, -m], ['mul', ['cst', 0, -m0], V(0)]], ['mul', ['cst', 0, -m1], V(1)]], ['mul', ['cst', 0, -m2], V(2)]]
    return st + [ce(56, ['mul', x, V(55)]), ce(57, ['add', ['mul', ['cst', -kn, -si], V(50)], V(56)]), ce(58, ['add', ['mul', ['cst', kn, -si], V(50)], V(56)]),
                 ce(59, ['sub', V(49), ['mul', ['cst', ql, 0], V(48)]]), ce(60, ['sub', ['mul', ['cst', m5h, 0], V(48)], ['mul', V(25), ['conj', V(25)]]])]


_SH = {}


def shift(KM, q, a):
    if a not in _SH:
        ms = G.T.monos(KM.L.D)
        ix = {t: i for i, t in enumerate(ms)}
        s, d = [], []
        for i, t in enumerate(ms):
            u = list(t)
            u[a] += 1
            j = ix.get(tuple(u))
            if j is not None:
                s.append(i)
                d.append(j)
        _SH[a] = (np.array(s), np.array(d))
    out = np.zeros_like(q)
    out[_SH[a][1]] = q[_SH[a][0]]
    return out


def multiplier(KM, T, M):
    Tr, Ti, er, ei = T
    _, Mi, _, em = M
    rr = np.abs(Tr).sum() + er
    B = [Mi] + [shift(KM, Mi, a) for a in range(3)]
    cand = [np.zeros(4)]
    l1, _ = K.best_width(T, M)
    cand.append(np.array([l1, 0, 0, 0]))
    cand.append(np.array([K.best_lam(T, M)[1], 0, 0, 0]))
    A = np.array([Ti] + B)
    sc = np.maximum(np.abs(A).max(axis=1), 1e-300)
    A = A / sc[:, None]
    a0, N = A[:, 0], A[:, 1:]
    w, eps = np.ones(N.shape[1]), 1.0
    for it in range(24):
        H = (N * w) @ N.T
        H = H + 1e-14 * np.trace(H) * np.eye(5)
        try:
            y = np.linalg.solve(H, a0)
        except np.linalg.LinAlgError:
            break
        q = a0 @ y
        if not np.isfinite(q) or q == 0:
            break
        x = y / q
        r = np.abs(x @ N)
        if abs(x[0]) > 1e-12 and it >= 2:
            be = x / sc
            cand.append(be[1:] / be[0])
        eps = max(eps * 0.5, 1e-9)
        w = 1.0 / np.maximum(r, eps * max(r.max(), 1e-300))
    C = np.array(cand)
    R = Ti[None, :] + C @ np.array(B)
    c = R[:, 0]
    r = np.abs(R[:, 1:]).sum(axis=1) + ei + np.abs(C).sum(axis=1) * em
    kap = (np.abs(c) - r) / rr
    i = int(np.argmax(kap))
    with np.errstate(divide='ignore', invalid='ignore'):
        wd = np.where(np.abs(c) > 0, r / np.abs(c), 1e99)
    j = int(np.argmin(wd)) if kap[i] <= 0 else i
    return float(kap[i]), float(wd[j]), C[j], bool(c[j] > 0), (R[j], float(ei + np.abs(C[j]).sum() * em))


def phase(KM, O, env, sgn, node):
    base = G.dfm_steps(sgn) + E5T.en_base(G, sgn)
    best = None
    for rf in (True, False):
        R = G.run9(KM, O, env, base + K.ph_steps(1 << 78, 1 << 40, 1 << 90, True, rf)[:16])
        if R is None:
            continue
        gr, regof, regs = R
        T, M = K.arr(KM, K.tm_of(O, regof, regs, 50)), K.arr(KM, K.tm_of(O, regof, regs, 55))
        m = multiplier(KM, T, M)
        if best is None or (m[0], -m[1]) > (best[0][0], -best[0][1]):
            best = (m, rf, R)
            node.update(M=K.tm_of(O, regof, regs, 27), base=[K.tm_of(O, regof, regs, k) for k in (37, 32, 25, 26)])
    if best is None:
        node['why'] = 'phase flag'
        return None
    (kap, w, lam, sg, res), rf, (gr, regof, regs) = best
    node.update(w=w, res=res, kap=kap)
    if kap <= 0:
        node['why'] = 'phase crosses 0 (width %.2f)' % w
        return None
    S = KM.S

    def absr(k):
        cr, ci, ee, rr, ri = G.hd_of(KM, O, regs, regof, k)
        sc = mp.mpf(2) ** (-gr['ex'][k] - S)
        c, r = mp.hypot(mp.mpf(cr), mp.mpf(ci)) * sc, mp.hypot(mp.mpf(rr), mp.mpf(ri)) * sc
        return c - r, c + r
    Elo, _ = absr(37)
    Glo, Ghi = absr(32)
    _, Nhi = absr(25)
    if Elo <= 0 or Glo <= 0:
        node['why'] = 'E or GG not away from 0'
        node['kap'] = -1.0
        return None
    f = mp.mpf(2) ** (gr['ex'][55] - gr['ex'][50])
    lt = [mp.mpf(float(x)) * f for x in lam]
    mu = lt[0]
    out = []
    for a in range(3):
        cr, _, _, _ = K.arr(KM, env[a])
        ms = G.T.monos(KM.L.D)
        h = cr[[i for i, t in enumerate(ms) if t[a] == 1 and sum(t) == 1][0]]
        b = lt[a + 1] / mp.mpf(float(h)) if h != 0 else mp.mpf(0)
        mu -= b * mp.mpf(float(cr[0]))
        out.append(b)
    s_ = 1 if sg else -1
    mus = [int(mp.nint(s_ * x * SC80)) for x in [mu] + out]
    ql0, m50 = (Elo / Ghi) ** 2, (Nhi / Glo) ** 2
    L0 = float((ql0 ** 3 / m50 ** 5) ** (mp.mpf(1) / 6)) * 0.985
    k_ = kap * 0.975
    sig = k_ / math.sqrt(1 + k_ * k_)
    node.update(pre=(kap, sg, rf, mus, ql0, m50), need=0.985 * L0 * (math.expm1(math.log1p(sig) / 3)), sig=sig, L0=L0)
    return kap


def phq(kn, ql, m5h, L0, P):
    return (0 <= P and 0 < L0 and L0 ** 6 * F(m5h) ** 5 <= F(ql) ** 3 * F(2) ** 160 and
            ((1 + P / L0) ** 3 - 1) ** 2 * (F(2) ** 160 + F(kn) ** 2) < F(kn) ** 2)


def ph_text(KM, O, env, sgn, node, P):
    base = G.dfm_steps(sgn) + E5T.en_base(G, sgn)
    kap, sg, rf, mus, ql0, m50 = node['pre']
    fk, fq, fm = mp.mpf('0.985'), mp.mpf('0.99'), mp.mpf('1.01')
    for _ in range(24):
        kn = int(mp.floor(min(mp.mpf(kap), mp.mpf(2) ** 60) * fk * SC80))
        ql, m5h = int(mp.floor(ql0 * fq * SC80)), int(mp.ceil(m50 * fm * SC80)) + 1
        if kn <= 0 or ql <= 0:
            return None
        R = G.run9(KM, O, env, base + ph_steps(kn, ql, m5h, sg, rf, mus))
        if R is None:
            return None
        gr, regof, regs = R
        hd = {k: G.hd_of(KM, O, regs, regof, k) for k in (57, 58, 59, 60)}
        ok = {k: G.TW.sign_ok(KM.S, hd[k], 0) for k in hd}
        if all(ok.values()):
            L0 = root(F(ql) ** 3 * F(2) ** 160 / F(m5h) ** 5, 6, False)
            if not phq(kn, ql, m5h, L0, P):
                return None
            rows = [G.hull([regof[k]] + list(hd[k])) for k in (57, 58, 59, 60)]
            return ('(.ph { exL := %s, shs := %s, rows := [%s], k := { kn := %d, ql := %d, m5h := %d, sg := %s, rf := %s, mu := %s, mu0 := %s, mu1 := %s, mu2 := %s } } %s)' % (
                G.ilist(gr['exlist']), '[%s]' % ', '.join(str(int(x)) for x in gr['shs']), ', '.join(rows), kn, ql, m5h, 'true' if sg else 'false',
                'true' if rf else 'false', G.num(mus[0]), G.num(mus[1]), G.num(mus[2]), G.num(mus[3]), qt(L0)))
        if not (ok[57] and ok[58]):
            fk *= mp.mpf('0.97')
        if not ok[59]:
            fq *= mp.mpf('0.97')
        if not ok[60]:
            fm *= mp.mpf('1.03')
    return None


UPFM = [(109, 0), (110, 0), (111, 2), (112, 2), (116, 0), (117, 0), (118, 2), (119, 2)] + [(k, 0) for k in range(120, 130)]
_CH = {}


def up_steps(sgn, d):
    if sgn not in _CH:
        st, _ = G.wb_steps(sgn, 0, 0, 0, 0, 0, 0, 0, low=(0, 0, 0, 0))
        st = KL.renorm4(st)[:76]
        assert st[0]['slot'] == 28 and st[-1]['slot'] == 103
        _CH[sgn] = G.dfm_steps(sgn) + st
    V, ce = G.V, G.ce
    J = lambda k: ['mul', V(k), ['conj', V(k)]]
    out = [dict(slot=104, kind='rcp', x=91), ce(105, ['mul', V(90), V(104)]), ce(106, ['mul', V(95), V(43)]), ce(107, ['mul', V(106), V(43)]),
           ce(108, ['mul', ['cst', d['w1r'], d['w1i']], ['mul', V(105), V(107)]]), ce(113, ['mul', V(96), V(43)]), ce(114, ['mul', V(113), V(43)]),
           ce(115, ['mul', ['cst', d['w2r'], d['w2i']], ['mul', V(105), V(114)]])]
    for k, z, X, Y in ((109, 108, d['XA'], d['YA']), (116, 115, d['XB'], d['YB'])):
        out += [ce(k, ['sub', ['cst', X, 0], V(z)]), ce(k + 1, ['add', ['cst', X, 0], V(z)]), ce(k + 2, ['sub', ['cst', 0, Y], V(z)]), ce(k + 3, ['add', ['cst', 0, Y], V(z)])]
    out += [ce(120, ['mul', V(91), ['cst', d['wDr'], d['wDi']]]), ce(121, ['sub', ['mul', V(45), ['cst', d['w5r'], d['w5i']]], ['cst', d['t5'], 0]])]
    out += [ce(122 + i, ['sub', J(98 + i), ['cst', d['om'] ** 2, 0]]) for i in range(6)]
    out += [ce(128, ['sub', V(2), ['cst', d['sl'] * 2 ** 40, 0]]), ce(129, ['sub', ['cst', d['sh'] * 2 ** 40, 0], V(2)])]
    return _CH[sgn] + sorted(out, key=lambda s: s['slot'])


UP0 = dict(w1r=SC80, w1i=0, w2r=SC80, w2i=0, XA=0, YA=0, XB=0, YB=0, wDr=SC80, wDi=0, w5r=SC80, w5i=0, t5=0, om=0, sl=0, sh=2 ** 40)


def up_probe(KM, O, env, sgn, node):
    S = KM.S
    R = G.run9(KM, O, env, up_steps(sgn, UP0))
    if R is None:
        R1 = G.run9(KM, O, env, up_steps(sgn, UP0)[:95])
        if R1 is not None:
            node['ND'] = [K.tm_of(O, R1[1], R1[2], k) for k in (90, 91, 25)]
        node['why'] = 'W program flag'
        return None
    gr, regof, regs = R

    def rect(k):
        cr, ci, _, rr, ri = G.hd_of(KM, O, regs, regof, k)
        sc = mp.mpf(2) ** (-gr['ex'][k] - S)
        return mp.mpf(cr) * sc, mp.mpf(ci) * sc, mp.mpf(rr) * sc, mp.mpf(ri) * sc
    node['ND'] = [K.tm_of(O, regof, regs, k) for k in (90, 91, 25)]
    out = {}
    for k, nm in ((108, 'A2'), (115, 'B2')):
        cr, ci, rr, ri = rect(k)
        out[nm] = (mp.mpc(cr, ci), mp.hypot(rr, ri))
    for k, nm in ((91, 'D'), (45, 'M')):
        cr, ci, rr, ri = rect(k)
        c, r = mp.mpc(cr, ci), mp.hypot(rr, ri)
        if abs(c) <= r:
            node['why'] = '%s not away from 0' % nm
            return None
        out[nm] = (c, r / abs(c))
    oms = [G.abs_iv(KM, O, regs, regof, gr, k)[0] for k in range(98, 104)]
    if min(oms) <= 0:
        node['why'] = 'omega not away from 0'
        return None
    c0, _, _, r0, _ = G.F.hull_data(KM, env[2])
    s_lo, s_hi = (c0 - r0) * mp.mpf(2) ** (-S), (c0 + r0) * mp.mpf(2) ** (-S)
    if s_lo <= 0:
        node['why'] = 's range'
        return None
    out.update(o=min(oms), sl=int(mp.floor(s_lo * D40)) - 1, sh=int(mp.ceil(s_hi * D40)) + 1)
    return out


FAC0 = dict(A='1.01', B='1.01', M='1.03', o='1.01')
FLOOR = 1 << 30


def fun(c, rel, f):
    k = int(mp.nint(mp.log(abs(c), 2)))
    w = mp.mpf(2) ** k / c
    tq = mp.mpf(2) ** k * (1 - f * rel - mp.mpf('0.003'))
    return int(mp.nint(w.real * SC80)), int(mp.nint(w.imag * SC80)), (int(mp.floor(tq * SC80)) if tq > 0 else 0)


def up_consts(KM, O, pb, fac, al):
    bx = {}
    for k, f in (('A2', 'A'), ('B2', 'B')):
        c, r = pb[k]
        m = max(0, min(70, int(mp.ceil(mp.log(max(abs(c) + r, mp.mpf(2) ** -200), 2)))))
        w = mp.mpf(2) ** -m * (mp.conj(c) / abs(c) if abs(c) > 0 else 1)
        s_ = mp.mpf(2) ** -m
        bx[k] = (int(mp.nint(w.real * SC80)), int(mp.nint(w.imag * SC80)), max(int(mp.ceil((abs(c) + r) * s_ * fac[f] * SC80)), FLOOR),
                 max(int(mp.ceil(r * s_ * fac[f] * SC80)), FLOOR))
    (w1r, w1i, XA, YA), (w2r, w2i, XB, YB) = bx['A2'], bx['B2']
    wDr, wDi, _ = fun(pb['D'][0], pb['D'][1], 1)
    w5r, w5i, t5 = fun(pb['M'][0], pb['M'][1], fac['M'])
    om, sl, sh = int(mp.floor(pb['o'] / fac['o'] * D40)) - 1, pb['sl'], pb['sh']
    if min(om, sl, t5) <= 0:
        return None
    S0, S1, oq = LK.q40(sl), LK.q40(sh), LK.q40(om)
    Az, Bz = root(F(XA ** 2 + YA ** 2, 2 ** 40 * (w1r ** 2 + w1i ** 2)), 2, True), root(F(XB ** 2 + YB ** 2, 2 ** 40 * (w2r ** 2 + w2i ** 2)), 2, True)
    mb = root(F(t5) ** 2 / (F(w5r) ** 2 + F(w5i) ** 2), 2, False)
    n1l = root(1 - S1 ** 2 + S0 ** 4, 2, False) if 1 - S1 ** 2 + S0 ** 4 > 0 else F(0)
    if n1l <= 0 or mb <= 0:
        return None
    n1h = root(1 - S0 ** 2 + S1 ** 4, 2, True)
    xf = lambda n: root((1 + S1 ** 2) ** 3 * n ** 3 * Az ** 2 / S0 ** 2, 2, True)
    wh = lambda n1, xh: ((1 + S1 ** 4) * (xh + S1 ** 2 * Bz) / ((1 + S0 ** 2) * n1 * oq ** 2)) ** 3 / mb ** 4
    fr = (S1 ** 2 / (1 + S1 ** 2)) ** 3
    xh = xf(n1h)
    W = wh(n1l, xh)
    chi = root(((1 + S1 ** 2) ** 2 * (1 - S0 ** 2 + S1 ** 4)) ** 3 / S0 ** 12, 4, True)
    w0 = max(2 * chi, root(2 * (1 + S1 ** 2) ** 3 * W, 4, True))
    P = root(fr * ((w0 + chi) * W), 3, True)
    d = dict(w1r=w1r, w1i=w1i, w2r=w2r, w2i=w2i, XA=XA, YA=YA, XB=XB, YB=YB, wDr=wDr, wDi=wDi, w5r=w5r, w5i=w5i, t5=t5, om=om, sl=sl, sh=sh, Az=Az, Bz=Bz, mb=mb, n1h=n1h, n1l=n1l, xh=xh, W=W, chi=chi, w0=w0, P=P,
             n1h1=F(0), n1l1=F(0), xh1=F(0), chi1=F(0), w01=F(0), W1=None, S0=S0, S1=S1)
    if al:
        n1h1, n1l1 = dyad(1 + S1 ** 2, True, 60), dyad(1 + S0 ** 2, False, 60)
        xh1 = xf(n1h1)
        W1 = wh(n1l1, xh1)
        chi1 = dyad((1 + S1 ** 2) ** 3 / S0 ** 3, True)
        w01 = max(2 * chi1, root(2 * (1 + S1 ** 2) ** 3 * W1, 4, True))
        P1 = root(fr * ((w01 + chi1) * W1), 3, True)
        d.update(n1h1=n1h1, n1l1=n1l1, xh1=xh1, chi1=chi1, w01=w01, W1=W1, P=max(P, P1))
    return d


def upq(d, al):
    S0, S1, Az = d['S0'], d['S1'], d['Az']
    fr = (S1 ** 2 / (1 + S1 ** 2)) ** 3
    ok = (0 < d['sl'] and 0 < d['om'] and 0 <= Az and 0 < d['w1r'] ** 2 + d['w1i'] ** 2 and d['XA'] ** 2 + d['YA'] ** 2 <= Az ** 2 * 2 ** 40 * (d['w1r'] ** 2 + d['w1i'] ** 2) and 0 <= d['Bz'] and
          0 < d['w2r'] ** 2 + d['w2i'] ** 2 and d['XB'] ** 2 + d['YB'] ** 2 <= d['Bz'] ** 2 * 2 ** 40 * (d['w2r'] ** 2 + d['w2i'] ** 2) and 0 < d['mb'] and
          d['mb'] ** 2 * (F(d['w5r']) ** 2 + F(d['w5i']) ** 2) <= F(d['t5']) ** 2 and 1 - S0 ** 2 + S1 ** 4 <= d['n1h'] ** 2 and 0 <= d['n1h'] and
          (1 + S1 ** 2) ** 3 * d['n1h'] ** 3 * Az ** 2 <= d['xh'] ** 2 * S0 ** 2 and 0 <= d['xh'] and d['n1l'] ** 2 <= 1 - S1 ** 2 + S0 ** 4 and 0 < d['n1l'] and
          0 <= d['P'] and 0 <= d['chi'] and 0 <= d['w0'] and ((1 + S1 ** 2) ** 2 * (1 - S0 ** 2 + S1 ** 4)) ** 3 <= d['chi'] ** 4 * S0 ** 12 and
          2 * d['chi'] <= d['w0'] and 2 * (1 + S1 ** 2) ** 3 * d['W'] <= d['w0'] ** 4 and fr * ((d['w0'] + d['chi']) * d['W']) <= d['P'] ** 3)
    if ok and al:
        ok = ((1 + S1 ** 2) ** 3 <= d['chi1'] * S0 ** 3 and 0 <= d['chi1'] and 0 <= d['w01'] and 2 * d['chi1'] <= d['w01'] and
              2 * (1 + S1 ** 2) ** 3 * d['W1'] <= d['w01'] ** 4 and fr * ((d['w01'] + d['chi1']) * d['W1']) <= d['P'] ** 3 and 1 + S1 ** 2 <= d['n1h1'] and
              0 < d['n1l1'] <= 1 + S0 ** 2 and (1 + S1 ** 2) ** 3 * d['n1h1'] ** 3 * Az ** 2 <= d['xh1'] ** 2 * S0 ** 2 and 0 <= d['xh1'])
    return ok


def up_P(KM, O, env, sgn, node, al):
    if 'Pb' not in node:
        pb = up_probe(KM, O, env, sgn, node)
        d = up_consts(KM, O, pb, {k: mp.mpf(v) for k, v in FAC0.items()}, al) if pb else None
        node['pb'] = pb
        node['Pb'] = float(d['P']) if d else None
    return node['Pb']


def up_text(KM, O, env, sgn, node, al, Pmax):
    pb = node['pb']
    fac = {k: mp.mpf(v) for k, v in FAC0.items()}
    KEY = {109: 'A', 110: 'A', 111: 'A', 112: 'A', 116: 'B', 117: 'B', 118: 'B', 119: 'B', 121: 'M', 122: 'o', 123: 'o', 124: 'o', 125: 'o', 126: 'o', 127: 'o'}
    for _ in range(7):
        d = up_consts(KM, O, pb, fac, al)
        if d is None or float(d['P']) > Pmax or not upq(d, al):
            node['why'] = 'box data: P %s against %.3g' % ('-' if d is None else '%.3g' % float(d['P']), Pmax)
            return None
        R = G.run9(KM, O, env, up_steps(sgn, d))
        if R is None:
            node['why'] = 'box data: flag'
            return None
        gr, regof, regs = R
        hds = {k: G.hd_of(KM, O, regs, regof, k) for k, _ in UPFM}
        bad = [k for k, kd in UPFM if not G.TW.sign_ok(KM.S, hds[k], kd)]
        if not bad:
            rows = ', '.join(G.hull([regof[k]] + list(hds[k])) for k, _ in UPFM)
            lf = ('{ exL := %s, shs := %s, rows := [%s], w1r := %s, w1i := %s, XA := %d, YA := %d, w2r := %s, w2i := %s, XB := %d, YB := %d, wDr := %s, wDi := %s, w5r := %s, w5i := %s, t5 := %d, om := %d, sl := %d, sh := %d }') % (
                G.ilist(gr['exlist']), json.dumps([int(x) for x in gr['shs']]), rows, G.num(d['w1r']), G.num(d['w1i']), d['XA'], d['YA'], G.num(d['w2r']), G.num(d['w2i']), d['XB'], d['YB'], G.num(d['wDr']), G.num(d['wDi']), G.num(d['w5r']), G.num(d['w5i']),
                d['t5'], d['om'], d['sl'], d['sh'])
            return ('{ lf := %s, %s }' % (lf, ', '.join('%s := %s' % (k, qt(d[k])) for k in (
                'Az', 'Bz', 'mb', 'n1h', 'n1l', 'xh', 'chi', 'w0', 'n1h1', 'n1l1', 'xh1', 'chi1', 'w01', 'P')))), d['P']
        if any(k not in KEY for k in bad):
            node['why'] = 'box data: atoms %s' % bad
            return None
        for k in set(KEY[k] for k in bad):
            fac[k] = fac[k] * mp.mpf('1.15') if k == 'M' else 1 + 3 * (fac[k] - 1)
    node['why'] = 'box data: atoms %s after 7 rounds' % bad
    return None


def pick(KM, node, allowed):
    ms = L.axmask(KM)
    s = np.zeros(3)
    if 'res' not in node:
        d = node['depth']
        return min(allowed, key=lambda a: (a - d) % 3)
    bv = sum(np.minimum(L.relvar(KM, z)[0], 1e3) for z in node['base'])
    bv = bv / max(bv.sum(), 1e-300)
    R, er = node['res']
    q = np.abs(R)
    q[0] = 0
    r = max(q.sum() + er, 1e-300)
    v = np.array([q[m].sum() for m in ms]) / r + er / r * bv
    w = node['w']
    if node['kap'] > 0 and w < 1:
        g1 = np.log((1 - w + 0.5 * w * np.minimum(v, 1.0)) / (1 - w))
        g2 = np.zeros(3)
        for z, p in zip(node.get('ND', []), (1.25, 1.25, 1.7)):
            va, rel = L.relvar(KM, z)
            g2 += p * np.log((1 + rel) / (1 + rel - 0.5 * np.minimum(va, rel)))
        s = (g1 + g2) / max((g1 + g2).max(), 1e-300)
    else:
        s = v
    for ax in allowed:
        s[ax] += sum(1.0 for h in (False, True) if L.mass_closed(KM, G.RT.cres(KM, ax, h, node['M'])))
    return max(allowed, key=lambda a: s[a])


class Stop(Exception):
    pass


def kid(KM, env, ax, h):
    return [G.RT.cres(KM, ax, h, z) for z in env]


def look(KM, O, env, sgn, al, node, Pa):
    t = G.try_m(KM, O, env, [], sgn)
    if t:
        node['m'] = t
        return True
    if phase(KM, O, env, sgn, node) is None:
        return False
    if Pa is not None and Pa <= 0.95 * node['need']:
        return True
    P = up_P(KM, O, env, sgn, node, al)
    if P is not None and P <= 0.95 * node['need']:
        return True
    if P is not None:
        node['why'] = 'P %.3g against %.3g (cone %.3g, L0 %.3g)' % (P, node['need'], node['kap'], node['L0'])
    node['short'] = True
    return False


def build(KM, O, env, sgn, al, depth, di, Pa, st, name, node=None):
    if node is None:
        st['nodes'] += 1
        node = dict(depth=depth)
        ok = look(KM, O, env, sgn, al, node, Pa)
    else:
        ok = node['ok']
    if ok:
        return node
    if depth >= di or time.time() > st['tend'] or st['nodes'] > st['nmax']:
        raise Stop('%s: %s%s' % (name, 'size limit, ' if st['nodes'] > st['nmax'] else 'time limit, ' if time.time() > st['tend'] else '', node.get('why', '')))
    ax = pick(KM, node, (0, 1, 2))
    Pb = node.get('Pb')
    Pn = Pa if Pb is None else (Pb if Pa is None else min(Pa, Pb))
    keep = {k: node[k] for k in ('Pb', 'pb') if k in node}
    lo = build(KM, O, kid(KM, env, ax, False), sgn, al, depth + 1, di, Pn, st, name + '%d-' % ax)
    hi = build(KM, O, kid(KM, env, ax, True), sgn, al, depth + 1, di, Pn, st, name + '%d+' % ax)
    return dict(ax=ax, lo=lo, hi=hi, **keep)


def need_of(n):
    if 'm' in n:
        return None
    if 'ax' in n:
        a = [x for x in (need_of(n['lo']), need_of(n['hi'])) if x is not None]
        n['nd'] = min(a) if a else None
        return n['nd']
    return n['need']


def text(KM, O, env, sgn, al, n, P, st):
    if 'm' in n:
        st['m'] += 1
        return '(.m %s)' % n['m'][3:]
    nd = need_of(n)
    if P is None and nd is not None:
        Pb = up_P(KM, O, env, sgn, n, al)
        if Pb is not None and Pb <= 0.99 * nd:
            u = up_text(KM, O, env, sgn, n, al, nd)
            if u is not None:
                st['up'] += 1
                return '(.up %s %s)' % (u[0], text(KM, O, env, sgn, al, n, u[1], st))
        if 'ax' not in n:
            raise Stop('box data at a leaf: %s' % n.get('why', ''))
    if 'ax' in n:
        return '(.node %d %s %s)' % (n['ax'], text(KM, O, kid(KM, env, n['ax'], False), sgn, al, n['lo'], P, st), text(KM, O, kid(KM, env, n['ax'], True), sgn, al, n['hi'], P, st))
    t = ph_text(KM, O, env, sgn, n, P)
    if t is None:
        raise Stop('phase leaf (final constants)')
    st['ph'] += 1
    return t


def solve(rec, lift, do=2, di=16, al=True, lim=600.0, domax=5, npart=90, pts=True):
    sgn = 1 if lift == 'A' else -1
    rec.setdefault('orders', dict(gR=12, gM=7, cdeg=8, ydeg=4))
    rec.setdefault('kit', dict(S=64, W=192))
    rec.setdefault('cls', 'mix1')
    W, t0 = int(rec['kit']['W']), time.time()
    base = dict(id=rec['id'], lift=lift, module=rec.get('module'), cert=rec.get('cert'), W=W, al=al)
    pt = None
    if pts:
        import k1_pts_v2 as PT
        try:
            pt = PT.scan(rec, lift)
        except Exception as ex:
            pt = dict(err='%r' % ex)
        mar = pt.get('margin' if al else 'mar_ne1')
        if mar is not None and mar < 1:
            return dict(base, ok=False, parts=[], n=0, stats=dict(nodes=0, m=0, ph=0, up=0), why='K1 impossible: margin %.3g at %s' % (mar, pt.get('par')), pt=pt, secs=round(time.time() - t0, 1))
    if 'centre' not in rec:
        rec['centre'] = L.centre(rec)
    par = L.TV.Parent(rec)
    st = dict(nodes=0, m=0, ph=0, up=0, cut=0, tend=t0 + lim, nmax=0)
    parts, todo, why = [], [[]], None
    fs = lambda p: ''.join('%d%s' % (a, '+' if b else '-') for a, b in p)
    while todo:
        path = todo.pop()
        if time.time() > st['tend']:
            why = fs(path) + ' time limit'
            break
        r = par.node(path).get('record') if path else {k: rec[k] for k in ('box', 'seed', 'radii')}
        if r is None:
            if len(path) >= domax:
                why = fs(path) + ' no record'
                break
            ax = len(path) % 3
        else:
            KM, O, env = K.rec_env(r, W)
            st['nodes'] += 1
            node = dict(depth=0)
            node['ok'] = look(KM, O, env, sgn, al, node, None)
            even = [a for a in (0, 1, 2) if int(r['box']['h'][a]) % 2 == 0]
            if node['ok'] or len(path) >= do or not even:
                try:
                    st['nmax'] = st['nodes'] + (npart if len(path) < domax and even else 10 ** 6)
                    s0 = {k: st[k] for k in ('m', 'ph', 'up')}
                    n = build(KM, O, env, sgn, al, 0, di if len(path) < domax and even else di + 6, None, st, '', node)
                    tx = text(KM, O, env, sgn, al, n, None, st)
                except Stop as ex:
                    st.update(s0)
                    if len(path) < domax and even and time.time() < st['tend'] and ('res' in node or 'M' in node):
                        st['cut'] += 1
                        ax = pick(KM, node, even)
                        todo += [path + [(ax, True)], path + [(ax, False)]]
                        continue
                    why = fs(path) + ' / ' + str(ex)
                    break
                parts.append(dict(path=[[a, bool(b)] for a, b in path], rec={k: r[k] for k in ('box', 'seed', 'radii')}, tree=tx))
                continue
            ax = pick(KM, node, even)
        todo += [path + [(ax, True)], path + [(ax, False)]]
    for k in ('tend', 'nmax'):
        st.pop(k)
    return dict(base, ok=why is None, parts=parts if why is None else [], n=len(parts), stats=st, why=why, pt=pt, secs=round(time.time() - t0, 1))


def main():
    rec = K.read_rec(sys.argv[1])
    lift, out = sys.argv[2], sys.argv[3]
    do = int(sys.argv[4]) if len(sys.argv) > 4 else 2
    di = int(sys.argv[5]) if len(sys.argv) > 5 else 16
    al = (sys.argv[6] if len(sys.argv) > 6 else '1') == '1'
    d = solve(rec, lift, do, di, al, float(os.environ.get('K1_SECS', '600')))
    with open(out, 'a') as g:
        g.write(json.dumps(d) + '\n')
    print(d['id'], lift, 'CLOSED' if d['ok'] else 'OPEN', 'pieces', d['n'], 'leaves', d['stats']['m'] + d['stats']['ph'], d['stats'], 'secs', d['secs'], d['why'] or '', flush=True)


if __name__ == '__main__':
    main()
