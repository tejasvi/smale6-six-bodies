import json
import os
import sys
from fractions import Fraction as F

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import k1_tree_v4 as T
K, G, L, mp = T.K, T.G, T.L, T.mp
SC = T.SC80
HALF = SC // 2
V = lambda i: ['var', i]
CS = lambda a, b=0: ['cst', a, b]
M_ = lambda x, y: ['mul', x, y]
A_ = lambda x, y: ['add', x, y]
S_ = lambda x, y: ['sub', x, y]
N_ = lambda x: ['neg', x]
CJ = lambda x: ['conj', x]
IM = lambda e: M_(CS(0, -HALF), S_(e, CJ(e)))
ce = lambda k, x: dict(slot=k, kind='ce', x=x)
rcp = lambda k, j: dict(slot=k, kind='rcp', x=j)


def ren(x):
    if x[0] == 'var':
        return ['var', x[1] if x[1] < 9 else x[1] + 2]
    if x[0] == 'cst':
        return x
    return [x[0]] + [ren(y) for y in x[1:]]


_B = {}


def base_steps(sgn, wd):
    d = dict(T.UP0, wDr=wd[0], wDi=wd[1], sh=0)
    out = []
    for s in T.up_steps(sgn, d):
        k = s['slot'] + 2
        out.append(ce(k, ren(s['x'])) if s['kind'] == 'ce' else rcp(k, s['x'] if s['x'] < 9 else s['x'] + 2))
    assert out[0]['slot'] == 11 and out[-1]['slot'] == 131
    return out


def ext_steps(lw):
    return [ce(132, CS(2 ** 20 * SC)), rcp(133, 132), rcp(134, 102), ce(135, M_(M_(V(134), V(134)), V(134))), ce(136, M_(V(135), V(135))), rcp(137, 47), ce(138, M_(V(137), V(137))),
            ce(139, M_(V(138), V(138))), ce(140, M_(V(136), V(139))), ce(141, M_(V(2), V(2))), ce(142, A_(CS(SC), V(141))), ce(143, M_(M_(V(142), V(142)), V(142))), ce(144, M_(V(141), V(2))),
            ce(145, M_(V(9), V(9))), ce(146, M_(V(145), V(9))), ce(147, S_(CS(SC), M_(M_(V(141), V(141)), V(10)))), ce(148, M_(M_(V(147), V(147)), V(147))), rcp(149, 146),
            ce(150, M_(V(148), M_(V(149), V(149)))), ce(151, M_(V(150), V(140))), ce(152, M_(CJ(V(150)), V(140))), ce(153, IM(V(146))), ce(154, M_(V(110), V(133))), ce(155, M_(V(117), V(133))),
            ce(156, M_(V(154), V(146))), ce(157, M_(V(154), CJ(V(146)))), ce(158, M_(V(154), V(143))), ce(159, M_(V(155), V(144))), rcp(160, 28), ce(161, M_(V(27), V(160))), ce(162, M_(V(0), V(3))),
            ce(163, S_(V(162), CS(lw['xl']))), ce(164, S_(CS(lw['xh']), V(162))), ce(165, S_(V(162), CS(0, lw['yl']))), ce(166, S_(CS(0, lw['yh']), V(162))),
            ce(167, S_(V(2), CS(lw['sl']))), ce(168, S_(CS(lw['sh']), V(2)))]


XE = {0: S_(V(158), V(159)), 1: S_(N_(V(158)), V(159)), 2: S_(V(156), V(155)), 3: S_(N_(V(156)), V(155)), 4: S_(V(157), V(155)), 5: S_(N_(V(157)), V(155))}
KS = {0: 140, 1: 140, 2: 151, 3: 151, 4: 152, 5: 152}
YC = {2: CJ(V(146)), 3: N_(CJ(V(146))), 4: V(146), 5: N_(V(146))}
AE = {2: V(153), 3: N_(V(153)), 4: N_(V(153)), 5: V(153)}


def test_steps(n, j, ty):
    st = [ce(n, XE[j]), ce(n + 1, M_(V(n), V(n))), ce(n + 2, M_(V(KS[j]), M_(V(n + 1), V(n))))]
    W = V(n + 2)
    if ty == 0:
        st += [ce(n + 3, M_(IM(W), AE[j]))]
    elif ty == 1:
        st += [ce(n + 3, N_(M_(IM(M_(W, YC[j])), AE[j])))]
    elif ty in (2, 3):
        st += [ce(n + 3, IM(W)), ce(n + 4, IM(M_(W, YC[j]))), ce(n + 5, M_(V(n + 3), V(n + 3))), ce(n + 6, M_(V(n + 4), V(n + 4))), ce(n + 7, M_(V(143), M_(V(n + 5), V(n + 5)))),
               ce(n + 8, M_(AE[j], M_(V(n + 6), V(n + 4)))), ce(n + 9, S_(V(n + 7), V(n + 8)) if ty == 2 else S_(V(n + 8), V(n + 7)))]
    elif ty == 4:
        st += [ce(n + 3, IM(W))]
    elif ty == 5:
        st += [ce(n + 3, N_(IM(W)))]
    else:
        st += [ce(n + 3, W)]
    return st, st[-1]['slot']


def mul_steps(q, t, mu):
    m, m0, m1, m2, k1, k2 = mu
    e = M_(A_(A_(A_(CS(0, -m), M_(CS(0, -m0), V(0))), M_(CS(0, -m1), V(1))), M_(CS(0, -m2), V(2))), V(161))
    return [ce(q, e), ce(q + 1, M_(CS(k1), V(q))), ce(q + 2, M_(CS(k2), V(q + 1))), ce(q + 3, A_(V(t), V(q + 2)))]


ZP = [('v', 0), ('m', 0, 0), ('c', 1, 0), ('a', 1, 2), ('c', 3, 0), ('r', 4), ('d', 0, 1, 1), ('m', 5, 6), ('d', -1, 0, 1), ('a', 7, 8), ('m', 1, 9), ('a', 10, 2), ('i', 1), ('m', 3, 12), ('m', 13, 11), ('r', 14)]


def env_z(KM, O, env):
    regs, f, _ = G.TW.run_kins(KM, O, [env[2]], ZP)
    if not f:
        return None
    return list(env[:9]) + [G.C.tget(O, regs, 15), G.C.tget(O, regs, 9)]


def run11(KM, O, e11, steps):
    ref = {}
    for i, z in enumerate(e11):
        ref[i] = mp.mpc(mp.mpf(G.E.c0(KM, z[0])), mp.mpf(G.E.c0(KM, z[1]))) * mp.mpf(2) ** (-KM.S)
    try:
        G.EL.run_pt(steps, ref)
    except Exception:
        return None
    gr = G.GR.grade_lean(steps, 11, ref, ix={i: 0 for i in range(11)})
    kins, regof = G.KC.compile_prog(gr['gsteps'], 11)
    try:
        regs, f, _ = G.TW.run_kins(KM, O, list(e11), [tuple(x) for x in kins])
    except Exception:
        return None
    return (gr, regof, regs) if f else None


def _im(a, b):
    v = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return min(v), max(v)


def _z(k, a):
    return (k * a[0], k * a[1]) if k >= 0 else (k * a[1], k * a[0])


def _ad(a, b):
    return a[0] + b[0], a[1] + b[1]


def _excl(c, X, Y, U, k):
    a0, b0, aX, bX, aY, bY, aU, bU = c
    tr = lambda a, b, z: _ad(_z(a, z[0:2]), _z(-b, _im(k, z[2:4])))
    ti = lambda a, b, z: _ad(_z(a, z[2:4]), _z(b, _im(k, z[0:2])))
    re = _ad((a0, a0), _ad(tr(aX, bX, X), _ad(tr(aY, bY, Y), tr(aU, bU, U))))
    im = _ad(_z(b0, k), _ad(ti(aX, bX, X), _ad(ti(aY, bY, Y), ti(aU, bU, U))))
    return re[0] > 0 or re[1] < 0 or im[0] > 0 or im[1] < 0


def law_choices(lw):
    q = {k: F(lw[k], 2 ** 80) for k in ('xl', 'xh', 'yl', 'yh', 'sl', 'sh')}
    sl, sh = q['sl'], q['sh']
    gq = lambda t: t / (1 + t * t)
    a, b = max(sl, F(0)) ** 3, sh ** 3
    U = (2 * a * a / (1 + a * a), 2 * b * b / (1 + b * b), -2 * (gq(b) if b <= 1 else gq(a) if 1 <= a else F(1, 2)), -2 * min(gq(a), gq(b)))
    X = (q['xl'], q['xh'], q['yl'], q['yh'])
    Y = (U[0] - 1 - X[1], U[1] - 1 - X[0], U[2] - X[3], U[3] - X[2])
    out = []
    for ch in range(32):
        sb, e, sr, sc, e3 = [(-1 if (ch >> i) & 1 else 1) for i in range(5)]
        k = (sl ** 3, sh ** 3) if sr > 0 else (-sh ** 3, -sl ** 3)
        c1 = (1, 1, sb, e * sb, sc, e3 * sc, 0, 0)
        c2 = (1 - sc, 1 - e3 * sc, sb - sc, e * sb - e3 * sc, 0, 0, sc, e3 * sc)
        c3 = (1 - sb, 1 - e * sb, 0, 0, sc - sb, e3 * sc - e * sb, sb, e * sb)
        if not any(_excl(c, X, Y, U, k) for c in (c1, c2, c3)):
            out.append(ch)
    return out


def law_ok(lw):
    return all(ch % 8 == 2 for ch in law_choices(lw))


def width(KM, z, M):
    a = K.arr(KM, z)
    k, w, lam, pos, res = T.multiplier(KM, (a[1], a[0], a[3], a[2]), K.arr(KM, M))
    return pos, w, lam, res


def mu_ints(KM, env, lam, ex_t, ex_m):
    if not np.any(np.abs(lam) > 0):
        return (0, 0, 0, 0, 0, 0)
    lt = [mp.mpf(float(x)) * mp.mpf(2) ** (ex_m - ex_t) for x in lam]
    mu, b, size = lt[0], [], []
    ms = G.T.monos(KM.L.D)
    for a in range(3):
        cr = K.arr(KM, env[a])[0]
        h = cr[[i for i, t in enumerate(ms) if t[a] == 1 and sum(t) == 1][0]]
        q = lt[a + 1] / mp.mpf(float(h)) if h != 0 else mp.mpf(0)
        mu -= q * mp.mpf(float(cr[0]))
        b.append(q)
        size.append(abs(q) * max(abs(mp.mpf(float(cr[0]))), 1))
    top = max([abs(mu)] + size)
    if top == 0:
        return (0, 0, 0, 0, 0, 0)
    e = int(mp.ceil(mp.log(top, 2)))
    lim = 28 if KM.L.w <= 160 else 50
    if abs(e) > 2 * lim:
        return None
    e1 = max(-lim, min(lim, e))
    e2 = e - e1
    sc = mp.mpf(2) ** (80 - e)
    return tuple(int(mp.nint(x * sc)) for x in [mu] + b) + (1 << (80 + e1), 1 << (80 + e2))


TYPES = {0: (4, 5, 6), 1: (4, 5), 2: (0, 1, 2), 3: (0, 1, 2), 4: (0, 1, 2), 5: (0, 1, 2)}


def probe_steps(alive, n=169):
    st, at = [], {}
    for j in sorted(alive):
        for i, ty in enumerate(TYPES[j]):
            a, t = test_steps(n, j, ty)
            if i:
                a = _shift(a[3:], n, first)
                t = a[-1]['slot']
            else:
                first = n
            st += a
            at[j, ty] = t
            n = a[-1]['slot'] + 1
    return st, at


def _shift(steps, n, first):
    def f(x):
        if x[0] == 'var':
            k = x[1]
            return ['var', k if k < 169 or k < n else (first + k - n if k < n + 3 else k - 3)]
        if x[0] == 'cst':
            return x
        return [x[0]] + [f(y) for y in x[1:]]
    return [ce(s['slot'] - 3, f(s['x'])) for s in steps]


def label_block(KM, O, env, sgn, alive, wmax=0.97, node=None, full=True):
    node = {} if node is None else node
    e11 = env_z(KM, O, env)
    if e11 is None:
        return set(), 'square root flag'
    lw0 = dict(xl=-SC, xh=SC, yl=-SC, yh=SC, sl=0, sh=SC)
    ps, at_ = probe_steps(alive)
    R = run11(KM, O, e11, base_steps(sgn, (SC, 0)) + ext_steps(lw0) + ps)
    if R is None:
        return set(), 'chain flag'
    gr, regof, regs = R
    node['inp'] = [K.tm_of(O, regof, regs, k) for k in (154, 155, 47, 161)]
    def rect(k):
        cr, ci, _, rr, ri = G.hd_of(KM, O, regs, regof, k)
        s = mp.mpf(2) ** (80 - gr['ex'][k] - KM.S)
        return (mp.mpf(cr) - rr) * s, (mp.mpf(cr) + rr) * s, (mp.mpf(ci) - ri) * s, (mp.mpf(ci) + ri) * s
    x = rect(162)
    c0, _, _, r0, _ = G.F.hull_data(KM, env[2])
    pad = lambda lo, hi: (int(mp.floor(lo - abs(lo) / 2 ** 30)) - 2 ** 30, int(mp.ceil(hi + abs(hi) / 2 ** 30)) + 2 ** 30)
    lw = dict(zip(('xl', 'xh', 'yl', 'yh'), pad(x[0], x[1]) + pad(x[2], x[3])))
    lw['sl'], lw['sh'] = pad((mp.mpf(c0) - r0) * mp.mpf(2) ** (80 - KM.S), (mp.mpf(c0) + r0) * mp.mpf(2) ** (80 - KM.S))
    kd = K.arr(KM, K.tm_of(O, regof, regs, 93))
    c = complex(kd[0][0], kd[1][0])
    M, exM = K.tm_of(O, regof, regs, 161), gr['ex'][161]
    found, best, resid = {}, {}, {}
    for j in sorted(alive):
        for ty in TYPES[j]:
            t = at_[j, ty]
            pos, w, lam, res = width(KM, K.tm_of(O, regof, regs, t), M)
            tt = ty
            if not pos:
                if ty != 2:
                    continue
                tt, lam = 3, -lam
            if w < best.get(j, (9e9, ''))[0]:
                best[j], resid[j] = (w, tt), res
                if w < wmax:
                    mu = mu_ints(KM, env, lam, gr['ex'][t], exM)
                    if mu is not None:
                        found[j] = (tt, mu)
        if j not in best:
            best[j] = (9e9, '-')
    node['best'], node['resid'] = best, resid
    if not found or (full and set(found) != set(alive)):
        return set(), 'labels %s' % {j: (round(float(b[0]), 2), b[1]) for j, b in best.items() if j not in found}
    if not law_ok(lw):
        node['law'] = law_choices(lw)
        return set(), 'law: choices %s' % node['law']
    if abs(c) == 0:
        return set(), 'Kden 0'
    wd = (int(round(c.real / abs(c) * 2 ** 40)) * 2 ** 40, int(round(-c.imag / abs(c) * 2 ** 40)) * 2 ** 40)
    pre = base_steps(sgn, wd) + ext_steps(lw)
    while found:
        st, at, n = list(pre), [], 169
        for j in sorted(found):
            tt, mu = found[j]
            a, t = test_steps(n, j, tt)
            a += mul_steps(t + 1, t, mu)
            st += a
            at.append((j, a[-1]['slot']))
            n = a[-1]['slot'] + 1
        Rf = run11(KM, O, e11, st)
        if Rf is None:
            return set(), 'final run flag'
        gf, ro, rg = Rf
        fm = [(122, 0), (163, 0), (164, 0), (165, 2), (166, 2), (167, 0), (168, 0)]
        hd = {k: G.hd_of(KM, O, rg, ro, k) for k, _ in fm + [(k, 0) for _, k in at]}
        bad0 = [k for k, kd_ in fm if not G.TW.sign_ok(KM.S, hd[k], kd_)]
        if bad0:
            return set(), 'law atoms %s' % bad0
        bad = [j for j, k in at if not G.TW.sign_ok(KM.S, hd[k], 0)]
        if not bad:
            rows = ', '.join(G.hull([ro[k]] + list(hd[k])) for k in [k for k, _ in fm] + [k for _, k in at])
            labs = ', '.join('{ j := %d, ty := %d, m := %s, m0 := %s, m1 := %s, m2 := %s, k1 := %s, k2 := %s }' % ((j, found[j][0]) + tuple(G.num(x) for x in found[j][1])) for j in sorted(found))
            law = '{ wDr := %s, wDi := %s, xl := %s, xh := %s, yl := %s, yh := %s, sl := %s, sh := %s }' % tuple(G.num(x) for x in (wd[0], wd[1], lw['xl'], lw['xh'], lw['yl'], lw['yh'], lw['sl'], lw['sh']))
            return set(found), '{ exL := %s, shs := %s, rows := [%s], law := %s, ls := [%s] }' % (G.ilist(gf['exlist']), json.dumps([int(x) for x in gf['shs']]), rows, law, labs)
        for j in bad:
            del found[j]
        if full:
            break
    return set(), 'final atoms'
