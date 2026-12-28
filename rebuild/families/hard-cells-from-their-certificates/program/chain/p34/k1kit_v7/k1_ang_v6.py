import json
import math
import os
import sys
from fractions import Fraction as F

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import k1_ang_v3 as A
import up_steps4 as U4
import ang_lin_v1 as LN
T, K, G, L, mp = A.T, A.K, A.G, A.L, A.mp
SC, V, CS, M_, A_, S_, N_, CJ, IM, ce, rcp = A.SC, A.V, A.CS, A.M_, A.A_, A.S_, A.N_, A.CJ, A.IM, A.ce, A.rcp
N0 = 169


class _Old:
    G = T.G
    up_steps = staticmethod(T.up_steps)


def up4(sgn, d):
    return U4.up_steps4(_Old, sgn, d)


T.up_steps = up4
T._CH = {}


def q_of(ch):
    return ch % 8


_u, _v, _1pJ, _1mJ = V(100), V(101), A_(CS(SC), V(12)), S_(CS(SC), V(12))
OME = {0: M_(_1pJ, _v), 1: M_(_1pJ, _u), 2: V(102), 3: V(104), 4: M_(_1mJ, _v), 5: M_(_1mJ, _u), 6: V(103), 7: V(105)}


def uq_steps(n, q):
    return [ce(n, OME[q]), rcp(n + 1, n), ce(n + 2, M_(M_(V(n + 1), V(n + 1)), V(n + 1))), ce(n + 3, M_(V(n + 2), V(n + 2))), ce(n + 4, M_(V(n + 3), V(139))),
            ce(n + 5, M_(V(150), V(n + 4))), ce(n + 6, M_(CJ(V(150)), V(n + 4)))]


def w_steps(n, j, u):
    k = {140: u + 4, 151: u + 5, 152: u + 6}[A.KS[j]]
    return [ce(n, A.XE[j]), ce(n + 1, M_(V(n), V(n))), ce(n + 2, M_(V(k), M_(V(n + 1), V(n))))]


def tpart(n, j, ty, k=None, W=None, n0=None):
    w = V(n + 2 if W is None else W)
    m = n + 3 if n0 is None else n0
    if ty == 0:
        st = [ce(m, M_(IM(w), A.AE[j]))]
    elif ty == 1:
        st = [ce(m, N_(M_(IM(M_(w, A.YC[j])), A.AE[j])))]
    elif ty in (2, 3):
        st = [ce(m, IM(w)), ce(m + 1, IM(M_(w, A.YC[j]))), ce(m + 2, M_(V(m), V(m))), ce(m + 3, M_(V(m + 1), V(m + 1))), ce(m + 4, M_(V(143), M_(V(m + 2), V(m + 2)))),
              ce(m + 5, M_(A.AE[j], M_(V(m + 3), V(m + 1)))), ce(m + 6, S_(V(m + 4), V(m + 5)) if ty == 2 else S_(V(m + 5), V(m + 4)))]
    elif ty == 4:
        st = [ce(m, IM(w))]
    elif ty == 5:
        st = [ce(m, N_(IM(w)))]
    elif ty == 6:
        st = [ce(m, w)]
    else:
        st = [ce(m, M_(CS(k[0]), CS(k[1]))), ce(m + 1, M_(w, CJ(w))), ce(m + 2, S_(V(m), V(m + 1)))]
    return st, st[-1]['slot']


def blk6(n, d):
    a, t = tpart(n + 7, d['j'], d['ty'], d['mu'][4:6])
    a = uq_steps(n, d['q']) + w_steps(n + 7, d['j'], n) + a
    a = a + A.mul_steps(t + 1, t, d['mu'])
    return a, a[-1]['slot']


def lin_steps(n, j, qq, neg, y1, y2, k1, k2, d1, d2):
    a, at = LN.lin_steps(A, n + 7, j, neg, y1, y2, k1, k2, d1, d2)
    a[2] = w_steps(n + 7, j, n)[2]
    return uq_steps(n, qq) + a, at


def lin_label(KM, O, env, e11, pre, j, qq, n=N0, reserve=0.004):
    zero = (0, 0, 0, 0, 0, 0)
    R = A.run11(KM, O, e11, pre + lin_steps(n, j, qq, False, SC, SC, SC, SC, zero, zero)[0][:10])
    if R is None:
        return None, 'chain flag'
    gr, regof, regs = R

    def val(k):
        a = K.arr(KM, K.tm_of(O, regof, regs, k))
        s = 2.0 ** (-gr['ex'][k])
        return complex(a[0][0], a[1][0]) * s, math.hypot(np.abs(a[0][1:]).sum() + a[2], np.abs(a[1][1:]).sum() + a[3]) * s
    w_ = n + 9
    W, dW = val(w_)
    Z, dZ = val(146)
    r3, d3 = val(143)
    Y = {2: Z, 3: -Z, 4: Z.conjugate(), 5: -Z.conjugate()}[j]
    if abs(W) <= dW:
        return None, 'W holds 0'
    if 48 * abs(Y) ** 2 - 49 * Y.real ** 2 <= 200 * abs(Y) * dZ:
        return None, 'size of q not monotone'
    y1 = LN.yroot((r3.real - d3) * (abs(W) - dW), Y)
    y2 = LN.yroot((r3.real + d3) * (abs(W) + dW), Y)
    pad = reserve + 2 * dZ / max(abs(Y), 1e-300)
    y1, y2 = int(y1 * (1 - pad) * 2 ** 80), int(y2 * (1 + pad) * 2 ** 80) + 1
    up = max(0, -int(math.floor(math.log2(abs(W)) + gr['ex'][w_])))
    lim = 28 if KM.L.w <= 160 else 50
    k1 = SC << min(up, lim)
    k2 = SC << min(max(up - lim, 0), lim)
    R = A.run11(KM, O, e11, pre + lin_steps(n, j, qq, False, y1, y2, k1, k2, zero, zero)[0])
    if R is None:
        return None, 'second run flag'
    gr, regof, regs = R
    M, exM = K.tm_of(O, regof, regs, 161), gr['ex'][161]
    out = []
    for k in (n + 13, n + 18):
        pos, w, lam, _ = A.width(KM, K.tm_of(O, regof, regs, k), M)
        out.append((pos, w, A.mu_ints(KM, env, lam if pos else -lam, gr['ex'][k], exM)))
    if out[0][0] != out[1][0]:
        return None, 'the form changes its sign between y1 and y2'
    w = max(out[0][1], out[1][1])
    if out[0][2] is None or out[1][2] is None:
        return None, 'multiplier out of range'
    return dict(neg=not out[0][0], y1=y1, y2=y2, k1=k1, k2=k2, d1=out[0][2], d2=out[1][2], w=w), 'width %.3f' % w


def lin_text(j, qq, r):
    return '{ q := %d, d := %s }' % (qq, LN.lin_text(A, j, r))


TYPES = {0: (4, 6), 1: (4,), 2: (0, 1, 2), 3: (0, 1, 2), 4: (0, 1, 2), 5: (0, 1, 2)}


def probe6(alive, qs, n=N0):
    st, at, wat = [], {}, {}
    for q in qs:
        u = n
        st += uq_steps(n, q)
        n += 7
        for j in sorted(alive):
            st += w_steps(n, j, u)
            w = wat[j, q] = n + 2
            n += 3
            for ty in TYPES[j]:
                a, t = tpart(n, j, ty, W=w, n0=n)
                st += a
                at[j, q, ty] = t
                n = t + 1
    return st, at, wat


def rng(KM, z, ex):
    a = K.arr(KM, z)
    s = mp.mpf(2) ** (-ex)
    return mp.mpc(a[0][0], a[1][0]) * s, mp.mpf(float(np.hypot(np.abs(a[0][1:]).sum() + a[2], np.abs(a[1][1:]).sum() + a[3]))) * s


def size_P(j, Wq, S0, S1):
    root, dyad = T.root, T.dyad
    fr = (S1 ** 2 / (1 + S1 ** 2)) ** 3
    if j < 2:
        kap = max((1 - S0 ** 2) / (S0 * (1 + S0 ** 2)), F(0)) ** 3
        Wh = dyad(kap * Wq, True, 60) if kap * Wq > 0 else F(0)
        chi = dyad((1 + S1 ** 2) ** 3 / S0 ** 3, True)
    else:
        Wh = Wq
        chi = root(((1 + S1 ** 2) ** 2 * (1 - S0 ** 2 + S1 ** 4)) ** 3 / S0 ** 12, 4, True)
    w0 = max(2 * chi, root(2 * (1 + S1 ** 2) ** 3 * Wh, 4, True) if Wh > 0 else F(0))
    P = root(fr * ((w0 + chi) * Wh), 3, True) if Wh > 0 else F(0)
    return Wh, chi, w0, P


def szq(law, qs, ls, z):
    S0, S1 = F(law['sl'], 2 ** 80), F(law['sh'], 2 ** 80)
    fr = (S1 ** 2 / (1 + S1 ** 2)) ** 3
    ok = 0 < S0 and 0 <= z['Wh'] and 0 <= z['chi'] and 0 <= z['w0'] and 0 <= z['P'] and 2 * z['chi'] <= z['w0'] and 2 * (1 + S1 ** 2) ** 3 * z['Wh'] <= z['w0'] ** 4 and fr * ((z['w0'] + z['chi']) * z['Wh']) <= z['P'] ** 3
    for j in z['js']:
        kq = [[F(d['mu'][4]) * d['mu'][5] for d in ls if d['j'] == j and d['ty'] >= 7 and d['q'] == q] for q in qs]
        if j < 2:
            ok = ok and (1 + S1 ** 2) ** 3 <= z['chi'] * S0 ** 3 and all(any(k * (1 - S0 ** 2) ** 6 <= z['Wh'] ** 2 * 2 ** 160 * (S0 * (1 + S0 ** 2)) ** 6 for k in kk) for kk in kq)
        else:
            ok = ok and ((1 + S1 ** 2) ** 2 * (1 - S0 ** 2 + S1 ** 4)) ** 3 <= z['chi'] ** 4 * S0 ** 12 and all(any(k <= z['Wh'] ** 2 * 2 ** 160 for k in kk) for kk in kq)
    return ok


def lab_text(d):
    return '{ q := %d, d := { j := %d, ty := %d, mir := false, m := %s, m0 := %s, m1 := %s, m2 := %s, k1 := %s, k2 := %s } }' % ((d['q'], d['j'], d['ty']) + tuple(G.num(x) for x in d['mu']))


FM = [(122, 0), (163, 0), (164, 0), (165, 2), (166, 2), (167, 0), (168, 0)]


def block6(KM, O, env, sgn, alive, need=None, node=None, wmax=0.96, lin=True):
    node = {} if node is None else node
    node['best'], node['resid'] = {}, {}
    e11 = A.env_z(KM, O, env)
    if e11 is None:
        node['lab'] = 'square root flag'
        return None
    lw0 = dict(xl=-SC, xh=SC, yl=-SC, yh=SC, sl=0, sh=SC)
    c0, _, _, r0, _ = G.F.hull_data(KM, env[2])
    R = G.run9(KM, O, env, [ce(9, M_(V(0), V(3)))])
    if R is None:
        node['lab'] = 'X flag'
        return None
    cr, ci, _, rr, ri = G.hd_of(KM, O, R[2], R[1], 9)
    s_ = mp.mpf(2) ** (80 - R[0]['ex'][9] - KM.S)
    x = ((mp.mpf(cr) - rr) * s_, (mp.mpf(cr) + rr) * s_, (mp.mpf(ci) - ri) * s_, (mp.mpf(ci) + ri) * s_)
    pad = lambda lo, hi: (int(mp.floor(lo - abs(lo) / 2 ** 30)) - 2 ** 30, int(mp.ceil(hi + abs(hi) / 2 ** 30)) + 2 ** 30)
    lw = dict(zip(('xl', 'xh', 'yl', 'yh'), pad(x[0], x[1]) + pad(x[2], x[3])))
    q40 = 2 ** 40
    lw['sl'] = (int(mp.floor((mp.mpf(c0) - r0) * mp.mpf(2) ** (40 - KM.S))) - 1) * q40
    lw['sh'] = (int(mp.ceil((mp.mpf(c0) + r0) * mp.mpf(2) ** (40 - KM.S))) + 1) * q40
    if lw['sl'] <= 0:
        node['lab'] = 's range'
        return None
    node['law'] = A.law_choices(lw)
    qs = sorted(set(q_of(ch) for ch in node['law']))
    node['qs'] = qs
    ps, at_, wat = probe6(alive, qs)
    R = A.run11(KM, O, e11, A.base_steps(sgn, (SC, 0)) + A.ext_steps(lw0) + ps)
    if R is None:
        node['lab'] = 'chain flag (Om numbers %s)' % qs
        R = A.run11(KM, O, e11, A.base_steps(sgn, (SC, 0)) + A.ext_steps(lw0))
        if R is not None:
            node['inp'] = [K.tm_of(O, R[1], R[2], k) for k in (154, 155, 47, 161)]
        return None
    gr, regof, regs = R
    node['inp'] = [K.tm_of(O, regof, regs, k) for k in (154, 155, 47, 161)]
    kd = K.arr(KM, K.tm_of(O, regof, regs, 93))
    c = complex(kd[0][0], kd[1][0])
    if abs(c) == 0:
        node['lab'] = 'pivots 0'
        return None
    wd = (int(round(c.real / abs(c) * 2 ** 40)) * 2 ** 40, int(round(-c.imag / abs(c) * 2 ** 40)) * 2 ** 40)
    M, exM = K.tm_of(O, regof, regs, 161), gr['ex'][161]
    pre = A.base_steps(sgn, wd) + A.ext_steps(lw)

    def best_of(j, q):
        out = (9e9, '-', None)
        for ty in TYPES[j]:
            t = at_[j, q, ty]
            pos, w, lam, res = A.width(KM, K.tm_of(O, regof, regs, t), M)
            if pos:
                tt = ty
            elif ty in (2, 4):
                tt, lam = ty + 1, -lam
            else:
                continue
            if w < out[0]:
                mu = A.mu_ints(KM, env, lam, gr['ex'][t], exM) if w < wmax else None
                out = (w, tt, mu)
                node['resid'][j] = res
        return out
    ls, ll, sized, dead, sz = [], [], {}, set(), []

    def size_entry(j, ks):
        Wh, chi, w0, P = size_P(j, F(max(ks.values()), 2 ** 80), F(lw['sl'], 2 ** 80), F(lw['sh'], 2 ** 80))
        return [dict(j=j, ty=7, q=q, mu=(0, 0, 0, 0, k, k)) for q, k in sorted(ks.items())], dict(js=[j], Wh=Wh, chi=chi, w0=w0, P=P)
    for j in sorted(alive):
        ds, dl = [], []
        for q in qs:
            b = best_of(j, q)
            node['best'][j, q] = (b[0], b[1])
            if b[0] < wmax and b[2] is not None:
                ds.append(dict(j=j, ty=b[1], q=q, mu=b[2]))
                continue
            if lin and j >= 2:
                r, why = lin_label(KM, O, env, e11, pre, j, q)
                if r is not None:
                    node['best'][j, q] = min(node['best'][j, q], (r['w'], 'L'))
                    if r['w'] < wmax:
                        dl.append((j, q, r))
                        continue
            ds = None
            break
        if ds is not None:
            ls += ds
            ll += dl
            dead.add(j)
            continue
        if need is not None:
            ks = {}
            for q in qs:
                cW, rW = rng(KM, K.tm_of(O, regof, regs, wat[j, q]), gr['ex'][wat[j, q]])
                ks[q] = int(mp.ceil((abs(cW) + rW) * mp.mpf('1.01') * mp.mpf(2) ** 80)) + 2
            e, z = size_entry(j, ks)
            node.setdefault('own', {})[j] = float(z['P'])
            if z['P'] <= F(0.95 * need):
                ls += e
                sz.append(z)
                sized[j] = z['P']
                continue
        node['lab'] = 'labels %s own %s need %s' % ({'%d.%d' % i: (round(float(v[0]), 2), v[1]) for i, v in node['best'].items() if i[0] not in dead}, {i: '%.2g' % v for i, v in node.get('own', {}).items() if i not in sized},
                                                    '-' if need is None else '%.2g' % need)
        return None
    rsv = {(j, q): 0.004 for j, q, _ in ll}
    for rnd in range(5):
        if not all(szq(lw, qs, ls, z) for z in sz):
            node['lab'] = 'size Bool'
            return None
        st, at, own, n = list(pre), [], {}, N0
        for d in ls:
            a, t = blk6(n, d)
            st += a
            at.append(t)
            own[t] = ('s', d, n + 7)
            n = t + 1
        for j, q, r in ll:
            a, ts = lin_steps(n, j, q, r['neg'], r['y1'], r['y2'], r['k1'], r['k2'], r['d1'], r['d2'])
            st += a
            at += ts
            own.update({x: ('L', (j, q), i) for i, x in enumerate(ts)})
            n = a[-1]['slot'] + 1
        Rf = A.run11(KM, O, e11, st)
        if Rf is None:
            node['lab'] = 'final run flag'
            return None
        gf, ro, rg = Rf
        hd = {k: G.hd_of(KM, O, rg, ro, k) for k in [k for k, _ in FM] + at}
        bad0 = [k for k, kind in FM if not G.TW.sign_ok(KM.S, hd[k], kind)]
        bad = [k for k in at if not G.TW.sign_ok(KM.S, hd[k], 0)]
        if not bad0 and not bad:
            break
        fix = not bad0 and rnd < 4
        for k in bad:
            kind, x_, y = own[k]
            if kind == 's' and x_['ty'] >= 7 and need is not None:
                c_, r_ = rng(KM, K.tm_of(O, ro, rg, y + 4), gf['ex'][y + 4])
                k2 = int(mp.ceil(mp.sqrt(abs(c_) + r_) * mp.mpf('1.01') * mp.mpf(2) ** 80)) + 2
                ks = {d['q']: d['mu'][4] for d in ls if d['j'] == x_['j']}
                ks[x_['q']] = max(k2, ks[x_['q']] + ks[x_['q']] // 50)
                e, z = size_entry(x_['j'], ks)
                fix = fix and z['P'] <= F(0.95 * need)
                ls = [d for d in ls if d['j'] != x_['j']] + e
                sz = [z if w['js'] == [x_['j']] else w for w in sz]
                sized[x_['j']] = z['P']
            elif not (kind == 'L' and 2 <= y < 4 and rsv[x_] < 0.2):
                fix = False
        for jq in sorted(set(own[k][1] for k in bad if own[k][0] == 'L')):
            if fix:
                rsv[jq] *= 4
                r, why = lin_label(KM, O, env, e11, pre, jq[0], jq[1], reserve=rsv[jq])
                if r is None or r['w'] >= wmax:
                    fix = False
                else:
                    ll = [(i, q, r if (i, q) == jq else w) for i, q, w in ll]
        if not fix:
            node['lab'] = 'final atoms %s of %s' % (bad0 + [own[k][:2] if own[k][0] == 'L' else (own[k][1]['j'], own[k][1]['ty'], own[k][1]['q']) for k in bad], [(d['j'], d['ty'], d['q']) for d in ls])
            return None
    rows = ', '.join(G.hull([ro[k]] + list(hd[k])) for k in [k for k, _ in FM] + at)
    law = '{ wDr := %s, wDi := %s, xl := %s, xh := %s, yl := %s, yh := %s, sl := %s, sh := %s }' % tuple(G.num(x) for x in (wd[0], wd[1], lw['xl'], lw['xh'], lw['yl'], lw['yh'], lw['sl'], lw['sh']))
    qt = T.qt
    szt = ', '.join('{ js := %s, Wh := %s, chi := %s, w0 := %s, P := %s }' % (z['js'], qt(z['Wh']), qt(z['chi']), qt(z['w0']), qt(z['P'])) for z in sz)
    tx = '{ exL := %s, shs := %s, rows := [%s], law := %s, ls := [%s], ll := [%s], sz := [%s] }' % (
        G.ilist(gf['exlist']), json.dumps([int(x) for x in gf['shs']]), rows, law, ', '.join(lab_text(d) for d in ls), ', '.join(lin_text(j, q, r) for j, q, r in ll), szt)
    return dict(text=tx, dead=dead, sized=sized, nls=len(ls), nll=len(ll), mir=qs != [2])
