#!/usr/bin/env python3

import json
import math
import sys
sys.set_int_max_str_digits(0)
Q, KB = 1 << 96, 24

def up(n):
    s = math.isqrt(n)
    return s if s * s == n else s + 1

def monos(D):
    return [(d - i, i - j, j) for d in range(D + 1) for i in range(d + 1) for j in range(i + 1)]

def load(path):
    C = json.load(open(path)) if isinstance(path, str) else path
    assert C['N'] == 16 and C['NX'] == 8 and all(len(x) == 0 for x in C['par_st']) and all(len(x) == 1 for x in C['cen_st']) and len(C['radN']) == 32, 'shape of the certificate'
    S, wd, D = C['SDATA'], C['wd'], C['DC']
    a, b = [], []
    for i, pc in enumerate(C['pcs']):
        e = [0, 0, 0]
        e[i] = 1
        assert len(pc) == 2 and list(pc[0][0]) == [0, 0, 0] and list(pc[1][0]) == e
        a.append(int(pc[0][1]))
        b.append(int(pc[1][1]))
    ts, st = monos(D), []
    for k in range(16):
        r = []
        for n in C['cen_st'][k][0]:
            n, m, dg = int(n), (1 << wd) - 1, []
            for _ in ts:
                c = n & m
                n >>= wd
                dg.append(-(c >> 1) if c & 1 else c >> 1)
            assert n == 0
            r.append(dg)
        st.append(r)
    return dict(S=S, wd=wd, D=D, a=a, b=b, rN=[int(x) for x in C['radN']], ts=ts, st=st, J=C['J'])

def cover(t):

    TC, TH = [], []
    for a, b in zip(t['a'], t['b']):
        lo, hi = -((-(a - b) * Q) // 2 ** t['S']), ((a + b) * Q) // 2 ** t['S']
        hi -= (lo + hi) % 2
        TC.append((lo + hi) // 2)
        TH.append((hi - lo) // 2)
    return TC, TH

def pins(t, TC, TH):
    S, k, M, H = t['S'], KB, [], []
    for i in range(3):
        a, b = t['a'][i], t['b'][i]
        assert b > 0
        m = (2 * (TC[i] * 2 ** S - a * Q) * 2 ** k + b * Q) // (2 * b * Q)
        l_ = abs(TC[i] * 2 ** (S + k) - (a * 2 ** k + b * m) * Q) + TH[i] * 2 ** (S + k)
        h = -(-l_ // (b * Q))
        assert l_ <= b * h * Q
        M.append(m)
        H.append(h)
    return M, H

def discs(t, M, H):
    k, D, S = KB, t['D'], t['S']
    pw = [[[1] for _ in range(3)] for _ in range(3)]
    for i in range(3):
        for _ in range(D):
            pw[0][i].append(pw[0][i][-1] * M[i])
            pw[1][i].append(pw[1][i][-1] * (abs(M[i]) + H[i]))
            pw[2][i].append(pw[2][i][-1] * abs(M[i]))
    sh = [2 ** (k * (D - d)) for d in range(D + 1)]
    mv = [pw[0][0][x[0]] * pw[0][1][x[1]] * pw[0][2][x[2]] * sh[sum(x)] for x in t['ts']]
    dv = [(pw[1][0][x[0]] * pw[1][1][x[1]] * pw[1][2][x[2]] - pw[2][0][x[0]] * pw[2][1][x[1]] * pw[2][2][x[2]]) * sh[sum(x)] for x in t['ts']]
    E, F, A = 2 ** (k * D + S), 2 ** (k * D), []
    for a in range(16):
        c, w = [], []
        for i in range(2):
            g = sum(x * y for x, y in zip(t['st'][a][i], mv))
            n = sum(abs(x) * y for x, y in zip(t['st'][a][i], dv)) + t['rN'][a + 16 * i] * F
            d = (2 * g * Q + E) // (2 * E)
            c.append(d)
            w.append(abs(g * Q - d * E) + n * Q)
        s2 = w[0] ** 2 + w[1] ** 2
        R = -(-up(s2) // E)
        assert s2 <= (R * E) ** 2
        A.append((c[0], c[1], R))
    return A

def csqrt(a, b):
    m = math.isqrt(a * a + b * b)
    re, im = math.isqrt(max(m + a, 0) // 2), math.isqrt(max(m - a, 0) // 2)
    return (re, im if b >= 0 else -im)

def eta2(A):
    d1, d2, R = A
    e = csqrt(d1 * Q, d2 * Q)
    N = math.isqrt(e[0] ** 2 + e[1] ** 2)
    if N == 0:
        return None
    x = (d1 * Q - (e[0] * e[0] - e[1] * e[1]), d2 * Q - (e[0] * e[1] + e[1] * e[0]))
    x2 = x[0] ** 2 + x[1] ** 2
    W = -(-(R * Q + up(x2)) // N)
    r = W * N - R * Q
    assert 0 < N and N * N <= e[0] ** 2 + e[1] ** 2 and 0 <= r and x2 <= r * r
    return e, N, W

def eta0(A):
    d1, d2, R = A
    x2 = (d1 * Q) ** 2 + (d2 * Q) ** 2
    W = up(R * Q + up(x2))
    r = W * W - R * Q
    assert 0 <= r and x2 <= r * r
    return W

def zd(C, V, nV, e, ne, W):
    num = (C[0] * Q + e[0] * V[0] - e[1] * V[1], C[1] * Q + e[0] * V[1] + e[1] * V[0])
    D = [(2 * v + Q) // (2 * Q) for v in num]
    d2 = (num[0] - D[0] * Q) ** 2 + (num[1] - D[1] * Q) ** 2
    rr = C[2] * Q + ne * V[2] + W * (nV + V[2])
    R = -(-(rr + up(d2)) // Q)
    assert 0 <= R * Q - rr and d2 <= (R * Q - rr) ** 2 and V[0] ** 2 + V[1] ** 2 <= nV ** 2 and e[0] ** 2 + e[1] ** 2 <= ne ** 2
    return (D[0], D[1], R)

def data(t, TC, TH, one=False):
    J = t['J']
    M, H = pins(t, TC, TH)
    A = discs(t, M, H)
    vi = lambda j: 8 + j if j < J else 7 + j
    V = [(Q, 0, 0) if j == J else A[vi(j)] for j in range(7)]
    nV = [up(v[0] ** 2 + v[1] ** 2) for v in V]
    W0, two = eta0(A[15]), eta2(A[15])

    def rd(e, ne, W):
        z = [zd(A[j], V[j], nV[j], e, ne, W) for j in range(7)]
        return dict(hF=z[2:7], U0=z[0], U1=z[1])
    if one or two is None or 5 * two[2] > 3 * W0:
        m = ('one', W0, rd((0, 0), 0, W0))
    else:
        e, N, W = two
        ne = up(e[0] ** 2 + e[1] ** 2)
        m = ('two', e, N, ne, W, rd(e, ne, W), rd((-e[0], -e[1]), ne, W))
    return dict(TC=list(TC), TH=list(TH), M=M, H=H, A=A, nV=nV, m=m)

def rds(q):
    return [q['m'][2]] if q['m'][0] == 'one' else [q['m'][5], q['m'][6]]

def cost(q):
    return max(x[2] for r in rds(q) for x in r['hF'] + [r['U0'], r['U1']])

def halves(box, k):
    TC, TH = list(box[0]), list(box[1])
    h = (TH[k] + 1) // 2
    lo, hi = (list(TC), list(TH)), (list(TC), list(TH))
    lo[0][k], lo[1][k] = TC[k] - TH[k] + h, h
    hi[0][k], hi[1][k] = TC[k] + TH[k] - h, h
    return lo, hi

def nodes(t, box, split=(), rmax=None, dmax=0, one=False, path=''):
    q = data(t, box[0], box[1], one)
    if path in split or (rmax is not None and len(path) < dmax and cost(q) > rmax):
        best = min(range(3), key=lambda k: max(cost(data(t, b[0], b[1], one)) for b in halves(box, k)))
        lo, hi = halves(box, best)
        return nodes(t, lo, split, rmax, dmax, one, path + '0') + nodes(t, hi, split, rmax, dmax, one, path + '1')
    return [(path, q)]

def t3(v):
    return '(%d, %d, %d)' % tuple(v)

def rd_lean(r):
    return '⟨[%s], %s, %s⟩' % (', '.join(t3(x) for x in r['hF']), t3(r['U0']), t3(r['U1']))

def pd_lean(q):
    m = q['m']
    s = '.one %d %s' % (m[1], rd_lean(m[2])) if m[0] == 'one' else '.two (%d, %d) %d %d %d %s %s' % (m[1][0], m[1][1], m[2], m[3], m[4], rd_lean(m[5]), rd_lean(m[6]))
    return '⟨[%s], [%s], %s, %s, [%s], [%s], %s⟩' % (', '.join(str(v) for v in q['TC']), ', '.join(str(v) for v in q['TH']), t3(q['M']), t3(q['H']), ', '.join(t3(a) for a in q['A']), ', '.join(str(n) for n in q['nV']), s)

def test_module(cert, ns, mod, out):

    t = load(cert)
    TC, TH = cover(t)
    q = data(t, TC, TH, True)
    ab = '%s %s' % (t3(t['a']), t3(t['b']))
    s = '''import W3LEAF.Pcs2V1
import {ns}

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! # {mod} (stripFib2; written by py/pcs2_v1.py): test of W3LEAF.Pcs2.rd_of_pair on the pair box {ns}: ONE disc list for both members over the whole box -/

namespace {mod}

open W3LEAF.Pcs2 W3LEAF.KeyW NPC5.CellGlueW

def rd : RDW := {rd}
def q : PD := {pd}

theorem htub : SM1K.PairCV.tubB {ns}.T {D} 16 = true := by decide +kernel
theorem hpcs : ({ns}.T).pcs = SM1K.PairCV.pcsOf {ab} := rfl
theorem hq : pdB {ns}.T {J} 24 {D} {ab} q = true := by decide +kernel

/-- **both members over the whole pin box lie in `rd`** -/
theorem hrd {{P : ℕ → ℝ}} (hb : NECK1.CellGlue3.InBox 96 q.TC q.TH P) (h : QXC1.NP.WB.rhoW P ∈ E3KP.QT {ns}.T) {{z : ℕ → ℂ}} (hz : PairMemW {ns}.pt (QXC1.NP.WB.rhoW P) z) : RdHolds 96 rd z :=
  rd_of_pair {ns}.pt htub hpcs (q := q) (W := {W}) (rd := rd) rfl rfl hq hb h hz

end {mod}

#print axioms {mod}.hrd
'''.format(ns=ns, mod=mod, rd=rd_lean(q['m'][2]), pd=pd_lean(q), D=t['D'], ab=ab, J=t['J'], W=q['m'][1])
    open(out, 'w').write(s)
    print('written', out)

if __name__ == '__main__':
    if sys.argv[1] == 'test':
        test_module(*sys.argv[2:6])
    else:
        t = load(sys.argv[1])
        box = cover(t)
        q = data(t, box[0], box[1], True)
        print('J', t['J'], 'D', t['D'], 'one disc list over the whole box: radii U2 V3 xi eta a b h', ' '.join('%.2e' % (x[2] / Q) for x in [q['m'][2]['U0'], q['m'][2]['U1']] + q['m'][2]['hF']), 'W %.3f' % (q['m'][1] / Q))
        if len(sys.argv) > 3:
            nd = nodes(t, box, (), int(float(sys.argv[2]) * Q), int(sys.argv[3]))
            print('pin boxes', len(nd), 'disc lists', sum(len(rds(x[1])) for x in nd), 'largest radius %.3f' % (max(cost(x[1]) for x in nd) / Q))
