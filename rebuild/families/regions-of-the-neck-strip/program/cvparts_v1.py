#!/usr/bin/env python3

import math
import lyparts_v1 as LP
Q = LP.Q
up = LP.up
NEED = [0, 2, 3, 4, 5, 6, 9, 11, 12, 13, 14, 17]
JS = [0, 2, 3, 4, 5, 6]
KB = 24

def monos(D):
    return [(d - i, i - j, j) for d in range(D + 1) for i in range(d + 1) for j in range(i + 1)]

def load(path, tags=None):
    out = {}
    for ln in open(path):
        w = ln.rstrip('\n').split('\t')
        if w[0] == 'tag' or (tags is not None and w[0] not in tags):
            continue
        S, wd, D = int(w[1]), int(w[2]), int(w[3])
        pins, rN = [int(x) for x in w[4].split(',')], [int(x) for x in w[5].split(',')]
        ts = monos(D)
        st = {}
        for a, s in zip(NEED, w[6:]):
            r = []
            for h in s.split(':'):
                n, m = int(h, 16), (1 << wd) - 1
                dg = []
                for _ in ts:
                    c = n & m
                    n >>= wd
                    dg.append(-(c >> 1) if c & 1 else c >> 1)
                assert n == 0
                r.append(dg)
            st[a] = r
        out[w[0]] = dict(tag=w[0], S=S, wd=wd, D=D, a=pins[0::2], b=pins[1::2], rN=rN, ts=ts, st=st)
    return out

def pins(t, TC, TH):

    S, k = t['S'], KB
    M, H = [], []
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
    E, F = 2 ** (k * D + S), 2 ** (k * D)
    A = [(0, 0, 0)] * 18
    N = len(t['rN']) // 2
    for a in NEED:
        c, w = [], []
        for i in range(2):
            g = sum(x * y for x, y in zip(t['st'][a][i], mv))
            n = sum(abs(x) * y for x, y in zip(t['st'][a][i], dv)) + t['rN'][a + i * N] * F
            d = (2 * g * Q + E) // (2 * E)
            c.append(d)
            w.append(abs(g * Q - d * E) + n * Q)
        s2 = w[0] ** 2 + w[1] ** 2
        R = -(-up(s2) // E)
        assert s2 <= (R * E) ** 2
        A[a] = (c[0], c[1], R)
    return A

def eta2(A):
    d1, d2, R = A
    e = LP.csqrt(d1 * Q, d2 * Q)
    N = math.isqrt(e[0] ** 2 + e[1] ** 2)
    if N == 0:
        return None
    x = (d1 * Q - (e[0] * e[0] - e[1] * e[1]), d2 * Q - (e[0] * e[1] + e[1] * e[0]))
    x2 = x[0] ** 2 + x[1] ** 2
    W = -(-(R * Q + up(x2)) // N)
    r = W * N - R * Q
    assert N * N <= e[0] ** 2 + e[1] ** 2 and 0 <= r and x2 <= r * r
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

def vix(j):
    return 9 + j if j < 3 else 8 + j

def parts(t, TC, TH):
    M, H = pins(t, TC, TH)
    A = discs(t, M, H)
    V = {j: ((Q, 0, 0) if j == 3 else A[vix(j)]) for j in JS}
    nV = [up(V[j][0] ** 2 + V[j][1] ** 2) if j in V else 0 for j in range(7)]
    W0 = eta0(A[17])
    two = eta2(A[17])
    if two is not None and 5 * two[2] <= 3 * W0:
        e, N, W = two
        es = [e, (-e[0], -e[1])]
    else:
        es, N, W = [(0, 0)], None, W0
    ps = []
    for e in es:
        ne = up(e[0] ** 2 + e[1] ** 2)
        z = {j: zd(A[j], V[j], nV[j], e, ne, W) for j in JS}
        ps.append(dict(e=e, ne=ne, W=W, hF=[z[j] for j in (2, 3, 4, 5, 6)], U=z[0]))
    return dict(M=M, H=H, A=A, nV=nV, N=N, parts=ps)

def cost(t, TC, TH):
    x = parts(t, TC, TH)
    return max(d[2] for p in x['parts'] for d in p['hF'] + [p['U']])

def nodes(t, box, split=(), rmax=None, dmax=0, path=''):

    TC, TH = list(box[0]), list(box[1])
    if path in split or (rmax is not None and len(path) < dmax and cost(t, TC, TH) > rmax):
        best = min(range(3), key=lambda k: (max(cost(t, *b) for b in LP.halves((TC, TH), k)) if TH[k] > 1 else Q * Q))
        lo, hi = LP.halves((TC, TH), best)
        return nodes(t, lo, split, rmax, dmax, path + '0') + nodes(t, hi, split, rmax, dmax, path + '1')
    return [(path, (TC, TH), parts(t, TC, TH))]

def tr(v):
    return '(%d, %d, %d)' % tuple(v)

def cv_lines(loc, cls, ns, t, subs, tree):

    T, pt = ns + 'PT.T', ns + 'PT.pt'
    ab = '%s %s' % (tr(t['a']), tr(t['b']))
    ty = 'UREC.LeafWZN 96 Rel_LN memU (NECK1H.Cell.cellBase CSR HSR) UREC.KeyDX.kapDX UREC.PinNT.ntPins'

    def mem(k):
        return '(List.mem_cons_of_mem _ ' * k + '(List.mem_cons_self ..)' + ')' * k
    ps = [c for s in subs for c in s[3]]
    L = ['/-! the two members of the box, from its tube -/', 'theorem htb_%d : SM1K.PairCV.tubB %s %d 18 = true := SM1K.PairCV.tubB_of (by decide +kernel)' % (loc, T, t['D']),
         'theorem hpc_%d : (%s).pcs = SM1K.PairCV.pcsOf %s := rfl' % (loc, T, ab),
         '/-- the parts of the box -/', 'noncomputable abbrev lyps_%d : List (%s) := [%s]' % (loc, ty, ', '.join(ps)),
         'noncomputable abbrev bs_%d : List (List ℤ × List ℕ) := [%s]' % (loc, ', '.join('([%s], [%s])' % (LP.zl(s[0]), LP.nl(s[1])) for s in subs)),
         'theorem hcv_%d : UREC.tileCovCB bs_%d (%s) (UREC.dblZ TC_%d) (UREC.dblN TH_%d) = true := by decide +kernel' % (loc, loc, tree, loc, loc)]
    k = 0
    for i, (TC, TH, x, cs) in enumerate(subs):
        A = 'A_%d_%d' % (loc, i)
        L += ['noncomputable abbrev %s : List (ℤ × ℤ × ℕ) := [%s]' % (A, ', '.join(tr(v) for v in x['A'])),
              'theorem hck_%d_%d : SM1K.PairCV.cvB %s %d %d %s [%s] [%s] %s %s %s = true := by decide +kernel' % (loc, i, T, KB, t['D'], ab, LP.zl(TC), LP.nl(TH), tr(x['M']), tr(x['H']), A),
              'theorem hs_%d_%d {zs : List (%s)} (h : ∀ y ∈ lyps_%d, y ∈ zs) : SM1K.PairCV.SubC %s %d [%s] [%s] zs :=' % (loc, i, ty, loc, pt, cls, LP.zl(TC), LP.nl(TH))]
        nV = '[%s]' % ', '.join(str(n) for n in x['nV'])
        ip = lambda q, c: '(SM1K.PairCV.isPrtC_of (A := %s) (nV := %s) (e := %s) (ne := %d) (W := %d) (by decide +kernel) %s rfl)' % (A, nV, LP.pr(q['e']), q['ne'], q['W'], c)
        q = x['parts']
        if x['N'] is None:
            L.append('  SM1K.PairCV.subC_one %s htb_%d hpc_%d rfl hck_%d_%d (W := %d) (by decide +kernel) %s (h _ %s)' % (pt, loc, loc, loc, i, q[0]['W'], ip(q[0], cs[0]), mem(k)))
        else:
            L.append('  SM1K.PairCV.subC_two %s htb_%d hpc_%d rfl hck_%d_%d (e := %s) (N := %d) (W := %d) (by decide +kernel) %s %s (h _ %s) (h _ %s)' % (
                pt, loc, loc, loc, i, LP.pr(q[0]['e']), x['N'], q[0]['W'], ip(q[0], cs[0]), ip(q[1], cs[1]), mem(k), mem(k + 1)))
        k += len(cs)
    L += ['/-- **the pair leaf lies in its parts** -/',
          'theorem hprt_%d {zs : List (%s)} (h : ∀ y ∈ lyps_%d, y ∈ zs) : SM1K.Parts.PartK %d lfx_%d zs :=' % (loc, ty, loc, cls, loc),
          '  SM1K.PairCV.partK_cv %s (TC := TC_%d) (TH := TH_%d) rfl hQ_%d (fun _ _ hL => hL) rfl (fun _ _ _ _ _ _ hz => hz) bs_%d (UREC.cover_of_tileCovCB hcv_%d)' % (pt, loc, loc, loc, loc, loc),
          '    (by', '      intro b hb', '      simp only [bs_%d, List.mem_cons, List.not_mem_nil, or_false] at hb' % loc, '      rcases hb with %s' % ' | '.join(['rfl'] * len(subs))]
    L += ['      · exact hs_%d_%d h' % (loc, i) for i in range(len(subs) - 1)] + ['      · exact hs_%d_%d h)' % (loc, len(subs) - 1)]
    return L

if __name__ == '__main__':
    import sys, time
    F = {}
    for ln in open(sys.argv[2]):
        w = ln.rstrip('\n').split('\t')
        if w[0] == 'tag':
            h = {x: i for i, x in enumerate(w)}
            continue
        F[w[0]] = [float(w[h[k]]) for k in ('e_lo', 'e_hi', 's_lo', 's_hi', 'v_lo', 'v_hi')]
    e0, e1 = float(sys.argv[3]), float(sys.argv[4])
    tags = sys.argv[5].split(',') if len(sys.argv) > 5 else sorted(F)[::25]
    T = load(sys.argv[1], set(tags))
    print('tag | |D| radius of D | radius c v | one box: parts, W, largest radius | small boxes / parts for largest radius .08 .05 .03 .02')
    for t in tags:
        b = F[t]
        rng = [(max(b[0], e0), min(b[1], e1)), (b[2], b[3]), (b[4], b[5])]
        TC, TH = [round((x[0] + x[1]) / 2 * Q) for x in rng], [round((x[1] - x[0]) / 2 * Q) for x in rng]
        t0 = time.time()
        x = parts(T[t], TC, TH)
        t1 = time.time() - t0
        A = x['A']
        out = []
        for rm in (.08, .05, .03, .02):
            nd = nodes(T[t], (TC, TH), (), int(rm * Q), 10)
            out.append('%d/%d' % (len(nd), sum(len(y[2]['parts']) for y in nd)))
        print(t, '%.2e %.1e' % (math.hypot(A[17][0], A[17][1]) / Q, A[17][2] / Q), '| %.1e %.1e' % (max(A[a][2] for a in (0, 2, 3, 4, 5, 6)) / Q, max(A[a][2] for a in (9, 11, 12, 13, 14)) / Q),
              '| %d W %.3f r %.3f' % (len(x['parts']), x['parts'][0]['W'] / Q, max(d[2] for p in x['parts'] for d in p['hF'] + [p['U']]) / Q), '|', ' '.join(out), '| %.1f ms' % (1000 * t1))
