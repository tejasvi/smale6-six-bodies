#!/usr/bin/env python3
"""gen_kp_v4.py: the row of a search for a certificate of two solutions as Lean text; the same parts as gen_kc_v8.py, which it loads. dtree() reads the tokens of a row: C axis cut | X (no point
is wanted there) | D (one disc for both solutions) | L (the two solutions apart, each with its own test); side() writes the definitions and theorems of one side."""
import os, sys, collections
sys.dont_write_bytecode = True; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'nd'))
import gen_kc_v8 as GC
TY, TK = GC.TY, GC.TK; SK, IC, IM = ('sideX arZ pt5', 'inKW_pairW arZ pt5', 'RTKC.PairV4') if GC.AR == 'w' else ('sideR arZ pt5', 'inKW_pairM arZ pt5', 'RTKC.PairV3') if GC.AR else ('sideP pt5', 'inKW_pair pt5', 'RTKC.PairV1')
GN, RU, I, SC, leafk, ntext = GC.GN, GC.RU, GC.I, GC.SC, GC.leafk, GC.ntext
CELL = {'302231454903657293676544': '1023', '453347182355485940514816': '1031'}
def ntree(z, i, lo, hi, cnt):
    """tree of small boxes starting at token i -> (nested, next)"""
    if z[i] == 't':
        P = 0
        for a in range(6):
            n = int(z[i + 1 + a])
            if not 0 <= n < 2 ** 48: raise RU.Unread('radius')
            P |= n << (48 * a)
        s, j = ntree(z, i + 7, lo, hi, cnt); cnt['t'] += 1; return ('t', '0x%x' % P, s), j
    if z[i] == 'c':
        a, c = int(z[i + 1]), int(z[i + 2]); assert lo[a] < c < hi[a], 'cut outside'; h1, l2 = list(hi), list(lo); h1[a] = c; l2[a] = c
        s, j = ntree(z, i + 3, lo, h1, cnt); t, j = ntree(z, j, l2, hi, cnt); return ('c', a, c, s, t), j
    e = i + 1
    while e < len(z) and z[e] not in ('C', 'X', 'D', 'L', 'Q'): e += 1
    k, t, j = leafk(z[i:e], 0, lo, hi, 3, cnt); return ('f', t), i + j
def root(z, i, lo, hi, cnt):
    if z[i] != 'Q': t, j = ntree(z, i, lo, hi, cnt); assert t[0] == 'f', 'root leaf'; cnt['dir'] += 1; return '(.dir %s)' % t[1], j
    Q = [int(x) for x in z[i + 1:i + 67]]; i += 67; W = max(abs(x).bit_length() for x in Q) + 2; P = sum((x + (1 << (W - 1))) << (W * k) for k, x in enumerate(Q)); assert z[i] == 'P', z[i]
    Y = [int(x) for x in z[i + 1:i + 73]]; i += 73; a = [int(x) for x in z[i:i + 244]]; i += 244; assert z[i] == '|'; b = [int(x) for x in z[i + 1:i + 37]]; i += 37
    if max(b) >= 2 ** 44 or min(b) < 0 or max(abs(x) for x in a[4:]) >= 2 ** 47: raise RU.Unread('tube data')
    t, j = ntree(z, i, lo, hi, cnt); cnt['record'] += 1; T = sum((n + 2 ** 47) << (48 * k) for k, n in enumerate(a[4:]))
    return '(.rcd %d 0x%x %s ⟨0x%x, %d, %d, %d, %d, 0x%x⟩ %s)' % (W, P, GN.ytxt(Y), T, *a[:4], sum(n << (44 * k) for k, n in enumerate(b)), ntext(t)), j
def dtree(z, cnt):
    """-> nested ('C', axis, cut, l, r) | ('L', text, weight)"""
    def go(i, lo, hi):
        if z[i] == 'C':
            a, c = int(z[i + 1]), int(z[i + 2]); assert lo[a] < c < hi[a], 'cut outside'; h1, l2 = list(hi), list(lo); h1[a] = c; l2[a] = c
            s, j = go(i + 3, lo, h1); t, j = go(j, l2, hi); return ('C', a, c, s, t), j
        if z[i] == 'X': cnt['drop'] += 1; return ('L', '.drp', .1), i + 1
        if z[i] == 'D':
            r, sr, si = [int(x) for x in z[i + 1:i + 4]]; t, j = ntree(z, i + 4, lo, hi, cnt); assert t[0] == 'f', 'disc leaf'; cnt['disc'] += 1; return ('L', '(.dsc %d %s %s %s)' % (r, I(sr), I(si), t[1]), 1.), j
        assert z[i] == 'L', z[i]
        n = [int(x) for x in z[i + 1:i + 30]]; r, v, m0, dr, di = n[:5]; co = n[5:25]; s4 = n[25:29]; assert min(r, v, m0) >= 0, 'sign'; k0 = cnt['record']; x, j = root(z, i + 30, lo, hi, cnt); y, j = root(z, j, lo, hi, cnt); cnt['line'] += 1
        return ('L', '(.sqr %d %d %d %s %s [%s] [%s] %s %s %s)' % (r, v, m0, I(dr), I(di), ', '.join(map(I, co[0::2])), ', '.join(map(I, co[1::2])), ' '.join(map(I, s4)), x, y), 1. + 4 * (cnt['record'] - k0)), j
    s, j = go(0, [-SC] * 3, [SC] * 3); assert j == len(z), 'tokens left'; return s
def wt(t): return t[2] if t[0] == 'L' else wt(t[3]) + wt(t[4])
def dtxt(t): return t[1] if t[0] == 'L' else '(.cut %d %s %s %s)' % (t[1], I(t[2]), dtxt(t[3]), dtxt(t[4]))
def side(tr, i, sd, X, c, C, L, nmax):
    o = []; n = [0]; sg = 'true' if sd == 'S' else 'false'; F = '(rwK %s %s_pc %s_h) p%s (%s (%s).mx1 %s %s_pc %s_h) (ddN %s_pc %s_h %s %s)' % (X, c, c, i, TK, X, sg, c, c, c, c, C, L)
    def go(t, lo, hi):
        if t[0] == 'L' or wt(t) <= nmax:
            q = '%s%s_%d' % (sd, i, n[0]); n[0] += 1; o.append('noncomputable def q%s : DT (%s) := %s' % (q, TY, dtxt(t))); o.append('theorem r%s : dtB %s q%s %s %s = true := by decide +kernel' % (q, F, q, lo, hi)); return 'q' + q, 'r' + q
        a, b = go(t[3], lo, '(stI %s %d %s)' % (hi, t[1], I(t[2]))); x, y = go(t[4], '(stI %s %d %s)' % (lo, t[1], I(t[2])), hi); return '(.cut %d %s %s %s)' % (t[1], I(t[2]), a, x), '(dtB_cut _ _ _ _ %s %s)' % (b, y)
    a, b = go(tr, 'loA', 'hiA'); o.append('noncomputable def t%s%s : DT (%s) := %s' % (sd, i, TY, a)); return o, b, F
