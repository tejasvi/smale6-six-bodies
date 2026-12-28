"""FPK.D.R<row>.M<j>: for each certificate of the list the printed polynomials of degree 4 of its unknowns and a tree of small boxes, on each of which the kernel sees that no needed point lies in it.
Everything is computed here from the certificate and from the cell of the row alone."""
import collections
import math
import re

import forms as K
from certs import monos

HEAD = '/-! kills of certificates of fold row %s (data of the certificates: the modules of the row; polynomials packed; e1Free1 kdprint_v1.py after hdPair1 killstem_v3.py and c143rc3L2 fkstem_v1.py; input 3, hD) -/'
W80, OFF = 80, 1 << 79


def polys(c):
    """for each unknown: digits of degree at most 4 (real, imaginary) at scale 2^64, and two distances to the model of the certificate: the digits of higher degree and the radius.
    (Same numbers as with the packed polynomials of the check: cut at the smaller degree, everything above degree 4 goes into the distance.)"""
    gR, gM, cd = c['cfg']
    n = len(c['X'])
    top = min(cd, gR)                     # what lies above this degree falls away when the centre is made (its error is set to 0 there)
    E = monos(cd)
    n4, nt = 35, len(monos(top))
    lim = 1 << (c['W'] - 11)
    P = []
    for j in range(n):
        q, r = [], []
        for k in (0, 1):
            d = [a << 20 for a in c['X'][j][k]]
            assert all(-lim <= a < lim for a in d), 'digit outside of the word'
            d = d[:nt] + [0] * (n4 - nt)
            q.append(d[:n4])
            r.append(sum(map(abs, d[n4:])) + c['rad'][j + k * n])
        P.append((q[0], q[1], r[0], r[1]))
    return P


def tree(c, P, cell, dmax=26, nmax=10 ** 6):
    """tree of small boxes over the box of the certificate, None if one stays open"""
    pc, hh, single = c['pc'], c['h'], len(P) == 6
    cl, ch = cell[:3], cell[3:]
    st = collections.Counter()

    def rec(B, dep):
        st['n'] += 1
        if K.dead(K.boxP(pc, hh, B), cl, ch):
            return ('d',)
        fm = K.forms(pc, hh, P, B)
        u = fm[2]
        if single:
            try:
                if K.singT(*fm):
                    return ('l', 0, 0, 0)
            except (K.Fail, ZeroDivisionError):
                pass
        else:
            t = K.csqrt(u[2][0])
            m = K.mag(u[2])
            if t != (0, 0) and K.leafP(1, t[0], t[1], fm):
                return ('l', 1, t[0], t[1])
            r = math.isqrt(m * K.T64) + 1
            tn = math.isqrt(t[0] * t[0] + t[1] * t[1])
            if (r < 4 * tn or tn == 0 or m > 2 * K.nU(u[2][0])) and K.leafP(0, r, 0, fm):
                return ('l', 0, r, 0)
        if dep >= dmax or st['n'] > nmax:
            raise K.Fail
        v = [sum(K.nU(f[1 + a]) / (K.nU(f[0]) + 1.) for f in u) for a in range(3)]
        a = max(range(3), key=lambda i: v[i])
        x, y = K.halves(B, a)
        return ('n', a, rec(x, dep + 1), rec(y, dep + 1))
    try:
        return rec(K.FULL, 0)
    except K.Fail:
        return None


lt = lambda x: '(%d)' % x if x < 0 else '%d' % x
leaves = lambda t: 1 if t[0] == 'l' else 0 if t[0] == 'd' else leaves(t[2]) + leaves(t[3])


def show(t):
    return '.drop' if t[0] == 'd' else '(.leaf %d %s %s)' % (t[1], lt(t[2]), lt(t[3])) if t[0] == 'l' else '(.n%d %s %s)' % (t[1] + 1, show(t[2]), show(t[3]))


def pack(L):
    assert len(L) == 35 and all(-OFF <= x < OFF for x in L), 'digit too large'
    return sum((x + OFF) << (W80 * i) for i, x in enumerate(L))


TS, TP, PS, PP = 32, 14, 24, 10           # a check with more boxes than TS (single root) or TP (pair) goes in parts of at most PS or PP boxes


def cut(i, fn, ks, q, C, t):
    """the check of certificate i in parts, each its own theorem (the kernel gives its memory back between two theorems), joined by HDP1.KL2J"""
    pair = fn != 'killU'
    pc, h, rR, rI, X = q
    parts = []
    lim = PP if pair else PS

    def top(t, B):
        if t[0] != 'n' or leaves(t) <= lim:
            parts.append((t, B))
            return '(.cut %d)' % (len(parts) - 1)
        l_, r_ = K.halves(B, t[1])
        a = top(t[2], l_)
        return '(.n%d %s %s)' % (t[1] + 1, a, top(t[3], r_))
    pt = top(t, K.FULL)
    k = len(parts)
    lf = 'leafG' if pair else 'leafSG'
    dd = 'ddB %s %s %s []' % (pc, h, C)
    O = []
    for j, (u, B) in enumerate(parts):
        O += ['noncomputable def s%s_%d : KT := %s' % (i, j, show(u)), 'noncomputable def b%s_%d : Bx := ⟨%s⟩' % (i, j, ', '.join(lt(x) for x in B)),
              'theorem h%s_%d : treeR (%s %s %s p%s) (%s) s%s_%d b%s_%d = true := by decide +kernel' % (i, j, lf, pc, h, i, dd, i, j, i, j)]
    O += ['noncomputable def sf%s : ℕ → KT' % i] + ['  | %d => s%s_%d' % (j, i, j) for j in range(k)] + ['  | _ => .drop', 'noncomputable def cf%s : ℕ → Bx' % i] + ['  | %d => b%s_%d' % (j, i, j) for j in range(k)]
    O += ['  | _ => Bx.top', 'noncomputable def pt%s : PT := %s' % (i, pt)]
    k0, k1, k2 = ks
    nu = 11 if pair else 6
    O += ['theorem hp%s : polysG %s (envMof %s %s %d %s %s %s %s (xR %s %s %s)) %d p%s = true := by decide +kernel' % (i, k1, k0, k1, nu, pc, h, rR, rI, k0, k2, X, nu, i),
          'theorem hh%s : ∀ j < %d, treeR (%s %s %s p%s) (%s) (sf%s j) (cf%s j) = true' % (i, k, lf, pc, h, i, dd, i, i)] + ['  | %d, _ => h%s_%d' % (j, i, j) for j in range(k)] + ['  | m + %d, h => absurd h (by omega)' % k]
    O += ['theorem k%s : %s %s %s %s %s %s %s p%s (plug sf%s pt%s) %s [] = true := %s %d cf%s sf%s pt%s hp%s hh%s (by decide +kernel)' % (i, fn, ' '.join(ks), pc, h, rR, rI, X, i, i, i, C, 'killT_split' if pair else 'killU_split', k, i, i, i, i, i)]
    return O


def module(name, row, cell, items, split, crow=None):
    """name = FPK.D.R<row>.M<j>; items = [(module of the certificate, its number there, certificate)]; split: large checks in parts; crow: row of the cell where it is another one"""
    crow = crow or row
    B, ax, C, any_cut = [], [], 'FPK.C.R%s.C' % crow, False
    for i, (md, k, c) in enumerate(items):
        P = c.get('P') or polys(c)
        t = tree(c, P, cell)
        assert t is not None, ('a small box stays open', md, k)
        pair = len(P) == 11
        fn = 'killT leafG' if pair else 'killU'
        ks = ['%sK%d' % (c['px'], g) for g in c['cfg']]
        q = ['%s.c%d_%s' % (md, k, x) for x in ('pc', 'h', 'rR', 'rI', 'X')]
        B.append('noncomputable def p%d : List CP := [%s]' % (i, ', '.join('cp 0x%x 0x%x %d %d' % (pack(p[0]), pack(p[1]), p[2], p[3]) for p in P)))
        if split and leaves(t) > (TP if pair else TS):
            B += cut(i, fn, ks, q, C, t)
            any_cut = True
        else:
            s = show(t)
            B.append('theorem k%d : %s %s %s p%d %s %s [] = true := by decide +kernel' % (i, fn, ' '.join(ks), ' '.join(q), i, s if s[0] == '(' else '(' + s + ')', C))
        ax.append('#print axioms %s.k%d' % (name, i))
    h = ['import FPK.PackV1'] + (['import HDP1.KL2J'] if any_cut else []) + ['import FPK.C.R' + crow] + ['import ' + m for m in sorted({x[0] for x in items})]
    h += ['', 'set_option autoImplicit false', 'set_option linter.all false', 'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0', '', HEAD % row, '', 'namespace ' + name, '',
          'open MixTM5 MixTMKits5 %sFLW494 HDP1.KL2 FPK' % ('MixTMS ' if any_cut else ''), '']
    return '\n'.join(h + B + ['', 'end ' + name, ''] + ax) + '\n'


def cellmodule(row, cell):
    return ('import C143L1.CheckV1\nimport WDL1.BoxW\n\nset_option autoImplicit false\n\n/-! # FPK.C.R%s (e1Free1 kdprint_v1.py, after c143rc3L2 fkstem_v1.py): the cell box of the fold row %s -/\n\n'
            'namespace FPK.C.R%s\n\nopen C143L1 WDL1\n\ndef C : LBox := mkBoxW %s\n\nend FPK.C.R%s\n' % (row, row, row, ' '.join('(%d)' % x for x in cell), row))
