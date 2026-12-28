#!/usr/bin/env python3
"""gen_kc_v8.py: the row of a search for a certificate of one solution as Lean text. ctree() reads the tokens of a row (parts of the box with their records, below them trees of small boxes, on the
leaves the rules), side() writes the definitions and theorems of one side. A theorem holds at most a given number of leaves; a larger part is taken apart (same record on both halves). The
environment AR names the form of the rules on the leaves: empty = first form, n = products in floating numbers, w = with the wide rules and projected values."""
import os, sys, collections
sys.dont_write_bytecode = True; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'nd'))
import gen_nd as GN
import ruls_zj as RZ      # a size box z may follow a program box; a projected box j too
AR = os.environ.get('AR', ''); assert AR in ('', 'n', 'p', 'w'), AR
TY, TK, SK, IC, IM = ('WR (RZ ⊕ XT)', 'tstW arZ pt5', 'sideW arZ pt5', 'inKW_certW arZ pt5', 'RTKC.CertV4') if AR == 'w' else ('RZ', 'tstM arZ pt5', 'sideM arZ pt5', 'inKW_certM arZ pt5', 'RTKC.CertV3') if AR else ('RulX PFl ⊕ SzT', 'tstK pt5', 'sideK pt5', 'inKW_cert pt5', 'RTKC.CertV1')
RU = GN.RU; _leaf0 = RZ.leaf; RZ.Unread = RU.Unread
_rng0 = RU.rng; SC1 = 1 << 80; _R1 = _rng0([SC1, SC1, 0], [SC1, SC1, 0], 1)
RU.rng = lambda lo, hi, eU: _R1       # sigma = r = 1 in the certificate charts (box U = R = 1, eU = 1)
RZ.rng = RU.rng
def leafk(z, i, lo, hi, eU, cnt):
    if AR != 'w': return leafo(z, i, lo, hi, eU, cnt)
    if z[i] == 'j':
        if z[i + 21] == 'j': raise RU.Unread('j twice')
        k, t, j = leafk(z, i + 21, lo, hi, eU, cnt); assert t.startswith('(.o '), t[:40]; cnt['projected'] += 1
        return k, '(.j %s %d [%s] %s)' % (RU.fl(z[i + 1]), int(z[i + 2]), ', '.join(I(int(x)) for x in z[i + 3:i + 21]), t[4:-1]), j
    if z[i] == 'z' and int(z[i + 2]) >= 20:
        kd = int(z[i + 2]) - 20; assert 0 <= kd <= 3, kd; cnt['wide%d' % kd] += 1
        return 'S', '(.o (.inr ⟨%s, %d, %s, %s⟩))' % (RU.fl(z[i + 1]), kd, I(int(z[i + 3])), I(int(z[i + 4]))), i + 5
    k, t, j = leafo(z, i, lo, hi, eU, cnt); return k, '(.o (.inl %s))' % t, j
def leafo(z, i, lo, hi, eU, cnt):
    if z[i] == 'z':
        cnt['size' + z[i + 2]] += 1
        if z[i + 2] not in '01': raise RU.Unread('size kind')
        return 'S', '(.inr ⟨%s, %s⟩)' % (RU.fl(z[i + 1]), 'true' if z[i + 2] == '1' else 'false'), i + 3
    k, t, j = _leaf0(z, i, lo, hi, eU, cnt)
    if k != "S": raise RU.Unread("kind %s" % k)
    for q in ("pair", "face", "cross", "crossF"): t = t.replace("(.%s .p " % q, "(.%s .%s " % (q, "n" if AR == "w" else AR) if AR else "(.%s " % q)
    return "S", "(.inl %s)" % t, j
RU.leaf = leafk
SC = 1 << 80
def I(n): return '(.ofNat %d)' % n if n >= 0 else '(.negSucc %d)' % (-n - 1)
def split_nt(t, lo, hi, n):
    """a tree of small boxes (nested tuples) with more than n end tests -> list of (cuts above it, subtree) with the tube kept on both halves"""
    return None
def nparse(z, lo, hi, cnt):
    """tokens of the tree of a part -> nested: ("t", text of the six radii, sub) | ("c", axis, cut, l, r) | ("f", text)"""
    def go(i, lo, hi):
        if z[i] == "t":
            P = 0
            for a in range(6):
                n = int(z[i + 1 + a])
                if not 0 <= n < 2 ** 48: raise RU.Unread("radius")
                P |= n << (48 * a)
            s, j = go(i + 7, lo, hi); cnt["t"] += 1; return ("t", "0x%x" % P, s), j
        if z[i] == "c":
            a, c = int(z[i + 1]), int(z[i + 2]); assert lo[a] < c < hi[a], "cut outside"; h1, l2 = list(hi), list(lo); h1[a] = c; l2[a] = c
            s, j = go(i + 3, lo, h1); t, j = go(j, l2, hi); return ("c", a, c, s, t), j
        k, t, j = leafk(z, i, lo, hi, 3, cnt); return ("f", t), j
    s, j = go(0, list(lo), list(hi)); assert j == len(z), "tokens left"; return s
def nleaf(t): return 1 if t[0] == "f" else nleaf(t[2]) if t[0] == "t" else nleaf(t[3]) + nleaf(t[4])
def ntext(t): return "(.fin %s)" % t[1] if t[0] == "f" else "(.tub %s %s)" % (t[1], ntext(t[2])) if t[0] == "t" else "(.cut %d %s %s %s)" % (t[1], I(t[2]), ntext(t[3]), ntext(t[4]))
def halves(t):
    """(axis, cut, l, r) of the first cut, the tubes above it on both halves"""
    tb = []
    while t[0] == "t": tb.append(t[1]); t = t[2]
    if t[0] == "f": return None
    l, r = t[3], t[4]
    for x in reversed(tb): l, r = ("t", x, l), ("t", x, r)
    return t[1], t[2], l, r
def ctree(z, cnt, nmax):
    """tree of parts -> nested ("C", axis, cut, l, r) | ("P", text)"""
    def big(pre, t):
        if nleaf(t) > nmax:
            x = halves(t)
            if x: cnt["part taken apart"] += 1; return ("C", x[0], x[1], big(pre, x[2]), big(pre, x[3]))
        cnt["piece"] += 1; return ("P", "(.prt %s %s)" % (pre, ntext(t)))
    def go(i, lo, hi):
        if z[i] == "C":
            a, c = int(z[i + 1]), int(z[i + 2]); h1, l2 = list(hi), list(lo); assert lo[a] < c < hi[a], "cut outside"; h1[a] = c; l2[a] = c
            s, j = go(i + 3, lo, h1); t, j = go(j, l2, hi); return ("C", a, c, s, t), j
        assert z[i] == "Q", z[i]
        Q = [int(x) for x in z[i + 1:i + 67]]; i += 67; W = max(abs(x).bit_length() for x in Q) + 2; P = sum((x + (1 << (W - 1))) << (W * k) for k, x in enumerate(Q))
        assert z[i] == "P", z[i]
        Y = [int(x) for x in z[i + 1:i + 73]]; i += 73; a = [int(x) for x in z[i:i + 244]]; i += 244; assert z[i] == "|"; b = [int(x) for x in z[i + 1:i + 37]]; i += 37; j = i
        while j < len(z) and z[j] not in ("C", "Q"): j += 1
        if max(b) >= 2 ** 44 or min(b) < 0 or max(abs(x) for x in a[4:]) >= 2 ** 47: raise RU.Unread("tube data")
        t = nparse(z[i:j], lo, hi, cnt); cnt["part"] += 1; T = sum((n + 2 ** 47) << (48 * k) for k, n in enumerate(a[4:]))
        return big("%d 0x%x %s ⟨0x%x, %d, %d, %d, %d, 0x%x⟩" % (W, P, GN.ytxt(Y), T, *a[:4], sum(n << (44 * k) for k, n in enumerate(b))), t), j
    s, j = go(0, [-SC] * 3, [SC] * 3); assert j == len(z), "tokens left"; return s
def side(tr, i, sd, X, c):
    """defs and theorems of one side: pieces, tree, the joined theorem"""
    o = []; n = [0]; sg = "true" if sd == "S" else "false"; F = "(rwK %s %s_pc %s_h) p%s (%s (%s).mx1 %s %s_pc %s_h)" % (X, c, c, i, TK, X, sg, c, c)
    def go(t, lo, hi):
        if t[0] == "P":
            q = "%s%s_%d" % (sd, i, n[0]); n[0] += 1; o.append("noncomputable def q%s : CT (%s) := %s" % (q, TY, t[1])); o.append("theorem r%s : ctB %s q%s %s %s = true := by decide +kernel" % (q, F, q, lo, hi)); return "q" + q, "r" + q
        a, b = go(t[3], lo, "(stI %s %d %s)" % (hi, t[1], I(t[2]))); x, y = go(t[4], "(stI %s %d %s)" % (lo, t[1], I(t[2])), hi); return "(.cut %d %s %s %s)" % (t[1], I(t[2]), a, x), "(ctB_cut %s %s)" % (b, y)
    a, b = go(tr, "loA", "hiA"); o.append("noncomputable def t%s%s : CT (%s) := %s" % (sd, i, TY, a)); return o, b, F
