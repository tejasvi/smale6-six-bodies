#!/usr/bin/env python3
"""gen_kc_v8.py: certificates of leaves as Lean text, one theorem a part; here a library: tables, printers of numbers and leaves for gen_kp_v4.py."""
import os, sys, collections
sys.dont_write_bytecode = True; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'nd'))
import gen_nd as GN
import ruls_zj as RZ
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
def main():
    ssm, certs, res, outd, stf, jbf = sys.argv[1:7]; opt = dict(x.split('=', 1) for x in sys.argv[7:]); maxs = float(opt.get("MAXS", 400)); ns = opt.get("NS", "C"); nmax = int(opt.get("LEAVES", 60)); R = {}; want = set(open(opt['ONLY']).read().split()) if 'ONLY' in opt else None
    for fn in res.split(','):
        for ln in open(fn):
            w = ln.rstrip('\n').split('\t')
            if want is not None and w[0] not in want: continue
            if (w[0], w[2]) not in R or (int(R[(w[0], w[2])][4]) <= 0 < int(w[4])): R[(w[0], w[2])] = w
    names = {a for a, _ in R}; KT = {}
    for ln in open(ssm):
        f = ln.rstrip('\n').split('\t'); c = f[7] + '.' + f[8]
        if f[2] == 'certSetS' and c in names: KT.setdefault(c, set()).add((f[3], f[4], f[5], f[6]))
    D = {}
    for fn in certs.split(','):
        for ln in open(fn):
            nm, sd = ln.split(' ', 2)[:2]
            if sd != 'S' or nm not in names: continue
            w = ln.split(); assert w[3] == '6'; lo, hi = [float(x) for x in w[12:15]], [float(x) for x in w[15:18]]; p = [int(x) for x in w[18:]]; assert len(p) == 6 * 72, len(p); D[nm] = (w[2], max(x + 1 for x in lo), max(1 - x for x in hi), [(p[72 * a:72 * a + 35], p[72 * a + 35:72 * a + 70], p[72 * a + 70], p[72 * a + 71]) for a in range(6)])
    st, by = [], collections.defaultdict(list); lim = int(opt.get('LIMIT', 0)); tot = collections.Counter()
    for nm in sorted(names):
        s, n = R.get((nm, 'S')), R.get((nm, 'N')); cls, dl, dh, P = D[nm]; op = ''.join(k for k, w in (('S', s), ('N', n)) if w is None or int(w[4]) <= 0); K = sum(float(x[2:]) for w in (s, n) if w is not None and int(w[4]) > 0 for x in w if x.startswith('K='))
        row = [nm, cls, s[4] if s else '-', n[4] if n else '-', '%.1f' % K]
        if op: st.append(row + ['OPEN ' + op, '-', '-']); tot['open ' + op] += 1; continue
        if max(dl, dh) > 1e-6: st.append(row + ['UNREAD part of the box only', '-', '-']); tot['part of the box'] += 1; continue
        if len(KT.get(nm, ())) != 1: st.append(row + ['UNREAD kits %s' % sorted(KT.get(nm, ())), '-', '-']); tot['kits'] += 1; continue
        cnt = collections.Counter()
        try: tx = (ctree(s[-1].split(), cnt, nmax), ctree(n[-1].split(), cnt, nmax))
        except (RU.Unread, AssertionError) as e: st.append(row + ['UNREAD %s' % e, '-', '-']); tot['unread'] += 1; continue
        by[nm.rsplit('.', 1)[0]].append((nm, cls, K, P, tx, cnt, next(iter(KT[nm])), row)); tot['ok'] += 1
        if lim and tot['ok'] >= lim: break
    jobs = []
    GR = float(opt.get('GRP', 0)); todo = []; ng = 0
    if GR:
        g, k = [], 0.
        for x in (x for ks in sorted(by) for x in by[ks]):
            if g and k + x[2] > GR: todo.append((None, [g])); g, k = [], 0.
            g.append(x); k += x[2]
        if g: todo.append((None, [g]))
    else: todo = [(ks, None) for ks in sorted(by)]
    for ks, grp in todo:
        if not GR: L = by[ks]; grp = [L] if sum(x[2] for x in L) <= maxs else [[x] for x in L]
        for g in grp:
            srcs = sorted({'FLW494.' + x[0].rsplit('.', 1)[0] for x in g}); o = []; ax = []; jj = -1
            if GR: mod = 'RTKC.%s.%s%04d' % (ns, opt['PRE'], ng); ng += 1
            else: _, stem, mk = ks.split('.'); mod = "RTKC.%s.%s.%s" % (ns, stem, mk) + ('' if len(grp) == 1 else 'c' + g[0][0].rsplit('.', 1)[1])
            for nm, cls, K, P, tx, cnt, (X, kr, km, kc), row in g:
                jj += 1; i = nm.rsplit('.', 1)[1]; c = 'FLW494.' + nm.rsplit('.', 1)[0] + '.c' + i; i = str(jj) if GR else i; p = '.two' if cls == '1' else '.three'; assert X == ('HDP1.Ch.m1k0.ch' if cls == '1' else 'HDP1.Ch.m3k0.ch'), (nm, X, cls); lok = km + '_lok'
                (oS, jS, FS), (oN, jN, FN) = side(tx[0], i, "S", X, c), side(tx[1], i, "N", X, c)
                o += ['/-! certificate %s: %s; estimate %.0f s -/' % (nm, ' '.join('%s %d' % x for x in sorted(cnt.items())), K),
                      'noncomputable def p%s : List KL2.CP := [%s]' % (i, ',\n  '.join('⟨[%s], [%s], %d, %d⟩' % (', '.join(map(I, a)), ', '.join(map(I, b)), r, q) for a, b, r, q in P)),
                      *oS, *oN,
                      'theorem a%s : polK %s %s %s %s_pc %s_h %s_rR %s_rI %s_X p%s = true := by decide +kernel' % (i, kr, km, kc, c, c, c, c, c, i),
                      "theorem s%s : %s %s true %s_pc %s_h p%s tS%s loA hiA = true :=\n  show ctB %s tS%s loA hiA = true from %s" % (i, SK, X, c, c, i, i, FS, i, jS),
                      "theorem n%s : %s %s false %s_pc %s_h p%s tN%s loA hiA = true :=\n  show ctB %s tN%s loA hiA = true from %s" % (i, SK, X, c, c, i, i, FN, i, jN),
                      'theorem kw%s (hEq : GBRest.EdgeClosed GBRest.EqCubesReg) (T : C143L1.LBox) (Rg : ℝ → ℝ → ℝ → Prop) : InKW %s (FLW494.certSetS %s %s %s %s %s_pc %s_h %s_rR %s_rI %s_X T Rg) :=' % (i, p, X, kr, km, kc, c, c, c, c, c),
                      '  %s hEq %s %s %s %s %s (by decide) rfl rfl a%s s%s n%s T Rg' % (IC, X, kr, km, kc, lok, i, i, i), '']; ax.append('#print axioms %s.kw%s' % (mod, i)); st.append(row + ['OK', '%s.kw%s' % (mod, i), mod])
            hd = ['import %s' % IM] + ['import %s' % x for x in srcs] + ['', 'set_option autoImplicit false', 'set_option linter.all false', 'set_option exponentiation.threshold 5000', 'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0', 'set_option Elab.async false', '',
                  '/-! # %s (gen_kc_v8.py): blocks of certificates of %s and their sign partners in `HDFIN.KW` by the mass and size rules of the kill node, one record per part. Standard axioms only. -/' % (mod, srcs[0] if len(srcs) == 1 else '%d certificate modules' % len(srcs)), '', 'namespace %s' % mod, '', 'open C14HD (stI)\nopen U0AN U0AN.G F2NG HDP1 RTKC RTHD1 HDFIN MixTMKits5 FLW494', 'open RCLOC.EdgeW (MPos)', '']
            f = os.path.join(outd, mod.replace('.', '/') + '.lean'); os.makedirs(os.path.dirname(f), exist_ok=True); open(f, 'w').write('\n'.join(hd + o + ['end %s' % mod, ''] + ax) + '\n'); jobs.append((mod, sum(x[2] for x in g), len(g)))
    open(stf, 'w').write(''.join('\t'.join(map(str, r)) + '\n' for r in st)); open(jbf, 'w').write(''.join('%s\t%.1f\t%d\n' % j for j in sorted(jobs, key=lambda x: -x[1])))
    print('certificates', len(names), dict(tot), 'modules', len(jobs), 'kernel seconds %.0f' % sum(j[1] for j in jobs), 'largest %.0f' % max([j[1] for j in jobs] or [0]))
if __name__ == '__main__': main()
