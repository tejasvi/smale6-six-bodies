#!/usr/bin/env python3
"""gen_kp_v4.py: reads the certificates of a pair as trees and prints their leaves (direct boxes, mass and size tests); used by the gen_kz programs and kzlib.py."""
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
def main():
    ssm, certs, cells, res, outd, stf, jbf = sys.argv[1:8]; opt = dict(x.split('=', 1) for x in sys.argv[8:]); maxs = float(opt.get('MAXS', 400)); ns = opt.get('NS', 'CP'); nmax = float(opt.get('LEAVES', 8)); R = {}; want = set(open(opt['ONLY']).read().split()) if 'ONLY' in opt else None
    for fn in res.split(','):
        for ln in open(fn):
            w = ln.rstrip('\n').split('\t')
            if want is not None and w[0] not in want: continue
            if (w[0], w[2]) not in R or (int(R[(w[0], w[2])][4]) <= 0 < int(w[4])): R[(w[0], w[2])] = w
    names = {a for a, _ in R}; KT, CE, D = {}, {}, {}
    for ln in open(ssm):
        f = ln.rstrip('\n').split('\t'); c = f[7] + '.' + f[8]
        if f[2] == 'certSet' and c in names: KT.setdefault(c, set()).add((f[3], f[4], f[5], f[6]))
    for ln in open(cells):
        w = ln.split()
        if w[0] in names: CE[w[0]] = ('(WDL1.mkBoxW %s)' % ' '.join('(%d)' % int(x) for x in w[1:7])) if opt.get('ROW') else CELL[w[1]]
    for ln in open(certs):
        nm, sd = ln.split(' ', 2)[:2]
        if sd != 'S' or nm not in names or nm in D: continue
        w = ln.split(); assert w[3] == '11'; lo, hi = [float(x) for x in w[12:15]], [float(x) for x in w[15:18]]; p = [int(x) for x in w[18:]]; assert len(p) == 11 * 72, len(p); D[nm] = (w[2], max(x + 1 for x in lo), max(1 - x for x in hi), [(p[72 * a:72 * a + 35], p[72 * a + 35:72 * a + 70], p[72 * a + 70], p[72 * a + 71]) for a in range(11)])
    st, by = [], collections.defaultdict(list); lim = int(opt.get('LIMIT', 0)); tot = collections.Counter()
    for nm in sorted(names):
        s, n = R.get((nm, 'S')), R.get((nm, 'N')); cls, dl, dh, P = D[nm]; op = ''.join(k for k, w in (('S', s), ('N', n)) if w is None or int(w[4]) <= 0); K = sum(float(x[2:]) for w in (s, n) if w is not None and int(w[4]) > 0 for x in w if x.startswith('K='))
        row = [nm, cls, s[4] if s else '-', n[4] if n else '-', '%.1f' % K]
        if op: st.append(row + ['OPEN ' + op, '-', '-']); tot['open ' + op] += 1; continue
        if max(dl, dh) > 1e-6: st.append(row + ['UNREAD part of the box only', '-', '-']); tot['part of the box'] += 1; continue
        if len(KT.get(nm, ())) != 1: st.append(row + ['UNREAD kits %s' % sorted(KT.get(nm, ())), '-', '-']); tot['kits'] += 1; continue
        cnt = collections.Counter()
        try: tx = (dtree(s[-1].split(), cnt), dtree(n[-1].split(), cnt))
        except (RU.Unread, AssertionError) as e: st.append(row + ['UNREAD %s' % e, '-', '-']); tot['unread'] += 1; continue
        by[nm.rsplit('.', 1)[0]].append((nm, cls, K, P, tx, cnt, next(iter(KT[nm])), row)); tot['ok'] += 1
        if lim and tot['ok'] >= lim: break
    jobs = []; GR = float(opt.get('GRP', 0)); ROW = bool(opt.get('ROW')); todo = []; ng = 0
    if GR:
        g, k = [], 0.
        for x in (x for ks in sorted(by) for x in by[ks]):
            if g and k + x[2] > GR: todo.append(g); g, k = [], 0.
            g.append(x); k += x[2]
        if g: todo.append(g)
    else:
        for ks in sorted(by): L = by[ks]; todo += [L] if sum(x[2] for x in L) <= maxs else [[x] for x in L]
    for g in todo:
        ks = g[0][0].rsplit('.', 1)[0]; _, stem, mk = ks.split('.')
        if GR: mod = 'RTKC.%s.%s%04d' % (ns, opt['PRE'], ng); ng += 1
        else: mod = 'RTKC.%s.%s.%s' % (ns, stem, mk) + ('' if len(g) == len(by[ks]) else 'c' + g[0][0].rsplit('.', 1)[1])
        srcs = sorted({'FLW494.' + x[0].rsplit('.', 1)[0] for x in g}); o = []; ax = []; cl = set()
        for j, (nm, cls, K, P, tx, cnt, (X, kr, km, kc), row) in enumerate(g):
            i = str(j) if GR else nm.rsplit('.', 1)[1]; c = 'FLW494.' + nm.rsplit('.', 1)[0] + '.c' + nm.rsplit('.', 1)[1]; p = '.two' if cls == '1' else '.three'; assert X == ('HDP1.Ch.m1k0.ch' if cls == '1' else 'HDP1.Ch.m3k0.ch'), (nm, X, cls); lok = km + '_lok'; ce = CE[nm]
            if ROW: C, Lz, B = ce, '([] : List KL2.DB)', '[]'
            else: cl.add(ce); C, Lz, B = 'WDL1.F.CB.c%s.C' % ce, 'KL2.fold%s' % cls, 'A2FB1.PF.boxesC%s' % cls
            (oS, jS, FS), (oN, jN, FN) = side(tx[0], i, 'S', X, c, C, Lz, nmax), side(tx[1], i, 'N', X, c, C, Lz, nmax)
            o += ['/-! certificate %s: %s; estimate %.0f s -/' % (nm, ' '.join('%s %d' % x for x in sorted(cnt.items())), K),
                  'noncomputable def p%s : List KL2.CP := [%s]' % (i, ',\n  '.join('⟨[%s], [%s], %d, %d⟩' % (', '.join(map(I, a)), ', '.join(map(I, b)), r, q) for a, b, r, q in P)), *oS, *oN,
                  'theorem a%s : polP %s %s %s %s_pc %s_h %s_rR %s_rI %s_X p%s = true := by decide +kernel' % (i, kr, km, kc, c, c, c, c, c, i),
                  'theorem s%s : %s %s true %s_pc %s_h p%s %s %s tS%s loA hiA = true :=\n  show dtB %s tS%s loA hiA = true from %s' % (i, SK, X, c, c, i, C, Lz, i, FS, i, jS),
                  'theorem n%s : %s %s false %s_pc %s_h p%s %s %s tN%s loA hiA = true :=\n  show dtB %s tN%s loA hiA = true from %s' % (i, SK, X, c, c, i, C, Lz, i, FN, i, jN),
                  'theorem kp%s (hEq : GBRest.EdgeClosed GBRest.EqCubesReg) (T : C143L1.LBox) : InKW %s (HDP1.certSet %s %s %s %s %s_pc %s_h %s_rR %s_rI %s_X T (FLW494.Reg0 %s %s)) :=' % (i, p, X, kr, km, kc, c, c, c, c, c, C, B),
                  '  %s hEq %s %s %s %s %s (by decide) rfl rfl a%s (C := %s) (L := %s) s%s n%s T' % (IC, X, kr, km, kc, lok, i, C, Lz, i, i), '']; ax.append('#print axioms %s.kp%s' % (mod, i)); st.append(row + ['OK', '%s.kp%s' % (mod, i), mod])
        hd = ['import %s' % IM] + ['import %s' % x for x in srcs] + ['import MixTMKitsV5'] + (['import WDL1.BoxW'] if ROW else []) + ['import WDL1.F.CB.c%s' % x for x in sorted(cl)] + ['', 'set_option autoImplicit false', 'set_option linter.all false', 'set_option exponentiation.threshold 5000', 'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0', 'set_option Elab.async false', '',
              '/-! # %s (gen_kp_v4.py): blocks of pair certificates and their sign partners in `HDFIN.KW`: end tests on the order-two models of the printed polynomials, both roots on every box. Standard axioms only. -/' % mod, '', 'namespace %s' % mod, '', 'open C14HD (stI)\nopen U0AN U0AN.G F2NG HDP1 RTKC RTHD1 HDFIN MixTMKits5 FLW494', 'open RCLOC.EdgeW (MPos)', '']
        f = os.path.join(outd, mod.replace('.', '/') + '.lean'); os.makedirs(os.path.dirname(f), exist_ok=True); open(f, 'w').write('\n'.join(hd + o + ['end %s' % mod, ''] + ax) + '\n'); jobs.append((mod, sum(x[2] for x in g), len(g)))
    open(stf, 'w').write(''.join('\t'.join(map(str, r)) + '\n' for r in st)); open(jbf, 'w').write(''.join('%s\t%.1f\t%d\n' % j for j in sorted(jobs, key=lambda x: -x[1])))
    print('certificates', len(names), dict(tot), 'modules', len(jobs), 'kernel seconds %.0f' % sum(j[1] for j in jobs), 'largest %.0f' % max([j[1] for j in jobs] or [0]))
if __name__ == '__main__': main()
