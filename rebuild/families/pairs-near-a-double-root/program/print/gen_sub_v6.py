#!/usr/bin/env python3
"""gen_sub_v6.py: gen_sub_v5.py; a pair whose definitions are longer than LIMDEF characters is written in families, each with a base, heavy modules and a join.
Arguments: PARTS STATE TROWS GTSV GNC CERTS MAP CELLS OUT GROUP [NS=..] [ROW=1|0] [SPLIT=420] [BIN=260] [LIMDEF=30000000].
STATE: the pieces of the box of the pair (json); TROWS: certificates of single roots; GTSV, GNC: certificates of the pair and the new certificates they use; CERTS, MAP, CELLS: the certificate of the pair, its chart and kits, its region;
OUT, GROUP: where the texts go and the letters of the group. A pair above SPLIT seconds of kernel time (estimated) is written as a base, heavy modules of about BIN seconds and a last module."""
import os, sys, json, math, collections
sys.dont_write_bytecode = True; HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); sys.path.insert(0, HERE + '/nd')
import kzlib3 as Z
import kt_libG as K
SC = 1 << 80; I = Z.I; b3 = lambda v: '(HCLK.b3 %s %s %s)' % tuple(I(x) for x in v); li = lambda x: '[%s]' % ', '.join(map(str, x)); P_ = lambda n: '(%d)' % n
OG = 'open C14HD (stI)\nopen U0AN U0AN.G F2NG HDP1 RTKC RTHD1 HDFIN MixTMKits5 FLW494 HCLK HA1.GK HA1.GK.TM2 RT0A.P384\nopen RCLOC.EdgeW (MPos)'
OT = 'open C14HD (stI TD NT2 i3)\nopen VCHD (BRec3)\nopen U0AN U0AN.G F2NG HDP1 RTKC RTHD1 HDFIN MixTMKits5 FLW494 Q2AF E1L2KT\nopen RCLOC.EdgeW (MPos)'
cpt = lambda cp: '[%s]' % ',\n  '.join('⟨[%s], [%s], %d, %d⟩' % (', '.join(map(I, a)), ', '.join(map(I, b)), r, q) for a, b, r, q in cp)
def tleaf(k, sd, b, rA, rB, X, c, C, Lz, km, cnt, N):          # one T box: definitions, heavy theorems, joins; k = side + number
    DD, HH, JJ = [], [], []; sg = 'true' if sd == 'S' else 'false'
    DD += ['noncomputable def c%s : List ℤ := %s' % (k, li(b['c'])), 'noncomputable def w%s : List ℤ := %s' % (k, li(b['w'])), 'noncomputable def pc%s : List ℤ := %s' % (k, li(b['pc2'])), 'noncomputable def h%s : List ℤ := %s' % (k, li(b['h2'])), 'noncomputable def lr%s : List ℤ := [%s]' % (k, ', '.join(map(I, b['lre']))), 'noncomputable def li%s : List ℤ := [%s]' % (k, ', '.join(map(I, b['lim'])))]
    for s, r in zip('AB', b['r']): DD.append('noncomputable def c%s%s : List KL2.CP := ' % (s, k) + cpt([(x, y, q, q) for x, y, q in r['cp']]))
    lo, hi = b3(b['lo']), b3(b['hi']); bt = lambda t: 'HCLK.boxT %s %s pc%s h%s c%s w%s %d %s %s %d' % (N[0], N[1], k, k, k, k, b['e'], lo, hi, t); u = '(HCLK.uC %s (HCLK.qT %s c%s w%s %d) %s' % (km, km, k, k, b['e'], N[2])
    HH.append((.1, 'theorem bx%s : RT0A.P384.andB (%s) (RT0A.P384.andB (%s) (%s)) = true := by decide +kernel' % (k, bt(0), bt(1), bt(2)))); HH.append((1.5, 'theorem ln%s : HCLK.lineT %s %s 2) lr%s li%s %s %s %s %d = true := by decide +kernel' % (k, km, u, k, k, P_(b['dr']), P_(b['di']), P_(b['m0']), b['rho'])))
    for s, r in zip('AB', b['r']): HH.append((3., 'theorem r%s%s : HCLK.rootT %s %s) (HCLK.hC %s lr%s li%s %d %s) pc%s h%s %s %s c%s%s = true := by decide +kernel' % (s, k, km, u, km, k, k, b['rho'], 'true' if s == 'A' else 'false', k, k, P_(r['k'][0]), P_(r['k'][1]), s, k)))
    for s, row in (('A', rA), ('B', rB)):
        n = k + s; sw, t = K.tree(row.split(), cnt); w_ = 'true' if sw else 'false'; F = '(rwK %s pc%s h%s)' % (X, k, k); T = 'U0AK.G1.tstM arZ pt5 ptM (%s).mx1 %s pc%s h%s' % (X, sg, k, k); Zz = 'zvK (%s).mx1 %s pc%s h%s' % (X, sg, k, k); o = []; tx, pf = K.split(sw, t, 'q' + n, F, 'c%s%s' % (s, k), T, Zz, o); i = 0
        while i < len(o):
            if o[i].startswith('noncomputable def'): HH.append((12. if o[i].split()[2][len('q' + n)] == 'u' else .5, o[i] + '\n' + o[i + 1])); i += 2
            else: HH.append((.2, o[i])); i += 1
        JJ.append('noncomputable def t%s : KP (U0AK.G1.RM AZ PFl BRec3) (Fl × Nat) := %s' % (n, tx)); JJ.append('theorem b%s : U0AK.G1.sideM arZ pt5 ptM %s %s pc%s h%s c%s%s %s t%s loA hiA = true :=\n  show kpB %s c%s%s (%s) (%s) loA hiA t%s (idA %s) loA hiA = true from %s' % (n, X, sg, k, k, s, k, w_, n, F, s, k, T, Zz, n, w_, pf)); cnt['price'] += t[-1]
    JJ.append('theorem s%s : HCLK.SO6 %s %s %s %s %s %s %s %s :=\n  HCLK.sok_two arZ pt5 ptM %s_lok (by decide) rfl (lo := %s) (hi := %s) %s (c := c%s) (w := w%s) (pc2 := pc%s) (h2 := h%s) rfl bx%s ln%s rA%s rB%s b%sA b%sB' % (k, X, sg, N[0], N[1], N[2], C, Lz, ' '.join(I(x) for x in b['lo'] + b['hi']), km, lo, hi, N[3], k, k, k, k, k, k, k, k, k, k)); return DD, HH, JJ
def main():
    ptf, stf, trows, gtsv, gnc, certs, mp, cells, outd, pre = sys.argv[1:11]; opt = dict(x.split('=', 1) for x in sys.argv[11:]); ns = opt.get('NS', 'HCSB'); ROW = opt.get('ROW', '1') == '1'; SPLIT, BIN = float(opt.get('SPLIT', 420)), float(opt.get('BIN', 260)); PT = json.load(open(ptf)); S = json.load(open(stf)); want = set(open(opt['ONLY']).read().split()) if 'ONLY' in opt else None
    okp = lambda n: n in S and all(x['st'] == 'ok' for sd in 'SN' for x in S[n][sd]); PT = {n: d for n, d in PT.items() if (want is None or n in want) and all(okp('%s~%d' % (n, i)) for i in range(len(d['parts'])))}; S = {'%s~%d' % (n, i): S['%s~%d' % (n, i)] for n, d in PT.items() for i in range(len(d['parts']))}
    TN = {'%s#%s%d%s' % (n, sd, x['id'], s) for n, d in S.items() for sd in 'SN' for x in d[sd] if x['k'] == 'T' for s in 'AB'}; GN = {('%s@%d' % (n, x['id']), sd) for n, d in S.items() for sd in 'SN' for x in d[sd] if x['k'] == 'G'}; TR, GR, NC = {}, {}, collections.defaultdict(dict)
    nmG = lambda a: a if '@' in a else a + '@0'
    for fn in trows.split(','):
        for ln in open(fn) if os.path.exists(fn) else []:
            w = ln.rstrip('\n').split('\t')
            if w[4] == 'closed' and w[0] in TN and (w[0] not in TR or float(w[5][2:]) < TR[w[0]][0]): TR[w[0]] = (float(w[5][2:]), w[-1])
    GM = [fn.endswith('.gm.tsv') for fn in gtsv.split(',')]          # results of the engine with the full end test
    NOSC = opt.get('NOSCAN', '0') == '1'
    MR = {l.split()[0]: int(l.split()[1]) for l in open(opt['MINR'])} if 'MINR' in opt else {}          # parts that were set back: results of rounds before the given one belong to other boxes with the same number
    old = lambda nm_, j: (nm_.split('@')[0] in MR and (j == 0 or (j - 1) // 3 < MR[nm_.split('@')[0]])) if NOSC else (j > 0 and (j - 1) // 3 < MR.get(nm_.split('@')[0], 0))          # NOSCAN=1: parts cut anew, the first search (file 0) belongs to the old part
    for j, fn in enumerate(gtsv.split(',')):
        for ln in open(fn) if os.path.exists(fn) else []:
            w = ln.rstrip('\n').split('\t'); k = (nmG(w[0]), w[2])
            if int(w[4]) > 0 and k in GN and not old(w[0], j): q = next(float(x[2:]) for x in w[:-1] if x.startswith('K=')); (k not in GR or q < GR[k][0]) and GR.__setitem__(k, (q, w[-1], j))
    for j, fn in enumerate(gnc.split(',')):
        for ln in open(fn) if os.path.exists(fn) else []:
            f = ln.rstrip('\n').split('\t'); k = (nmG(f[0]), f[1])
            if k in GR and GR[k][2] == j: NC[k][(f[1], int(f[2]))] = tuple(f[3:5])
    KT, CE = {}, {}
    for ln in open(mp):
        f = ln.rstrip('\n').split('\t'); c = f[7] + '.' + f[8]
        if c in PT: KT[c] = (f[3], f[4], f[5], f[6])
    for ln in open(cells):
        w = ln.split()
        if w[0] in PT: CE[w[0]] = '(WDL1.mkBoxW %s)' % ' '.join('(%d)' % int(x) for x in w[1:7]) if ROW else Z.KP.CELL[w[1]]
    st, jobs, TOT, ng = [], [], collections.Counter(), int(opt.get('N0', 0)); FULL = ' '.join(I(x) for x in [-SC] * 3 + [SC] * 3)
    def top(lo, hi, ids, f):
        if len(ids) == 1 and (ids[0][0], ids[0][1]) == (lo, hi): return ids[0][2]
        for a in range(3):
            for m in sorted({i[1][a] for i in ids if i[1][a] < hi[a]}, key=lambda m: abs(m - (lo[a] + hi[a]) // 2)):
                l, r = [i for i in ids if i[1][a] <= m], [i for i in ids if i[0][a] >= m]
                if l and r and len(l) + len(r) == len(ids): h1, l2 = list(hi), list(lo); h1[a] = m; l2[a] = m; return '(HCLK.%s%d %s %s %s)' % (f, a, I(m), top(lo, h1, l, f), top(l2, hi, r, f))
        raise AssertionError('boxes do not cut')
    for nm in sorted(PT):
        d = PT[nm]; cls = d['cls']; X, kr, km, kc = KT[nm]; c = 'FLW494.' + nm.rsplit('.', 1)[0] + '.c' + nm.rsplit('.', 1)[1]; p = '.two' if cls == '1' else '.three'; C, Lz, B = (CE[nm], '([] : List HDP1.KL2.DB)', '[]') if ROW else ('WDL1.F.CB.c%s.C' % CE[nm], 'HDP1.KL2.fold%s' % cls, 'A2FB1.PF.boxesC%s' % cls); mod = '%s.%s%04d' % (ns, pre, ng); ng += 1; cnt = collections.Counter(); sec = 8.; PP = {'S': [], 'N': []}
        base = ['theorem vb : N11.vbC %s.Fp = true := by decide +kernel' % X, 'noncomputable def p6 : List KL2.CP := [%s]' % ',\n  '.join('⟨[%s], [%s], %d, %d⟩' % (', '.join(map(I, a)), ', '.join(map(I, b)), ra, rb) for a, ra, b, rb in d['p6'])]; HG0 = [(.5, 'theorem l84 : HCLK.len84 p6 = true := by decide +kernel'), (3., 'theorem a6 : HCLK.polP6 %s %s %s %s_pc %s_h %s_rR %s_rI %s_X p6 = true := by decide +kernel' % (kr, km, kc, c, c, c, c, c))]
        DT, HT, JT, DG, HG, JG, JP = [], [], [], [], list(HG0), [], []; HB, LV = list(HG0), []          # HB: heavy theorems of the common base; LV: one record a box (defs G, heavy G, joins G, defs T, heavy T, joins T)
        try:
            for i, b in enumerate(d['parts']):
                n0 = '%s~%d' % (nm, i); N = ('pcx%d' % i, 'hx%d' % i, 'px%d' % i, 'l35x%d' % i); lob, hib = b3(b['lo']), b3(b['hi'])
                base += ['noncomputable def %s : List ℤ := %s' % (N[0], li(b['pc2'])), 'noncomputable def %s : List ℤ := %s' % (N[1], li(b['h2'])), 'noncomputable def cx%d : List ℤ := %s' % (i, li(b['c'])), 'noncomputable def wx%d : List ℤ := %s' % (i, li(b['w'])), 'noncomputable def %s : List KL2.CP := %s' % (N[2], cpt([(x, y, rr, ri) for x, y, rr, ri in b['cp']])), 'theorem klx%d : lenN 11 %s = true := by decide +kernel' % (i, N[2]), 'theorem %s : HCLK.len35 %s = true := by decide +kernel' % (N[3], N[2])]
                HB.append(None); HG.append((.1, 'theorem bxx%d : %s = true := by decide +kernel' % (i, ('RT0A.P384.andB (HCLK.boxT {0}_pc {0}_h {1} {2} cx{3} wx{3} {4} {5} {6} 0) (RT0A.P384.andB (HCLK.boxT {0}_pc {0}_h {1} {2} cx{3} wx{3} {4} {5} {6} 1) ' + ('(HCLK.boxV {0}_pc {0}_h {1} {2} cx{3} wx{3} {4} {6}))' if b.get('v') else '(HCLK.boxT {0}_pc {0}_h {1} {2} cx{3} wx{3} {4} {5} {6} 2))')).format(c, N[0], N[1], i, b['e'], lob, hib)))); HG.append((float(opt.get('SUBS', 6)), 'theorem sbx%d : HCLK.subB %s cx%d wx%d %d p6 %s = true := by decide +kernel' % (i, km, i, i, b['e'], N[2]))); sec += 6.; HB.pop(); HB += HG[-2:]
                for sd in 'SN':
                    lf = []; sg = 'true' if sd == 'S' else 'false'
                    for x in S[n0][sd]:
                        k = '%s%d_%d' % (sd, i, x['id'])
                        if x['k'] == 'T': n = '%s#%s%d' % (n0, sd, x['id']); a, h_, j = tleaf(k, sd, x['t'], TR[n + 'A'][1], TR[n + 'B'][1], X, c, C, Lz, km, cnt, N); DT += a; HT += h_; JT += j; LV.append(([], [], [], a, h_, j)); lf.append((x['lo'], x['hi'], 's' + k)); cnt['T'] += 1
                        else:
                            g = ('%s@%d' % (n0, x['id']), sd); q = (Z.SideM if GM[GR[g][2]] else Z.Side)('%d_%d' % (i, x['id']), sd, X, C, Lz, NC[g], 20.); t = q.parse(GR[g][1].split(), x['lo'], x['hi']); co = (N[0], N[1], N[2], 'klx%d' % i, None, (b['pc2'], b['h2'])); e = q.emit(t, co, x['lo'], x['hi']); dg_, hg_, jg_ = [y[2] for y in q.defs if y[0] == 'D'], [(y[1], y[2]) for y in q.defs if y[0] == 'H'], [y[2] for y in q.defs if y[0] == 'J'] + ['theorem g%s : %s :=\n  %s' % (k, q.so(co, x['lo'], x['hi']), e)]; DG += dg_; HG += hg_; JG += jg_; LV.append((dg_, hg_, jg_, [], [], [])); sec += q.sec; cnt.update(q.cnt); lf.append((x['lo'], x['hi'], 'g' + k)); cnt['G'] += 1
                    JP.append('theorem u%s%d : HCLK.SO66 %s %s %s_pc %s_h p6 %s %s %s :=\n  HCLK.sok6_sub%s (lo := %s) (hi := %s) %s_lok (by decide) rfl l84 (c := cx%d) (w := wx%d) (pc2 := %s) (h2 := %s) (cps := %s) rfl bxx%d sbx%d %s' % (sd, i, X, sg, c, c, C, Lz, ' '.join(I(x) for x in b['lo'] + b['hi']), 'V' if b.get('v') else '', lob, hib, km, i, i, N[0], N[1], N[2], i, i, top([-SC] * 3, [SC] * 3, lf, 'sok_c'))); PP[sd].append((b['lo'], b['hi'], 'u%s%d' % (sd, i)))
            tops = {sd: top([-SC] * 3, [SC] * 3, PP[sd], 'sok6_c') for sd in 'SN'}
        except (K.Bad, K.RU.Unread, Z.RU.Unread, AssertionError, KeyError) as e: st.append((nm, 'UNREAD %s %s' % (type(e).__name__, str(e)[:150]))); TOT['unread'] += 1; continue
        sT = min(sum(y[0] for y in HT), cnt['price'] + 8 * cnt['T']); sec += sT; TOT.update({a: b for a, b in cnt.items() if a != 'price'}); TOT['parts'] += len(d['parts'])
        doc = '/-! certificate %s: %d parts of the box with polynomials of their own, mixed trees: %s; estimate %.0f s -/' % (nm, len(d['parts']), ' '.join('%s %d' % x for x in sorted(cnt.items()) if x[0] != 'price'), sec)
        last = ['theorem kp0 (hEq : GBRest.EdgeClosed GBRest.EqCubesReg) (T : C143L1.LBox) : InKW %s (HDP1.certSet %s %s %s %s %s_pc %s_h %s_rR %s_rI %s_X T (FLW494.Reg0 %s %s)) :=\n  HCLK.inKW_sok6 hEq %s %s %s %s %s_lok (by decide) rfl rfl a6 (C := %s) (L := %s) %s %s T' % (p, X, kr, km, kc, c, c, c, c, c, C, B, X, kr, km, kc, km, C, Lz, tops['S'], tops['N'])]
        imp = ['import HCLK.CornV1' if any(b.get('v') for b in d['parts']) else 'import HCLK.SixV1', 'import F2NG.ObjZ1', 'import FLW494.' + nm.rsplit('.', 1)[0], 'import MixTMKitsV5'] + (['import WDL1.BoxW'] if ROW else ['import WDL1.F.CB.c%s' % CE[nm]])
        def put(m, im, secs, ax=None):
            hd = im + ['', 'set_option autoImplicit false', 'set_option linter.all false', 'set_option exponentiation.threshold 5000', 'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0', 'set_option Elab.async false', '', '/-! # %s (hfarCL2, input 3, hD, open pairs; gen_sub_v6.py): the blocks of the pair certificate %s and their sign partners in `HDFIN.KW`. Standard axioms only. -/' % (m, nm), '', 'namespace %s' % mod, '']; bd = []
            for op, tx in secs:
                if tx: bd += ['section', op, ''] + tx + ['', 'end', '']
            f = os.path.join(outd, m.replace('.', '/') + '.lean'); os.makedirs(os.path.dirname(f), exist_ok=True); open(f, 'w').write('\n'.join(hd + bd + ['end %s' % mod, ''] + (['#print axioms %s' % x for x in ax] if ax else [])) + '\n')
        if sec <= SPLIT: put(mod, imp, [(OG, [doc] + base + DG + [y[1] for y in HG] + JG), (OT, DT + [y[1] for y in HT] + JT + JP + last)], [mod + '.kp0']); jobs.append((mod, sec, nm, 1, '-'))
        elif sum(map(len, DG)) + sum(map(len, DT)) > float(opt.get('LIMDEF', 3e7)):
            LIM = float(opt.get('LIMDEF', 3e7)); put(mod + 'b', imp, [(OG, [doc] + base)]); jobs.append((mod + 'b', 5, nm, 0, '-')); hs, js, nh = [], [], collections.Counter(); rT = sT / max(1e-9, sum(y[0] for y in HT))
            def heavy(HH, op, tag, dep, f):
                if not HH: return []
                raw = sum(y[0] for y in HH); nb = max(1, math.ceil(raw * f / BIN)); bins = [[0., []] for _ in range(nb)]; o = []
                for y in sorted(HH, key=lambda y: -y[0]): z = min(bins, key=lambda z: z[0]); z[0] += y[0]; z[1].append(y[1])
                for w, tx in bins: m = '%s%s%02d' % (mod, tag, nh[tag]); nh[tag] += 1; put(m, ['import ' + dep], [(op, tx)]); jobs.append((m, w * f, nm, 1, dep)); o.append(m)
                return o
            js += heavy(HB, OG, 'g', mod + 'b', 1.); G_, z_, c_ = [[]], 0, 0.
            for L in LV:
                k_ = sum(map(len, L[0])) + sum(map(len, L[3])); w_ = sum(y[0] for y in L[1]) + rT * sum(y[0] for y in L[4])
                if G_[-1] and (z_ + k_ > LIM or c_ + w_ > 12 * BIN): G_.append([]); z_, c_ = 0, 0.
                G_[-1].append(L); z_ += k_; c_ += w_
            for n, g_ in enumerate(G_):
                mb, mj = '%sb%02d' % (mod, n), '%sj%02d' % (mod, n); cat = lambda t: [y for L in g_ for y in L[t]]; put(mb, ['import %sb' % mod], [(OG, cat(0)), (OT, cat(3))]); jobs.append((mb, 5, nm, 0, mod + 'b')); o = heavy(cat(1), OG, 'g', mb, 1.) + heavy(cat(4), OT, opt.get('HTAG', 'h'), mb, rT)
                put(mj, ['import ' + m for m in (o or [mb])], [(OG, cat(2)), (OT, cat(5))]); jobs.append((mj, 6, nm, 2, ','.join(o or [mb]))); js.append(mj)
            put(mod, ['import ' + m for m in js], [(OT, JP + last)], [mod + '.kp0']); jobs.append((mod, 6, nm, 2, ','.join(js))); TOT['families'] += len(G_)
        else:
            put(mod + 'b', imp, [(OG, [doc] + base + DG), (OT, DT)]); jobs.append((mod + 'b', 5, nm, 0, '-')); hs = []
            for tag, HH, op, tot in (('g', HG, OG, sum(y[0] for y in HG)), (opt.get('HTAG', 'h'), HT, OT, sT)):
                if not HH: continue
                raw = sum(y[0] for y in HH); nb = max(1, math.ceil(tot / BIN)); bins = [[0., []] for _ in range(nb)]
                for y in sorted(HH, key=lambda y: -y[0]): z = min(bins, key=lambda z: z[0]); z[0] += y[0]; z[1].append(y[1])
                for n, (w, tx) in enumerate(bins): m = '%s%s%02d' % (mod, tag, n); put(m, ['import %sb' % mod], [(op, tx)]); jobs.append((m, w * tot / raw, nm, 1, mod + 'b')); hs.append(m)
            put(mod, ['import ' + m for m in hs], [(OG, JG), (OT, JT + JP + last)], [mod + '.kp0']); jobs.append((mod, 6, nm, 2, ','.join(hs)))
        st.append((nm, 'OK', mod + '.kp0', '%.0f' % sec))
    open(outd + '/%s.jobs' % pre, 'w').write(''.join('%s\t%.0f\t%s\t%d\t%s\n' % j for j in sorted(jobs, key=lambda x: (x[3], -x[1])))); open(outd + '/%s.status' % pre, 'w').write(''.join('\t'.join(x) + '\n' for x in st)); print('certificates', len(PT), 'modules', len(jobs), 'seconds %.0f' % sum(j[1] for j in jobs), dict(TOT)); print('\n'.join('\t'.join(x) for x in st if x[1] != 'OK')[:1500])
main()
