#!/usr/bin/env python3
"""gen_mixP_v5.py: gen_mixP_v4.py and pieces of kind H, which stay as hypotheses (not used by the pairs of this folder).
Arguments: STATE TROWS GTSV GNC CERTS MAP CELLS OUT GROUP [NS=..] [ROW=1|0] [SPLIT=420] [BIN=260] PARTS=.. [FOLD=1].
STATE: the pieces of the box of the pair (json); TROWS: certificates of single roots; GTSV, GNC: certificates of the pair and the new certificates they use; CERTS, MAP, CELLS: the certificate of the pair, its chart and kits, its region;
OUT, GROUP: where the texts go and the letters of the group. A pair above SPLIT seconds of kernel time (estimated) is written as a base, heavy modules of about BIN seconds and a last module."""
import os, sys, json, math, collections, multiprocessing, re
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
def loadN():
    import importlib
    nm = ('ruls_kt', 'af_lib_pm0549', 'kt_libN'); sv = {k: sys.modules.pop(k) for k in nm if k in sys.modules}; d = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'ndx'); sys.path.insert(0, d); m = importlib.import_module('kt_libN'); sys.path[:] = [x for x in sys.path if x != d]
    for k in nm: sys.modules.pop(k, None)
    sys.modules.update(sv); m.XM[0] = True; return m
def tleafN(KN, k, sd, b, rA, rB, X, C, Lz, km, cnt, N):          # as tleaf, both roots over EFXN.RMN
    DD, HH, JJ = [], [], []; sg = 'true' if sd == 'S' else 'false'
    DD += ['noncomputable def c%s : List ℤ := %s' % (k, li(b['c'])), 'noncomputable def w%s : List ℤ := %s' % (k, li(b['w'])), 'noncomputable def pc%s : List ℤ := %s' % (k, li(b['pc2'])), 'noncomputable def h%s : List ℤ := %s' % (k, li(b['h2'])), 'noncomputable def lr%s : List ℤ := [%s]' % (k, ', '.join(map(I, b['lre']))), 'noncomputable def li%s : List ℤ := [%s]' % (k, ', '.join(map(I, b['lim'])))]
    for s, r in zip('AB', b['r']): DD.append('noncomputable def c%s%s : List KL2.CP := ' % (s, k) + cpt([(x, y, q, q) for x, y, q in r['cp']]))
    lo, hi = b3(b['lo']), b3(b['hi']); bt = lambda t: 'HCLK.boxT %s %s pc%s h%s c%s w%s %d %s %s %d' % (N[0], N[1], k, k, k, k, b['e'], lo, hi, t); u = '(HCLK.uC %s (HCLK.qT %s c%s w%s %d) %s' % (km, km, k, k, b['e'], N[2])
    HH.append((.1, 'theorem bx%s : RT0A.P384.andB (%s) (RT0A.P384.andB (%s) (%s)) = true := by decide +kernel' % (k, bt(0), bt(1), bt(2)))); HH.append((1.5, 'theorem ln%s : HCLK.lineT %s %s 2) lr%s li%s %s %s %s %d = true := by decide +kernel' % (k, km, u, k, k, P_(b['dr']), P_(b['di']), P_(b['m0']), b['rho'])))
    for s, r in zip('AB', b['r']): HH.append((3., 'theorem r%s%s : HCLK.rootT %s %s) (HCLK.hC %s lr%s li%s %d %s) pc%s h%s %s %s c%s%s = true := by decide +kernel' % (s, k, km, u, km, k, k, b['rho'], 'true' if s == 'A' else 'false', k, k, P_(r['k'][0]), P_(r['k'][1]), s, k)))
    for s, row in (('A', rA), ('B', rB)):
        n = k + s; KN.ARI[:] = ['AZ', 'arZ']; KN.V1BAD[0] = b['pc2'][2] < b['h2'][2]; KN.REL[0] = 2; KN.RU.certs.sw, KN.RU.certs.set = 0, False; sw, t = KN.tree(row.split(), cnt); w_ = 'true' if sw else 'false'; F = '(rwK %s pc%s h%s)' % (X, k, k); T = 'EFXN.tstN (%s).mx1 %s pc%s h%s' % (X, sg, k, k); Zz = 'zvK (%s).mx1 %s pc%s h%s' % (X, sg, k, k); o = []; tx, pf = KN.split(sw, t, 'q' + n, F, 'c%s%s' % (s, k), T, Zz, o, 4.); HH += [(max(.2, t[-1] / max(1, len(o))), y) for y in o]
        JJ.append('noncomputable def t%s : KP EFXN.RMN (Fl × Nat) := %s' % (n, tx)); JJ.append('theorem b%s : EFXN.sideN %s %s pc%s h%s c%s%s %s t%s loA hiA = true :=\n  show kpB %s c%s%s (%s) (%s) loA hiA t%s (idA %s) loA hiA = true from %s' % (n, X, sg, k, k, s, k, w_, n, F, s, k, T, Zz, n, w_, pf)); cnt['price'] += t[-1]
    JJ.append('theorem s%s : HCLK.SO6 %s %s %s %s %s %s %s %s :=\n  HCL5.sok_twoN %s_lok (by decide) rfl (lo := %s) (hi := %s) %s (c := c%s) (w := w%s) (pc2 := pc%s) (h2 := h%s) rfl bx%s ln%s rA%s rB%s b%sA b%sB' % (k, X, sg, N[0], N[1], N[2], C, Lz, ' '.join(I(x) for x in b['lo'] + b['hi']), km, lo, hi, N[3], k, k, k, k, k, k, k, k, k, k)); return DD, HH, JJ
NAME = re.compile(r"^(?:noncomputable def|theorem) (\S+)", re.M); TOK = re.compile(r"(?<![0-9A-Za-z_'.])[A-Za-z_][A-Za-z0-9_']*"); HEX = re.compile(r"0x[0-9a-f]+")
def chunk(it, BIN):          # it: (kind D H J, seconds, text) in order of dependence -> (number of modules, texts of the base, [(seconds, texts)] of the modules, texts of the joins left)
    nm = {}
    for i, y in enumerate(it):
        for x in NAME.findall(y[2]): nm[x] = i
    dep = [{nm[x] for x in TOK.findall(HEX.sub('0', y[2])) if x in nm} - {i} for i, y in enumerate(it)]; w = [y[1] + (.4 if y[0] == 'D' and '0x' in y[2] else 0) for y in it]; tot = sum(w); nb = max(1, math.ceil(tot / BIN)); st = tot / nb
    if nb == 1: return 1, [], [(tot, [y[2] for y in it])], []
    S = [set() for _ in it]; c = 0.; hb = []
    for i, y in enumerate(it): c += w[i]; hb.append(min(nb - 1, int((c - w[i] / 2) / st)))
    for i in range(len(it) - 1, -1, -1):
        if it[i][0] == 'H': S[i].add(hb[i])
        if it[i][0] == 'D' and not S[i]: S[i].add(hb[i])
        if it[i][0] != 'J':
            for j in dep[i]: S[j] |= S[i]
    loc = [None] * len(it); base, bins, fin = [], [[0., []] for _ in range(nb)], []
    for i, y in enumerate(it):
        if y[0] == 'H' and len(S[i]) > 1: raise AssertionError('a test used by a test of another module')
        if y[0] != 'J': l = next(iter(S[i])) if len(S[i]) == 1 else -1
        else: q = {loc[j] for j in dep[i]} - {-1}; l = next(iter(q)) if len(q) == 1 else -2
        loc[i] = l
        if l == -1: base.append(y[2])
        elif l == -2: fin.append(y[2])
        else: bins[l][0] += w[i]; bins[l][1].append(y[2])
    return nb, base, [b for b in bins if b[1]], fin
GL = {}
def gwork(a):          # one h' tree of a certificate, in a process of the pool
    nm, sd, x, X, C, Lz, co, k, sid = a; g = ('%s@%d' % (nm, x['id']), sd)
    ncs = {}
    for j, ps in GL['NC'].get(g, {}).items():
        with open(GL['GNF'][j], 'rb') as fh:
            for p in ps: fh.seek(p); f = fh.readline().decode().rstrip('\n').split('\t'); assert (f[0] if '@' in f[0] else f[0] + '@0', f[1]) == g, 'index'; ncs[(f[1], int(f[2]))] = tuple(f[3:5])
    try:
        q = (Z.SideM if GL['GMF'][GL['GR'][g][2]] else Z.Side)(sid, sd, X, C, Lz, ncs, 20.); t = q.parse(GL['GR'][g][1].split(), x['lo'], x['hi']); e = q.emit(t, co, x['lo'], x['hi'])
    except (K.Bad, K.RU.Unread, Z.RU.Unread, AssertionError, KeyError) as e: return ('ERR', '%s %s box %s' % (type(e).__name__, str(e)[:120], k))
    return (chunk([tuple(y[:3]) for y in q.defs] + [('J', .02, 'theorem g%s : %s :=\n  %s' % (k, q.so(co, x['lo'], x['hi']), e))], GL['BIN']), q.sec, dict(q.cnt), GL['GMF'][GL['GR'][g][2]])
def main():
    stf, trows, gtsv, gnc, certs, mp, cells, outd, pre = sys.argv[1:10]; opt = dict(x.split('=', 1) for x in sys.argv[10:]); ns = opt.get('NS', 'HCMX'); ROW = opt.get('ROW', '1') == '1'; SPLIT, BIN = float(opt.get('SPLIT', 420)), float(opt.get('BIN', 260)); S = json.load(open(stf)); want = set(open(opt['ONLY']).read().split()) if 'ONLY' in opt else None
    PT = json.load(open(opt['PARTS'])); okp = lambda n: n in S and all(x['st'] == 'ok' for sd in 'SN' for x in S[n][sd]); ONL = lambda d: [i for i in range(len(d['parts'])) if 'only' not in d or i in d['only']]; PT = {n: d for n, d in PT.items() if (want is None or n in want) and all(okp('%s~%d' % (n, i)) for i in ONL(d))}; S = {'%s~%d' % (n, i): S['%s~%d' % (n, i)] for n, d in PT.items() for i in ONL(d)}; TN = {'%s#%s%d%s' % (n, sd, x['id'], s) for n, d in S.items() for sd in 'SN' for x in d[sd] if x['k'] == 'T' for s in 'AB'}; GN = {('%s@%d' % (n, x['id']), sd) for n, d in S.items() for sd in 'SN' for x in d[sd] if x['k'] == 'G'}; TR, GR, NC = {}, {}, collections.defaultdict(dict)
    for fn in trows.split(','):
        for ln in open(fn) if os.path.exists(fn) else []:
            w = ln.rstrip('\n').split('\t')
            if w[4] == 'closed' and w[0] in TN and (w[0] not in TR or float(w[5][2:]) < TR[w[0]][0]): TR[w[0]] = (float(w[5][2:]), w[-1])
    GMF = [fn.endswith('.gm.tsv') for fn in gtsv.split(',')]          # trees of the full end test (kzlib3.SideM, HCLR.MV1)
    for j, fn in enumerate(gtsv.split(',')):
        for ln in open(fn) if os.path.exists(fn) else []:
            w = ln.rstrip('\n').split('\t'); k = (w[0] if '@' in w[0] else w[0] + '@0', w[2])
            if int(w[4]) > 0 and k in GN: q = next(float(x[2:]) for x in w[:-1] if x.startswith('K=')); (k not in GR or q < GR[k][0]) and GR.__setitem__(k, (q, w[-1], j))
    GNF = gnc.split(',')
    for j, fn in enumerate(GNF):
        for ln in open(fn + '.idx') if os.path.exists(fn + '.idx') else []:
            p, r = ln.rstrip('\n').split(':', 1); f = r.split('\t'); k = (f[0] if '@' in f[0] else f[0] + '@0', f[1])
            if k in GR and GR[k][2] == j: NC[k].setdefault(j, []).append(int(p))
    KT, CE, D = {}, {}, {}
    NR, KN = {}, None
    if 'NROWS' in opt:
        KN = loadN()
        for ln in open(opt['NROWS']):
            w = ln.rstrip('\n').split('\t')
            if w[4] == 'closed' and (w[0] not in NR or float(w[5].split()[1]) < NR[w[0]][0]): NR[w[0]] = (float(w[5].split()[1]), w[-1])
    for ln in open(mp):
        f = ln.rstrip('\n').split('\t'); c = f[7] + '.' + f[8]
        if c in PT: KT[c] = (f[3], f[4], f[5], f[6])
    FOLD = opt.get('FOLD', '0') == '1'; KP_ = 'MixTMKitsW192.' if opt.get('KIT') == 'W192' else ''
    for n in PT: CE[n] = '(WDL1.mkBoxW 0 0 0 0 0 0)'
    if FOLD:
        CE = {}
        for ln in open(cells):
            w = ln.split()
            if w and w[0] in PT: assert len(w) == 7, 'six cell numbers'; CE[w[0]] = '(WDL1.mkBoxW %s)' % ' '.join('(%d)' % int(x) for x in w[1:7])
        assert set(CE) == set(PT), 'a name without a cell'
    GL.update(GMF=GMF, GR=GR, NC=dict(NC), BIN=BIN, GNF=GNF); BMB, JMB = 1e6 * float(opt.get('BMB', 12)), 1e6 * float(opt.get('JMB', 1.5)); PO = multiprocessing.get_context('fork').Pool(int(opt.get('PROC', '8')))
    st, jobs, TOT, ng = [], [], collections.Counter(), 0
    L5 = 'HCLK' if FOLD else 'HCL5'
    def top(lo, hi, ids, f):
        if len(ids) == 1 and (ids[0][0], ids[0][1]) == (lo, hi): return ids[0][2]
        for a in range(3):
            for m in sorted({i[1][a] for i in ids if i[1][a] < hi[a]}, key=lambda m: abs(m - (lo[a] + hi[a]) // 2)):
                l, r = [i for i in ids if i[1][a] <= m], [i for i in ids if i[0][a] >= m]
                if l and r and len(l) + len(r) == len(ids): h1, l2 = list(hi), list(lo); h1[a] = m; l2[a] = m; return '(%s%d %s %s %s)' % (f, a, I(m), top(lo, h1, l, f), top(l2, hi, r, f))
        raise AssertionError('boxes do not cut')
    for nm in sorted(PT):
        d = PT[nm]; cls, pc, h = d['cls'], d['pc'], d['h']; X, kr, km, kc = KT[nm]; c = 'FLW494.' + nm.rsplit('.', 1)[0] + '.c' + nm.rsplit('.', 1)[1] if FOLD else nm; p = '.two' if cls == '1' else '.three'; C, Lz, B = CE[nm], '([] : List HDP1.KL2.DB)', '[]'; mod = '%s.%s%04d' % (ns, pre, ng); ng += 1; cnt = collections.Counter(); UN = []; sec = 8.; tops = {}; PP = {'S': [], 'N': []}; JP = []; HY = []; k4 = tuple(KP_ + x for x in (kr, km, kc)); km_ = KP_ + km
        base = ['theorem vb : N11.vbC %s.Fp = true := by decide +kernel' % X, 'noncomputable def p6 : List KL2.CP := [%s]' % ',\n  '.join('⟨[%s], [%s], %d, %d⟩' % (', '.join(map(I, a)), ', '.join(map(I, b)), ra, rb) for a, ra, b, rb in d['p6'])]
        HG = [(.5, 'theorem l84 : %s.len84 p6 = true := by decide +kernel' % L5), (3., 'theorem a6 : %s.polP6 %s %s %s %s_pc %s_h %s_rR %s_rI %s_X p6 = true := by decide +kernel' % (L5, *k4, c, c, c, c, c))]
        N_ = lambda i: ('pcx%d' % i, 'hx%d' % i, 'px%d' % i, 'l35x%d' % i)
        try:
            GI = PO.imap(gwork, [('%s~%d' % (nm, i), sd, x, X, C, Lz, (N_(i)[0], N_(i)[1], N_(i)[2], 'klx%d' % i, None, (b['pc2'], b['h2'])), '%s%d_%d' % (sd, i, x['id']), '%d_%d' % (i, x['id'])) for i, b in enumerate(d['parts']) if i in ONL(d) for sd in 'SN' for x in S['%s~%d' % (nm, i)][sd] if x['k'] == 'G'], 1)
            for i, b in enumerate(d['parts']):
                if i not in ONL(d): continue
                n0 = '%s~%d' % (nm, i); N = N_(i); lob, hib = b3(b['lo']), b3(b['hi'])
                base += ['noncomputable def %s : List ℤ := %s' % (N[0], li(b['pc2'])), 'noncomputable def %s : List ℤ := %s' % (N[1], li(b['h2'])), 'noncomputable def cx%d : List ℤ := %s' % (i, li(b['c'])), 'noncomputable def wx%d : List ℤ := %s' % (i, li(b['w'])), 'noncomputable def %s : List KL2.CP := %s' % (N[2], cpt([(x, y, rr, ri) for x, y, rr, ri in b['cp']])), 'theorem klx%d : lenN 11 %s = true := by decide +kernel' % (i, N[2]), 'theorem %s : HCLK.len35 %s = true := by decide +kernel' % (N[3], N[2])]
                HG.append((.1, 'theorem bxx%d : %s = true := by decide +kernel' % (i, ('RT0A.P384.andB (HCLK.boxT {0}_pc {0}_h {1} {2} cx{3} wx{3} {4} {5} {6} 0) (RT0A.P384.andB (HCLK.boxT {0}_pc {0}_h {1} {2} cx{3} wx{3} {4} {5} {6} 1) ' + ('(HCLK.boxV {0}_pc {0}_h {1} {2} cx{3} wx{3} {4} {6}))' if b.get('v') else '(HCLK.boxT {0}_pc {0}_h {1} {2} cx{3} wx{3} {4} {5} {6} 2))')).format(c, N[0], N[1], i, b['e'], lob, hib)))); HG.append((float(opt.get('SUBS', 6)), 'theorem sbx%d : %s.subB %s cx%d wx%d %d p6 %s = true := by decide +kernel' % (i, L5, km_, i, i, b['e'], N[2]))); sec += 6.
                for sd in 'SN':
                    lf = []; sg = 'true' if sd == 'S' else 'false'; hh_ = False
                    for x in S[n0][sd]:
                        k = '%s%d_%d' % (sd, i, x['id'])
                        if x['k'] == 'T': n = '%s#%s%d' % (n0, sd, x['id']); p0_ = cnt['price']; a, bb, j = tleaf(k, sd, x['t'], TR[n + 'A'][1], TR[n + 'B'][1], X, c, C, Lz, km, cnt, N); f_ = min(1., (cnt['price'] - p0_ + 8.) / max(.1, sum(y[0] for y in bb))); u = chunk([('D', .5, y) for y in a] + [('H', y[0] * f_, y[1]) for y in bb] + [('J', .05, y) for y in j], BIN); UN.append((OT, u)); sec += sum(z[0] for z in u[2]); lf.append((x['lo'], x['hi'], 's' + k)); cnt['T'] += 1
                        elif x['k'] == 'H': HY.append('  h%s : HCLK.SO6 %s %s %s %s %s %s %s %s' % (k, X, sg, N[0], N[1], N[2], C, Lz, ' '.join(I(v) for v in x['lo'] + x['hi']))); lf.append((x['lo'], x['hi'], 'H.h' + k)); cnt['H'] += 1; hh_ = True
                        elif x['k'] == 'N': n = '%s#%s%d' % (n0, sd, x['id']); a, bb, j = tleafN(KN, k, sd, x['t'], NR[n + 'A'][1], NR[n + 'B'][1], X, C, Lz, km, cnt, N); u = chunk([('D', .5, y) for y in a] + [('H', y[0], y[1]) for y in bb] + [('J', .05, y) for y in j], 1e9); UN.append((OT, u)); sec += sum(z[0] for z in u[2]); lf.append((x['lo'], x['hi'], 's' + k)); cnt['N'] += 1
                        else:
                            g = next(GI)
                            if g[0] == 'ERR': raise K.Bad(g[1])
                            UN.append((OG, g[0])); sec += sum(z[0] for z in g[0][2]); cnt.update(g[2]); lf.append((x['lo'], x['hi'], 'g' + k)); cnt['G'] += 1; cnt['M'] += g[3]
                    JP.append('theorem u%s%d%s : %s.SO66 %s %s %s_pc %s_h p6 %s %s %s :=\n  %s.sok6_sub%s (lo := %s) (hi := %s) %s_lok (by decide) rfl l84 (c := cx%d) (w := wx%d) (pc2 := %s) (h2 := %s) (cps := %s) rfl bxx%d sbx%d %s' % (sd, i, ' (H : HY)' if hh_ else '', L5, X, sg, c, c, C, Lz, ' '.join(I(x) for x in b['lo'] + b['hi']), L5, 'V' if b.get('v') else '', lob, hib, km_, i, i, N[0], N[1], N[2], i, i, top([-SC] * 3, [SC] * 3, lf, 'HCLK.sok_c'))); PP[sd].append((b['lo'], b['hi'], 'u%s%d' % (sd, i) if not hh_ else '(u%s%d H)' % (sd, i)))
            tops = {sd: top([-SC] * 3, [SC] * 3, PP[sd], L5 + '.sok6_c') for sd in 'SN'} if 'only' not in d else {}
        except (K.Bad, K.RU.Unread, Z.RU.Unread, AssertionError, KeyError) as e: st.append((nm, 'UNREAD %s %s' % (type(e).__name__, str(e)[:150]))); TOT['unread'] += 1; continue
        TOT.update({a: b for a, b in cnt.items() if a != 'price'}); TOT['parts'] += len(ONL(d))
        doc = '/-! certificate %s: %d parts of the box with polynomials of their own, mixed trees: %s; estimate %.0f s -/' % (nm, len(d['parts']), ' '.join('%s %d' % x for x in sorted(cnt.items()) if x[0] != 'price'), sec); sec += 3.5
        RG = ('(T : C143L1.LBox)', 'T (FLW494.Reg0 %s %s)' % (C, B), 'T') if FOLD else ('(T : C143L1.LBox) (Rg : ℝ → ℝ → ℝ → Prop)', 'T Rg', 'T Rg')
        FUL = ' '.join([I(-SC)] * 3 + [I(SC)] * 3); PA = 'only' in d; AX = [mod + '.kp0'] if not PA else ['%s.u%s%d' % (mod, sd, i) for i in ONL(d) for sd in 'SN']; JN = 'PARTIAL:' + nm if PA else 'CONDITIONAL:' + nm if HY else nm; base += ['/-- the boxes at the special point, left open here -/\nstructure HY : Prop where\n' + '\n'.join(HY)] if HY else []; AX = [mod + '.kpc'] if HY else AX; hv, ha = (' (H : HY)', ' H') if HY else ('', ''); TP = [] if PA else ['theorem t%s%s : %s.SO66 %s %s %s_pc %s_h p6 %s %s %s :=\n  %s' % (sd, hv, L5, X, 'true' if sd == 'S' else 'false', c, c, C, Lz, FUL, tops[sd]) for sd in 'SN']
        last = JP + TP + ([] if PA else ['theorem %s (hEq'.replace('%s', 'kpc (H : HY)' if HY else 'kp0') + ' : GBRest.EdgeClosed GBRest.EqCubesReg) %s : InKW %s (HDP1.certSet %s %s %s %s %s_pc %s_h %s_rR %s_rI %s_X %s) :=\n  %s.inKW_sok6 hEq %s %s %s %s %s_lok (by decide) rfl rfl a6 (C := %s) (L := %s) %s %s %s' % (RG[0], p, X, *k4, c, c, c, c, c, RG[1], L5, X, *k4, km_, C, Lz, 'tS' if not HY else '(tS H)', 'tN' if not HY else '(tN H)', RG[2])])
        imp = [('import HCLK.CornV1' if any(b.get('v') for b in d['parts']) else 'import HCLK.SixV1') if FOLD else 'import HCL5.FiveV1'] + (['import HCLK.MV1'] if cnt['M'] else []) + (['import HCL5.TwoN'] if cnt['N'] else []) + ['import F2NG.ObjZ1', 'import ' + ('FLW494.' if FOLD else '') + nm.rsplit('.', 1)[0], 'import MixTMKitsV5', 'import WDL1.BoxW']
        def put(m, im, secs, ax=None):
            hd = im + ['', 'set_option autoImplicit false', 'set_option linter.all false', 'set_option exponentiation.threshold 5000', 'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0', 'set_option Elab.async false', '', '/-! # %s (hfarCL2, input 3, hD, open pairs; gen_mixP_v2.py): the blocks of the pair certificate %s and their sign partners in `HDFIN.KW`. Standard axioms only. -/' % (m, nm), '', 'namespace %s' % mod, '']; bd = []
            for op, tx in secs:
                if tx: bd += ['section', op, ''] + tx + ['', 'end', '']
            f = os.path.join(outd, m.replace('.', '/') + '.lean'); os.makedirs(os.path.dirname(f), exist_ok=True); open(f, 'w').write(('\n'.join(hd + bd + ['end %s' % mod, ''] + (['#print axioms %s' % x for x in ax] if ax else [])) + '\n').replace('HCLK', 'HCLK' if FOLD else 'HCLR'))
        if HG: UN.append((OG, (1, [], [(sum(y[0] for y in HG), [y[1] for y in HG])], [])))
        if sec <= SPLIT: put(mod, imp, [(OG, [doc] + base)] + [(op, z_) for op, u in UN for z_ in [u[1]] + [z[1] for z in u[2]] + [u[3]] if z_] + [(OT, last)], AX); jobs.append((mod, sec, JN, 1, '-'))
        else:
            B0 = mod + 'b'; put(B0, imp, [(OG, [doc] + base)]); jobs.append((B0, 5, JN, 0, '-')); need, sm, bs, bw, fs = [], [], [], 0, []; cn = collections.Counter()
            def flush_s():
                if sm: m = '%sg%04d' % (mod, cn['g']); cn['g'] += 1; put(m, ['import ' + B0], [(op, z[1]) for op, z in sm]); jobs.append((m, sum(z[0] for op, z in sm), JN, 1, B0)); need.append(m); sm.clear()
            def flush_b():          # bases of several dear trees in one module, then the parts that import it
                nonlocal bw
                if not bs: return
                dn = B0
                if bw: dn = '%se%04d' % (mod, cn['e']); cn['e'] += 1; put(dn, ['import ' + B0], [(op, u[1]) for op, u in bs]); jobs.append((dn, 5 + bw / 8e4, JN, 0, B0))
                for op, u in bs:
                    pr = []
                    for z in u[2]: m = '%sh%04d' % (mod, cn['h']); cn['h'] += 1; put(m, ['import ' + dn], [(op, z[1])]); jobs.append((m, z[0], JN, 1, dn)); pr.append(m)
                    if u[3]: fs.append((op, u[3], pr))
                    else: need.extend(pr)
                bs.clear(); bw = 0
            for op, u in UN:
                if u[0] == 1:
                    if sm and sum(z[0] for _, z in sm) + u[2][0][0] > 1.15 * BIN: flush_s()
                    sm.append((op, u[2][0]))
                else: bs.append((op, u)); bw += sum(map(len, u[1])); bw > BMB and flush_b()
            flush_s(); flush_b(); cur, cw = [], 0
            def flush_f():
                nonlocal cw
                if cur: m = '%sj%04d' % (mod, cn['j']); cn['j'] += 1; q = [p for _, _, pr in cur for p in pr]; put(m, ['import ' + p for p in q], [(op, tx) for op, tx, _ in cur]); jobs.append((m, 5 + cw / 3e4, JN, 2, ','.join(q))); need.append(m); cur.clear(); cw = 0
            for f_ in fs: cur.append(f_); cw += sum(map(len, f_[1])); cw > JMB and flush_f()
            flush_f(); put(mod, ['import ' + m for m in need], [(OT, last)], AX); jobs.append((mod, 6, JN, 2, ','.join(need)))
        st.append((nm, 'OK', mod + ('.kp0' if not PA else ''), '%.0f' % sec))
    open(outd + '/%s.jobs' % pre, 'w').write(''.join('%s\t%.0f\t%s\t%d\t%s\n' % j for j in sorted(jobs, key=lambda x: (x[3], -x[1])))); open(outd + '/%s.status' % pre, 'w').write(''.join('\t'.join(x) + '\n' for x in st)); print('certificates', len(PT), 'modules', len(jobs), 'seconds %.0f' % sum(j[1] for j in jobs), dict(TOT)); print('\n'.join('\t'.join(x) for x in st if x[1] != 'OK')[:1500])
main()
