#!/usr/bin/env python3
"""gen_mixF_v4.py: gen_mixF_v3.py with several processes (option PROC=n); the text is the same.
Arguments: STATE TROWS GTSV GNC CERTS MAP CELLS OUT GROUP [NS=..] [ROW=1|0] [SPLIT=420] [BIN=260].
STATE: the pieces of the box of the pair (json); TROWS: certificates of single roots; GTSV, GNC: certificates of the pair and the new certificates they use; CERTS, MAP, CELLS: the certificate of the pair, its chart and kits, its region;
OUT, GROUP: where the texts go and the letters of the group. A pair above SPLIT seconds of kernel time (estimated) is written as a base, heavy modules of about BIN seconds and a last module."""
import os, sys, json, math, collections, multiprocessing
sys.dont_write_bytecode = True; HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); sys.path.insert(0, HERE + '/nd')
import kzlib3 as Z
import kt_libG as K
SC = 1 << 80; I = Z.I; b3 = lambda v: '(HCLK.b3 %s %s %s)' % tuple(I(x) for x in v); li = lambda x: '[%s]' % ', '.join(map(str, x)); P_ = lambda n: '(%d)' % n
OG = 'open C14HD (stI)\nopen U0AN U0AN.G F2NG HDP1 RTKC RTHD1 HDFIN MixTMKits5 FLW494 HCLK HA1.GK HA1.GK.TM2 RT0A.P384\nopen RCLOC.EdgeW (MPos)'
OT = 'open C14HD (stI TD NT2 i3)\nopen VCHD (BRec3)\nopen U0AN U0AN.G F2NG HDP1 RTKC RTHD1 HDFIN MixTMKits5 FLW494 Q2AF E1L2KT\nopen RCLOC.EdgeW (MPos)'
cpt = lambda cp: '[%s]' % ',\n  '.join('⟨[%s], [%s], %d, %d⟩' % (', '.join(map(I, a)), ', '.join(map(I, b)), r, q) for a, b, r, q in cp)
def tleaf(k, sd, b, rA, rB, X, c, C, Lz, km, cnt):          # one T box: definitions, heavy theorems, joins; k = side + number
    DD, HH, JJ = [], [], []; sg = 'true' if sd == 'S' else 'false'
    DD += ['noncomputable def c%s : List ℤ := %s' % (k, li(b['c'])), 'noncomputable def w%s : List ℤ := %s' % (k, li(b['w'])), 'noncomputable def pc%s : List ℤ := %s' % (k, li(b['pc2'])), 'noncomputable def h%s : List ℤ := %s' % (k, li(b['h2'])), 'noncomputable def lr%s : List ℤ := [%s]' % (k, ', '.join(map(I, b['lre']))), 'noncomputable def li%s : List ℤ := [%s]' % (k, ', '.join(map(I, b['lim'])))]
    for s, r in zip('AB', b['r']): DD.append('noncomputable def c%s%s : List KL2.CP := ' % (s, k) + cpt([(x, y, q, q) for x, y, q in r['cp']]))
    lo, hi = b3(b['lo']), b3(b['hi']); bt = lambda t: 'HCLK.boxT %s_pc %s_h pc%s h%s c%s w%s %d %s %s %d' % (c, c, k, k, k, k, b['e'], lo, hi, t); u = '(HCLK.uC %s (HCLK.qT %s c%s w%s %d) p0' % (km, km, k, k, b['e'])
    HH.append((.1, 'theorem bx%s : RT0A.P384.andB (%s) (RT0A.P384.andB (%s) (%s)) = true := by decide +kernel' % (k, bt(0), bt(1), bt(2)))); HH.append((1.5, 'theorem ln%s : HCLK.lineT %s %s 2) lr%s li%s %s %s %s %d = true := by decide +kernel' % (k, km, u, k, k, P_(b['dr']), P_(b['di']), P_(b['m0']), b['rho'])))
    for s, r in zip('AB', b['r']): HH.append((3., 'theorem r%s%s : HCLK.rootT %s %s) (HCLK.hC %s lr%s li%s %d %s) pc%s h%s %s %s c%s%s = true := by decide +kernel' % (s, k, km, u, km, k, k, b['rho'], 'true' if s == 'A' else 'false', k, k, P_(r['k'][0]), P_(r['k'][1]), s, k)))
    for s, row in (('A', rA), ('B', rB)):
        n = k + s; sw, t = K.tree(row.split(), cnt); w_ = 'true' if sw else 'false'; F = '(rwK %s pc%s h%s)' % (X, k, k); T = 'U0AK.G1.tstM arZ pt5 ptM (%s).mx1 %s pc%s h%s' % (X, sg, k, k); Zz = 'zvK (%s).mx1 %s pc%s h%s' % (X, sg, k, k); o = []; tx, pf = K.split(sw, t, 'q' + n, F, 'c%s%s' % (s, k), T, Zz, o); i = 0
        while i < len(o):
            if o[i].startswith('noncomputable def'): HH.append((12. if o[i].split()[2][len('q' + n)] == 'u' else .5, o[i] + '\n' + o[i + 1])); i += 2
            else: HH.append((.2, o[i])); i += 1
        JJ.append('noncomputable def t%s : KP (U0AK.G1.RM AZ PFl BRec3) (Fl × Nat) := %s' % (n, tx)); JJ.append('theorem b%s : U0AK.G1.sideM arZ pt5 ptM %s %s pc%s h%s c%s%s %s t%s loA hiA = true :=\n  show kpB %s c%s%s (%s) (%s) loA hiA t%s (idA %s) loA hiA = true from %s' % (n, X, sg, k, k, s, k, w_, n, F, s, k, T, Zz, n, w_, pf)); cnt['price'] += t[-1]
    JJ.append('theorem s%s : HCLK.SO6 %s %s %s_pc %s_h p0 %s %s %s :=\n  HCLK.sok_two arZ pt5 ptM %s_lok (by decide) rfl (lo := %s) (hi := %s) l35 (c := c%s) (w := w%s) (pc2 := pc%s) (h2 := h%s) rfl bx%s ln%s rA%s rB%s b%sA b%sB' % (k, X, sg, c, c, C, Lz, ' '.join(I(x) for x in b['lo'] + b['hi']), km, lo, hi, k, k, k, k, k, k, k, k, k, k)); return DD, HH, JJ
GL = {}
def gwork(a):          # one h' tree of a certificate, in a process of the pool
    nm, sd, x, X, C, Lz, c, pc, h = a; k = '%s%d' % (sd, x['id']); g = ('%s@%d' % (nm, x['id']), sd)
    try:
        q = (Z.SideM if GL['GMF'][GL['GR'][g][2]] else Z.Side)(str(x['id']), sd, X, C, Lz, GL['NC'].get(g, {}), 20.); t = q.parse(GL['GR'][g][1].split(), x['lo'], x['hi']); co = (c + '_pc', c + '_h', 'p0', 'kl', None, (pc, h)); e = q.emit(t, co, x['lo'], x['hi'])
    except (K.Bad, K.RU.Unread, Z.RU.Unread, AssertionError, KeyError) as e: return ('ERR', '%s %s box %s' % (type(e).__name__, str(e)[:120], k))
    return ([y[2] for y in q.defs if y[0] == 'D'], [(y[1], y[2]) for y in q.defs if y[0] == 'H'], [y[2] for y in q.defs if y[0] == 'J'] + ['theorem g%s : %s :=\n  %s' % (k, q.so(co, x['lo'], x['hi']), e)], q.sec, dict(q.cnt), GL['GMF'][GL['GR'][g][2]])
def main():
    stf, trows, gtsv, gnc, certs, mp, cells, outd, pre = sys.argv[1:10]; opt = dict(x.split('=', 1) for x in sys.argv[10:]); ns = opt.get('NS', 'HCMX'); ROW = opt.get('ROW', '1') == '1'; SPLIT, BIN = float(opt.get('SPLIT', 420)), float(opt.get('BIN', 260)); S = json.load(open(stf)); want = set(open(opt['ONLY']).read().split()) if 'ONLY' in opt else None
    S = {n: d for n, d in S.items() if (want is None or n in want) and all(x['st'] == 'ok' for sd in 'SN' for x in d[sd])}; TN = {'%s#%s%d%s' % (n, sd, x['id'], s) for n, d in S.items() for sd in 'SN' for x in d[sd] if x['k'] == 'T' for s in 'AB'}; GN = {('%s@%d' % (n, x['id']), sd) for n, d in S.items() for sd in 'SN' for x in d[sd] if x['k'] == 'G'}; TR, GR, NC = {}, {}, collections.defaultdict(dict)
    for fn in trows.split(','):
        for ln in open(fn) if os.path.exists(fn) else []:
            w = ln.rstrip('\n').split('\t')
            if w[4] == 'closed' and w[0] in TN and (w[0] not in TR or float(w[5][2:]) < TR[w[0]][0]): TR[w[0]] = (float(w[5][2:]), w[-1])
    GMF = [fn.endswith('.gm.tsv') for fn in gtsv.split(',')]          # trees of the full end test (kzlib3.SideM, HCLR.MV1)
    for j, fn in enumerate(gtsv.split(',')):
        for ln in open(fn) if os.path.exists(fn) else []:
            w = ln.rstrip('\n').split('\t'); k = (w[0] if '@' in w[0] else w[0] + '@0', w[2])
            if int(w[4]) > 0 and k in GN: q = next(float(x[2:]) for x in w[:-1] if x.startswith('K=')); (k not in GR or q < GR[k][0]) and GR.__setitem__(k, (q, w[-1], j))
    for j, fn in enumerate(gnc.split(',')):
        for ln in open(fn) if os.path.exists(fn) else []:
            f = ln.rstrip('\n').split('\t'); k = (f[0] if '@' in f[0] else f[0] + '@0', f[1])
            if k in GR and GR[k][2] == j: NC[k][(f[1], int(f[2]))] = tuple(f[3:5])
    KT, CE, D = {}, {}, {}
    for ln in open(mp):
        f = ln.rstrip('\n').split('\t'); c = f[7] + '.' + f[8]
        if c in S: KT[c] = (f[3], f[4], f[5], f[6])
    for ln in open(cells):
        break
    for n in S: CE[n] = '(WDL1.mkBoxW 0 0 0 0 0 0)'
    for ln in open(certs):
        nm = ln.split(' ', 1)[0]
        if nm in S and nm not in D: w = ln.split(); p = [int(x) for x in w[18:]]; D[nm] = (w[2], [int(x) for x in w[6:9]], [int(x) for x in w[9:12]], [(p[72 * a:72 * a + 35], p[72 * a + 35:72 * a + 70], p[72 * a + 70], p[72 * a + 71]) for a in range(11)])
    GL.update(GMF=GMF, GR=GR, NC=dict(NC)); PO = multiprocessing.get_context('fork').Pool(int(opt.get('PROC', '8')))
    st, jobs, TOT, ng = [], [], collections.Counter(), 0
    for nm in sorted(S):
        cls, pc, h, P0 = D[nm]; X, kr, km, kc = KT[nm]; c = nm; p = '.two' if cls == '1' else '.three'; C, Lz, B = (CE[nm], '([] : List HDP1.KL2.DB)', '[]') if ROW else ('WDL1.F.CB.c%s.C' % CE[nm], 'HDP1.KL2.fold%s' % cls, 'A2FB1.PF.boxesC%s' % cls); mod = '%s.%s%04d' % (ns, pre, ng); ng += 1; cnt = collections.Counter(); DT, HT, JT, DG, HG, JG = [], [], [], [], [], []; sec = 6.; tops = {}
        try:
            GI = PO.imap(gwork, [(nm, sd, x, X, C, Lz, c, pc, h) for sd in 'SN' for x in S[nm][sd] if x['k'] == 'G'], 1)
            for sd in 'SN':
                lf = []
                for x in S[nm][sd]:
                    k = '%s%d' % (sd, x['id'])
                    if x['k'] == 'D': HG.append((.6, 'theorem d%s : HCLK.SO6 %s %s %s_pc %s_h p0 %s %s %s :=\n  HCLK.sok_ds (lo := %s) (hi := %s) 1 %s %s ⟨%s⟩ (by decide +kernel) (by decide +kernel)' % (k, X, 'true' if sd == 'S' else 'false', c, c, C, Lz, ' '.join(I(v) for v in x['lo'] + x['hi']), b3(x['lo']), b3(x['hi']), P_(x['xy'][0]), P_(x['xy'][1]), ', '.join('%d' % v for v in x['B'])))); sec += .6; lf.append((x['lo'], x['hi'], 'd' + k)); cnt['D'] += 1
                    elif x['k'] == 'T': n = '%s#%s%d' % (nm, sd, x['id']); a, b, j = tleaf(k, sd, x['t'], TR[n + 'A'][1], TR[n + 'B'][1], X, c, C, Lz, km, cnt); DT += a; HT += b; JT += j; lf.append((x['lo'], x['hi'], 's' + k)); cnt['T'] += 1
                    else:
                        g = next(GI)
                        if g[0] == 'ERR': raise K.Bad(g[1])
                        DG += g[0]; HG += g[1]; JG += g[2]; sec += g[3]; cnt.update(g[4]); lf.append((x['lo'], x['hi'], 'g' + k)); cnt['G'] += 1; cnt['M'] += g[5]
                def top(lo, hi, ids):
                    if len(ids) == 1 and (ids[0][0], ids[0][1]) == (lo, hi): return ids[0][2]
                    for a in range(3):
                        m = (lo[a] + hi[a]) // 2; l, r = [i for i in ids if i[1][a] <= m], [i for i in ids if i[0][a] >= m]
                        if l and r and len(l) + len(r) == len(ids): h1, l2 = list(hi), list(lo); h1[a] = m; l2[a] = m; return '(HCLK.sok_c%d %s %s %s)' % (a, I(m), top(lo, h1, l), top(l2, hi, r))
                    raise AssertionError('boxes do not cut')
                tops[sd] = top([-SC] * 3, [SC] * 3, lf)
        except (K.Bad, K.RU.Unread, Z.RU.Unread, AssertionError, KeyError) as e: st.append((nm, 'UNREAD %s %s' % (type(e).__name__, str(e)[:150]))); TOT['unread'] += 1; continue
        sT = min(sum(y[0] for y in HT), cnt['price'] + 8 * cnt['T']); sec += sT; TOT.update({a: b for a, b in cnt.items() if a != 'price'})
        doc = '/-! certificate %s: mixed trees: %s; estimate %.0f s -/' % (nm, ' '.join('%s %d' % x for x in sorted(cnt.items()) if x[0] != 'price'), sec)
        base = ['theorem vb : N11.vbC %s.Fp = true := by decide +kernel' % X, 'noncomputable def p0 : List KL2.CP := ' + cpt(P0), 'theorem kl : lenN 11 p0 = true := by decide +kernel', 'theorem l35 : HCLK.len35 p0 = true := by decide +kernel']
        last = ['theorem a0 : polP %s %s %s %s_pc %s_h %s_rR %s_rI %s_X p0 = true := by decide +kernel' % (kr, km, kc, c, c, c, c, c), 'theorem kp0 (hEq : GBRest.EdgeClosed GBRest.EqCubesReg) (T : C143L1.LBox) (Rg : ℝ → ℝ → ℝ → Prop) : InKW %s (HDP1.certSet %s %s %s %s %s_pc %s_h %s_rR %s_rI %s_X T Rg) :=\n  HCLK.inKW_sok hEq %s %s %s %s %s_lok (by decide) rfl rfl a0 (C := %s) (L := %s) %s %s T Rg' % (p, X, kr, km, kc, c, c, c, c, c, X, kr, km, kc, km, C, Lz, tops['S'], tops['N'])]
        imp = ['import HCLK.TwoV2'] + (['import HCLK.DsV1'] if cnt['D'] else []) + (['import HCLK.MV1'] if cnt['M'] else []) + ['import F2NG.ObjZ1', 'import ' + nm.rsplit('.', 1)[0], 'import MixTMKitsV5'] + (['import WDL1.BoxW'] if ROW else ['import WDL1.F.CB.c%s' % CE[nm]])
        def put(m, im, secs, ax=None):
            hd = im + ['', 'set_option autoImplicit false', 'set_option linter.all false', 'set_option exponentiation.threshold 5000', 'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0', 'set_option Elab.async false', '', '/-! # %s (hfarCL2, input 3, hD, open pairs; gen_mixF_v1.py): the blocks of the pair certificate %s and their sign partners in `HDFIN.KW`. Standard axioms only. -/' % (m, nm), '', 'namespace %s' % mod, '']; bd = []
            for op, tx in secs:
                if tx: bd += ['section', op, ''] + tx + ['', 'end', '']
            f = os.path.join(outd, m.replace('.', '/') + '.lean'); os.makedirs(os.path.dirname(f), exist_ok=True); open(f, 'w').write(('\n'.join(hd + bd + ['end %s' % mod, ''] + (['#print axioms %s' % x for x in ax] if ax else [])) + '\n').replace('HCLK', 'HCLR'))
        if sec <= SPLIT: put(mod, imp, [(OG, [doc] + base + DG + [y[1] for y in HG] + JG), (OT, DT + [y[1] for y in HT] + JT + last)], [mod + '.kp0']); jobs.append((mod, sec, nm, 1, '-'))
        else:
            put(mod + 'b', imp, [(OG, [doc] + base + DG), (OT, DT)]); jobs.append((mod + 'b', 5, nm, 0, '-')); hs = []
            for tag, HH, op, tot in (('g', HG, OG, sum(y[0] for y in HG)), ('h', HT, OT, sT)):
                if not HH: continue
                raw = sum(y[0] for y in HH); nb = max(1, math.ceil(tot / BIN)); bins = [[0., []] for _ in range(nb)]
                for y in sorted(HH, key=lambda y: -y[0]): z = min(bins, key=lambda z: z[0]); z[0] += y[0]; z[1].append(y[1])
                for n, (w, tx) in enumerate(bins): m = '%s%s%02d' % (mod, tag, n); put(m, ['import %sb' % mod], [(op, tx)]); jobs.append((m, w * tot / raw, nm, 1, mod + 'b')); hs.append(m)
            put(mod, ['import ' + m for m in hs], [(OG, JG), (OT, JT + last)], [mod + '.kp0']); jobs.append((mod, 6, nm, 2, ','.join(hs)))
        st.append((nm, 'OK', mod + '.kp0', '%.0f' % sec))
    open(outd + '/%s.jobs' % pre, 'w').write(''.join('%s\t%.0f\t%s\t%d\t%s\n' % j for j in sorted(jobs, key=lambda x: (x[3], -x[1])))); open(outd + '/%s.status' % pre, 'w').write(''.join('\t'.join(x) + '\n' for x in st)); print('certificates', len(S), 'modules', len(jobs), 'seconds %.0f' % sum(j[1] for j in jobs), dict(TOT)); print('\n'.join('\t'.join(x) for x in st if x[1] != 'OK')[:1500])
main()
