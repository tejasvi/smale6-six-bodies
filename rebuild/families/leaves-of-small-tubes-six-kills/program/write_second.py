"""write_second.py CERTIFICATES.jsonl INDEX.tsv ROOT PACKAGE LIST TABLE [LMAX] [CMAX]: the second form of the leaf texts.
As write_first.py, but every node of the halving tree is stated once with its numbers packed into one integer a cube, and one check is made for each inner node and each cell. Search, cells and the statement of the
leaf are the same as in the first form. Environment: HDEG total degree of the root cubes, KT degree of the expansions of the powers, PART cells a part."""
import sys, os, json, time
from fractions import Fraction as Fr
sys.dont_write_bytecode = True
sys.set_int_max_str_digits(0)
import tube_tree as LT, cell_record as QNC



def q(x):
    x = Fr(x)
    return '(%d : ℚ)' % x.numerator if x.denominator == 1 else '((%d : ℚ) / %d)' % (x.numerator, x.denominator)


def lst(l):
    return '[' + ', '.join(str(v) for v in l) + ']'


def cube(re, im):
    ks = list(re) + list(im)
    if not ks:
        return '[]', '[]'
    A = max(k[0] for k in ks); B = max(k[1] for k in ks); C = max(k[2] for k in ks)
    def one(d):
        return '[' + ', '.join('[' + ', '.join(lst([d.get((a, b, c), 0) for c in range(C + 1)]) for b in range(B + 1)) + ']'
                               for a in range(A + 1)) + ']'
    return one(re), one(im)


sys.set_int_max_str_digits(0)
QNC.isq_rec = LT.watch(QNC.isq_rec)
LT.QN.cell = QNC.cell_rec
LT.QN.tcell = lambda c: (QNC.tcc(c), QNC.ssl(c), QNC.ksl(c))
def tdeg(r, im): return max([sum(k) for k in list(r) + list(im)] or [-1])
def shp(d): return [[d - a - b + 1 for b in range(d - a + 1)] for a in range(d + 1)]


def tri(r, im):
    """cube text in triangular shape (total degree)"""
    d = tdeg(r, im); f = lambda x: '[' + ', '.join('[' + ', '.join(lst([x.get((a, b, c), 0) for c in range(n)]) for b, n in enumerate(row)) + ']' for a, row in enumerate(shp(d))) + ']'; return f(r), f(im)
def flat(x, s): return [x.get((a, b, c), 0) for a, row in enumerate(s) for b, n in enumerate(row) for c in range(n)]


def pack(*L):
    """common width and offset, one number per list (HPB1NK.unI)"""
    lo = min([0] + [min(l) for l in L if l]); o = -lo; w = max([1] + [(v + o).bit_length() for l in L for v in l]); return w, o, ['(nat_lit 0x%x)' % sum((v + o) << (w * i) for i, v in enumerate(l)) for l in L]
def cuT(u, s): r, im, E = u; a, b = flat(r, s), flat(im, s); w, o, n = pack(a, b); return '(BKHL.cu %s %d %d %d %s %s %d)' % (str(s), w, o, len(a), n[0], n[1], E)
def crT(c, E, s): a = flat(c, s); w, o, n = pack(a); return '(BKHL.cr %s %d %d %d %s %d)' % (str(s), w, o, len(a), n[0], E)
def ndT(nd, depth): U, W, su, sw = nd['U'], nd['W'], nd['su'], nd['sw']; return 'BKHL.mk ' + ' '.join([cuT(U[j], su[j]) for j in range(4, 10)] + [crT(c, E, sw[i]) for i, (c, E) in enumerate(W)] + [crT({(0, 0, 0): 64 ** depth}, 6 * depth, [[1]])] + [cuT(U[j], su[j]) for j in range(4)])
def hv(nd, t, sg): h = LT.halve_node(nd, t, sg); return dict(h, su=nd['su'], sw=nd['sw'])
PART = int(os.environ.get('PART', '24'))
KT = int(os.environ.get('KT', '3'))


def text(k, C, snd, c, lmax, cmax):
    T = LT.Tube(c, K=KT); root = T.root(); PA = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]; pq = lambda i, j: PA.index((min(i, j), max(i, j))); best = None; stl = None
    for o in os.environ.get('HORD', '2301,0123').split(','):
        sg = [int(x) for x in o]; ix = sg + [4 + pq(sg[i], sg[j]) for i, j in PA]; st1 = {'cells': 0, 'leaves': 0, 'depth': 0, 'H': 0, 'RE': 0, 'IM': 0, 'var': None, 'hist': {}}; out1 = []
        lim = cmax if best is None else min(cmax, 2 * best[1]['leaves'])      # the second order only as long as it can be better
        tr = LT.solve({'W': [root['W'][i] for i in sg], 'U': [root['U'][i] for i in ix], 'R': [root['R'][i] for i in ix]}, [], lmax, [lim], st1, out1); stl = stl or st1
        if tr is not None and (best is None or st1['leaves'] < best[1]['leaves']): best = (tr, st1, out1, o)
    if best is None: return None, stl
    tree, st, out, order = best; st['order'] = order
    N = root['N']; G = T.G; exW = [N] + [[N[l] + G[kk][l] for l in range(3)] for kk in range(3)]; Fs = []; Ps = []
    for j in range(10):
        row = []
        for l in range(3): e = T.E[j][l]; p, sc, eps, Fb, Pn = T.ufac(l, e); row.append('⟨%d, %s, %d, %s, %s, %s⟩' % (e, lst(p), sc, q(eps), q(Fb), q(Pn)))
        Fs.append('![' + ', '.join(row) + ']'); r, im, E = root['U'][j]; a, b = tri(r, im); Ps.append('⟨%s, %s, %d⟩' % (a, b, E))
    SG = [int(x) for x in order]; IX = SG + [4 + pq(SG[i], SG[j]) for i, j in PA]; su = [shp(tdeg(u[0], u[1])) for u in root['U']]; sw = [[[r[2] + 1] * (r[1] + 1)] * (r[0] + 1) for r in exW]; ROOT = {'W': [root['W'][i] for i in SG], 'U': [root['U'][i] for i in IX], 'R': [root['R'][i] for i in IX], 'su': [su[i] for i in IX], 'sw': [sw[i] for i in SG]}
    lit = lambda k: lst(c[k]); C0 = C; C = 'lc'
    B = ['/-- literal copy of the certificate (the check reads its lists very often) -/', 'noncomputable def lc : NKCert where'] + ['  %s := %s' % (f, lit(f)) for f in ('G', 'E', 'rhoC', 'ucR', 'ucI', 'xA', 'xB')] + ['  lam := %s' % lit('lam'), '  rd := %s' % lit('rd'), '  ell := %s' % lit('ell'), '  degUsed := %d' % c['degUsed'], '  uPolys := %s' % lit('uPolys'), '  ys := %s' % lit('ys'), '',
         'theorem lc_eq : %s = lc := BulkKillR.cert_ext ⟨%s⟩' % (C0, ', '.join('by decide +kernel' for f in ('G', 'E', 'rhoC', 'ucR', 'ucI', 'xA', 'xB', 'lam', 'rd', 'ell', 'degUsed', 'uPolys', 'ys'))), '',
         'theorem snd : NKDSharp.G.NKSound lc := BulkKillR.sound_copy lc_eq (%s)' % snd, '',
         'noncomputable def exW : Fin 4 → Fin 3 → ℕ := ![%s]' % ', '.join(lst(r).replace('[', '![', 1) for r in exW), '',
         'noncomputable def F : Fin 10 → Fin 3 → Fac := ![%s]' % ',\n  '.join(Fs), '',
         'noncomputable def P : Fin 10 → CU := ![%s]' % ',\n  '.join(Ps), '',
         'noncomputable def R : Fin 10 → ℕ := ![%s]' % ', '.join(str(v) for v in root['R']), '',
         *['theorem uk%d : uOK (cA lc) (cB lc) lc.degUsed (cU lc F P R %d) = true := by decide +kernel' % (j, j) for j in range(10)], '',
         'theorem data_ok : ltOK lc exW F P R = true :=', '  BulkKillR.ltOK_of (BulkKillR.all10 uk0 uk1 uk2 uk3 uk4 uk5 uk6 uk7 uk8 uk9) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)', '',
         'noncomputable abbrev U : Fin 10 → FLHQ1.LR.UData := cU %s F P R' % C, 'noncomputable abbrev root : PS10 := %s' % ('BulkKillR.sw (rootPS (cA lc) (cB lc) (cRho lc) exW U)' if order == '2301' else 'rootPS (cA lc) (cB lc) (cRho lc) exW U'),
         *(['noncomputable abbrev RN : Fin 10 → ℕ := BulkKillR.swR10 (ROf U)', 'noncomputable abbrev RA : Fin 6 → ℚ := BulkKillR.swR6 (radOf U)', 'noncomputable abbrev RD : Fin 4 → ℚ := BulkKillR.swR4 (radDOf U)'] if order == '2301' else ['noncomputable abbrev RN : Fin 10 → ℕ := ROf U', 'noncomputable abbrev RA : Fin 6 → ℚ := radOf U', 'noncomputable abbrev RD : Fin 4 → ℚ := radDOf U']), '',
         'noncomputable def RNl : Fin 10 → ℕ := ![%s]' % ', '.join(str(root['R'][i]) for i in IX), 'theorem rad_ok : T3HE.PT.radOK T3HE.QN.S0 RNl RA RD = true := by decide +kernel', '',
         'noncomputable def nd_ : PS10 := %s' % ndT(ROOT, 0), 'theorem root_eq : root = nd_ := BKHL.eqPS_eq (by decide +kernel)', '']
    def cnt(tr):
        if 'c' not in tr: tr['c'] = 1 if tr['k'] == 'l' else cnt(tr['lo']) + cnt(tr['hi'])
        return tr['c']
    def ssin(tr):
        if 's' not in tr: tr['s'] = (out[tr['n']][1] is not None or out[tr['n']][2] is not None) if tr['k'] == 'l' else ssin(tr['lo']) | ssin(tr['hi'])
        return tr['s']
    def KN(tr): return 'BulkKillS.KPS' if ssin(tr) else 'KP'
    st['ss'] = sum(x[1] is not None for x in out); st['kc'] = sum(x[2] is not None for x in out)
    def defn(L, nd, path, name):
        if path: L.append('noncomputable def nd_%s : PS10 := %s' % (name, ndT(nd, len(path))))
    def leaf(L, tr, nd, path, name):
        n = tr['n']; defn(L, nd, path, name); L.append('noncomputable def cc%d : FLHQ1.QC.CellC := %s' % (n, out[n][0])); s, kk = out[n][1], out[n][2]; L.append('theorem kl_%s : %s RA RD 0 nd_%s :=' % (name, KN(tr), name))
        if kk is not None: L.append('  BKHL.kps_leafK rad_ok cc%d %s (%s) (by decide +kernel)' % (n, 'none' if s is None else '(some (%s))' % s, kk))
        elif s is None: L.append('  BKHL.kp_leaf rad_ok cc%d (by decide +kernel)' % n)
        else: L.append('  BKHL.kps_leaf rad_ok cc%d (%s) (by decide +kernel)' % (n, s))
        L.append('')
    def node(L, tr, nd, path, name):
        defn(L, nd, path, name); wr = lambda ch, nm: '(BulkKillS.kps_of_kp %s)' % nm if ssin(tr) and not ssin(tr[ch]) else nm
        L.append('theorem kl_%s : %s RA RD 0 nd_%s :=' % (name, KN(tr), name)); L.append('  BKHL.%s %d (by decide +kernel) %s %s' % ('kps_node' if ssin(tr) else 'kp_node', tr['t'], wr('lo', 'kl_' + name + '0'), wr('hi', 'kl_' + name + '1'))); L.append('')
    def full(L, tr, nd, path, name):
        if tr['k'] == 'l': leaf(L, tr, nd, path, name); return
        full(L, tr['lo'], hv(nd, tr['t'], -1), path + [(tr['t'], -1)], name + '0'); full(L, tr['hi'], hv(nd, tr['t'], 1), path + [(tr['t'], 1)], name + '1'); node(L, tr, nd, path, name)
    parts = [[]]; size = [0]; top = []
    def walk(tr, nd, path, name):
        if cnt(tr) <= PART:
            if size[-1] and size[-1] + cnt(tr) > PART: parts.append([]); size.append(0)
            full(parts[-1], tr, nd, path, name); size[-1] += cnt(tr); return
        walk(tr['lo'], hv(nd, tr['t'], -1), path + [(tr['t'], -1)], name + '0'); walk(tr['hi'], hv(nd, tr['t'], 1), path + [(tr['t'], 1)], name + '1'); node(top, tr, nd, path, name)
    walk(tree, ROOT, [], '')
    top += ['theorem kp_ : %s RA RD 0 root := by rw [root_eq]; exact kl_' % KN(tree), '']
    top += ['/-- leaf of the glue, H kill -/', 'theorem lf_T%s {H : List FarBoxP1.GlueG.HS} : FarBoxP1.GlueG.LeafG H FFarGap1.ZFBoxNK.GiStd %s := BulkKillR.leafG_copy lc_eq (' % (k, C0),
          '  FarBoxP1.GlueG.LeafG.ofKill6 H FFarGap1.ZFBoxNK.GiStd snd (%s' % ('BulkKillS.%s lc snd FFarGap1.ZFBoxNK.GiStd (FFarGap1.ZFBoxNK.ginv_std rfl) (MsetNK lc FFarGap1.ZFBoxNK.GiStd) Set.Subset.rfl exW F P R data_ok kp_))' % ('kill6_swS' if order == '2301' else 'kill6_S') if ssin(tree) else 'BulkKillR.kill6_sw lc snd FFarGap1.ZFBoxNK.GiStd (FFarGap1.ZFBoxNK.ginv_std rfl) (MsetNK lc FFarGap1.ZFBoxNK.GiStd) Set.Subset.rfl exW F P R data_ok kp_))' if order == '2301' else 'BulkKillH.kill6_tube_qhq lc FFarGap1.ZFBoxNK.GiStd (MsetNK lc FFarGap1.ZFBoxNK.GiStd)'),
          *([] if order == '2301' or ssin(tree) else ['    (qhq_of_KP_G lc snd FFarGap1.ZFBoxNK.GiStd (FFarGap1.ZFBoxNK.ginv_std rfl) (MsetNK lc FFarGap1.ZFBoxNK.GiStd) Set.Subset.rfl exW F P R data_ok kp_)))']), '']
    st['parts'] = size; return ('\n'.join(B), ['\n'.join(x) for x in parts], '\n'.join(top)), st


if __name__ == '__main__':
    cf, ix, src, lp, lf, tab = sys.argv[1:7]; lmax = int(sys.argv[7]) if len(sys.argv) > 7 else 10; cmax = int(sys.argv[8]) if len(sys.argv) > 8 else 4096
    rows = [l.rstrip('\n').split('\t') for l in open(ix)]; rows = [dict(zip(rows[0], r)) for r in rows[1:]]; want = None if lf == 'ALL' else {l.split()[0] for l in open(lf) if l.strip() and l[0] != '#'}
    use = [r for r in rows if want is None or r['ns'] in want]; need = {int(r['line']) for r in use}; cs = {i: json.loads(l) for i, l in enumerate(x for x in open(cf) if x.strip()) if i in need}; d = os.path.join(src, *lp.split('.')); os.makedirs(d, exist_ok=True)
    with open(tab, 'w') as o:
        for r in use:
            c = cs[int(r['line'])]; assert str(c.get('zero', '-')) == r['zero'] and str(c['node']) == r['node']; t0 = time.time(); v2 = r['ver'] == '2'; k = r['ns'].rsplit('.T', 1)[1]; C = r['ns'] + ('.cert.toNKCert' if v2 else '.cert')
            tx, st = text(k, C, ('NKDSharp.V2.checkNK2_sound _ %s.cert_ok' if v2 else 'NKDSharp.G.nkSound_of_checkNK _ %s.cert_ok') % r['ns'], c, lmax, cmax)
            if tx is None: o.write('\t'.join([r['ns'], 'OPEN', '-', '-', str(st['leaves']), str(st.get('hleaves', 0)), '%.1f' % (time.time() - t0), r['zero'], r['node'], str(st.get('why', ''))]) + '\n'); o.flush(); continue
            mn = '%s%sT%s' % ('G' if v2 else 'H', r['module'].rsplit('.', 1)[1][1:], k); mod = '%s.%s' % (lp, mn)
            hd = lambda imp, what: ''.join('import %s\n' % x for x in imp) + '\nset_option autoImplicit false\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n\n/-! %s (generated by bulkKill1 py/bk_hleaf_v10.py; search and cells: farLandHQ1).  Standard axioms only. -/\n\nnamespace %s\n\nopen GBH1T1P.Tree FLHQ1.LU FLHQ1.LR FLHQ1.LT PLT1PBox T3HE.QT T3HE.NS NKDSharp.V1\nopen NKTube NKTube.DC NKTube.DC10 GBC127A1.TH3 GBC127A1.TP Smale6AllMasses.Class127Dziobek\n\n' % (what, mod)
            base = [r['module'], 'FLHQ1.LTTubeGV1', 'T3HE.QfLinkV1', 'FLHQ1.QNCV1', 'BulkKillR.CertEqV1', 'BulkKillR.LtOkV1', 'BulkKillR.Sw2301V1', 'BKHL.LitV1'] + (['NKDSharp.SoundV2'] if v2 else []) + (['BulkKillS.TubeSV1', 'BulkKillS.FillSV1'] if st['ss'] else []) + (['BulkKillS.TubeKV1', 'BulkKillS.FillKV1'] if st['kc'] else []); w = lambda n, t: open('%s/%s.lean' % (d, n), 'w').write(t)
            w(mn + 'B', hd(base, '%s: root data of the H kill of one tube' % mod) + tx[0] + '\nend %s\n' % mod)
            for j, t in enumerate(tx[1]): w('%sQ%d' % (mn, j), hd([mod + 'B'], '%s: part %d of the kill tree, %d cells' % (mod, j, st['parts'][j])) + t + '\nend %s\n' % mod)
            w(mn, hd(['%sQ%d' % (mod, j) for j in range(len(tx[1]))] + ['BulkKillH.BoxKitHV1', 'FarBoxP1.GlueGV1', 'FFarGap1.ZFBoxBatchV2'], '%s: glue leaf of one tube by the H kill (QHQmixed), %d cells in %d parts' % (mod, st['leaves'], len(tx[1]))) + tx[2] + '\nend %s\n\n#print axioms %s.lf_T%s\n' % (mod, mod, k))
            o.write('\t'.join([r['ns'], 'OK', mod, '%s.lf_T%s' % (mod, k), str(st['leaves']), str(st.get('hleaves', 0)), '%.1f' % (time.time() - t0), r['zero'], r['node'], ' '.join(map(str, st['parts'])), 'order ' + st['order'], 'same-sign cells %d, centre cells %d' % (st['ss'], st['kc'])]) + '\n'); o.flush()
