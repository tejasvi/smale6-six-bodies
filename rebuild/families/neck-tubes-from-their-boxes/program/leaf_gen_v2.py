"""leaf_gen_v2.py: Lean modules of ONE box in the form of the present leaf modules (CS, HS, R0 .. Rn : TubeC, TS, PAR; dep_facts : TubeFactsDC .. of the decoded records) from the results of
pkchart_v3.search: record 0 = root tube, record i >= 1 = one zero (parent 0).
leaf(out, mod, recs, lay, kinmod, U, doc)   recs = list of dict(res = result of pkchart_v3.solve, J = chart package, V = tag, label); all on the same box, same root certificate
  <mod>    light: data, box_ok, root certificate hU, pU, per zero h_i (certificate), e_i (record check);        <mod>Facts   heavy, namespace <mod>F: f_i, dep_facts (file name, namespace and statement as in the present ..Facts modules)"""
import os, sys
Q = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
for p in (Q + '/py', Q + '/py/upconv/conv/lib'):
    if p not in sys.path: sys.path.append(p)
import pkchart_v3 as C, pkbr_conv_v1 as PC, leaf_lines as G
import ptmc1_rb_v5 as RB5, ptmc1_rb_v2 as RB2, ptmc1_rb_v1 as RB1
num, zz = PC.num, PC.zz


def lst(L): return '[%s]' % ', '.join(num(int(x)) for x in L)


def cd(c): return '⟨%s,\n  %s,\n  [%s],\n  [%s],\n  [%s]⟩' % (lst(c['radN']), lst(c['rinN']), ', '.join('[' + ', '.join('((%d, %d, %d), (%d))' % (t[0], t[1], t[2], k) for t, k in cs) + ']' for cs in c['pcs']),
        ', '.join('[(%s, %s)]' % (num(int(s[0][0])), num(int(s[0][1]))) for s in c['cen_st']), ',\n   '.join('[' + ', '.join('[(%s, %s)]' % (num(int(e[0][0])), num(int(e[0][1]))) for e in row) + ']' for row in c['Y_st']))


def tube(ch, kind, cen, rad, seeds, atoms):
    m = len(cen); t = dict(kind=kind, cen=cen, rad=[int(x) for x in rad], Y=[[(0, 0)] * m for _ in range(m)], seed=[tuple(s) for s in seeds], atoms=atoms, keys=[]); r = RB5.enc_tubeS(ch.ly, t); q = RB5.dec_tubeS(ch.ly, r)
    assert q['cen'] == [tuple(c) for c in cen] and q['rad'] == t['rad'] and q['seed'] == t['seed']; return RB2.tubec_lean(r)


def leaf(out, mod, ch, recs, kinmod, U, doc=''):
    """ch: any of the charts of the box (layout, numbers of unknowns of the root)"""
    c0 = recs[0]['res']; cU = c0['U']; cs, hs, ly = c0['cs'], c0['hs'], ch.lay; assert all(r['res']['cs'] == cs and r['res']['hs'] == hs for r in recs); rU, oU = C.radii(ch, cU); mU = ch.mU; n = len(recs) + 1
    imp = []
    for r in recs:
        for m in (r['J'] + '.L', r['J'] + '.L' + r['V']):
            if m not in imp: imp.append(m)
    T = ['import PTMCore1.CompactV5Core', 'import PTMCore1.LayV1', 'import ' + kinmod, 'import ' + U + '.L'] + ['import ' + m for m in imp] + [''] + G.HL + ['/-! leaf `%s` (pkBridge2, py/leaf_gen_v2.py): %d records on `%s` from PK2 certificates, record 0 = root, the others with parent 0. %s -/' % (mod, n, ly, doc), '',
         'namespace ' + mod, '', 'open PTM PTMCore1 PKBR %s' % kinmod, '', 'noncomputable def CS : List Int := [%s]' % ', '.join(zz(x) for x in cs), 'noncomputable def HS : List Nat := ' + lst(hs)]
    cen = C.cens(ch, cU); T.append('noncomputable def R0 : TubeC := ' + tube(ch, ch.kindU, cen[:mU], rU[:mU], [], [])); B = []
    for i, r in enumerate(recs, 1):
        x = r['res']; c = x['J']; e = r['ex']; q, o = C.radii(r['ch'], c); N0 = ch.mU + r['mF']; cj = C.cens(r['ch'], c)
        T.append('noncomputable def R%d : TubeC := %s' % (i, tube(r['ch'], e['kindF'], cj[mU:N0], q[mU:N0], x['seeds'], x['atoms'])))
        B += ['/-! record %d: %s, route %s -/' % (i, r['label'], x['route']), 'noncomputable def c%d : CDat := %s' % (i, cd(c)), 'noncomputable def ru%d : List Nat := %s' % (i, lst(q[:mU])), 'noncomputable def rx%d : List Nat := %s' % (i, lst(q[N0:])), 'noncomputable def o%d : List Nat := %s' % (i, lst(o)),
              'theorem h%d : %s.okJ c%d = true := by decide +kernel' % (i, r['J'], i), 'theorem e%d : %s.L%s.rec_%s c%d CS HS cU (decTubeS %s R0) (decTubeS %s R%d) oU ru%d rx%d o%d = true := by decide +kernel' % (i, r['J'], r['V'], e['var'], i, ly, ly, i, i, i, i)]
    T += ['noncomputable def TS : List TubeC := [%s]' % ', '.join('R%d' % i for i in range(n)), 'noncomputable def PAR : List (Option Nat) := [none%s]' % (', (some 0)' * (n - 1)), '', 'theorem box_ok : boxB %s CS HS = true := by decide +kernel' % ly, '', '/-! root certificate -/', 'noncomputable def cU : CDat := ' + cd(cU),
          'noncomputable def rxU : List Nat := ' + lst(rU[mU:]), 'noncomputable def oU : List Nat := ' + lst(oU), 'theorem hU : %s.okU cU = true := by decide +kernel' % U, 'theorem pU : %s.recU cU CS HS (decTubeS %s R0) rxU oU = true := by decide +kernel' % (U, ly), ''] + B + ['theorem len_ok : TS.length = %d := rfl' % n, '', 'end ' + mod]
    G.w(out, mod, T)
    himp = []
    for r in recs:
        m = r['J'] + '.C' + r['V']
        if m not in himp: himp.append(m)
    rec = lambda i, j: 'TubeFactsDC %s CS HS (KT.getD (TS.getD %s default).kind default) (decTubeS %s (TS.getD %s default))\n      (KT.getD (TS.getD %s default).kind default) (decTubeS %s (TS.getD %s default))' % (ly, j, ly, j, i, ly, i)
    H = ['import ' + m for m in himp] + ['import ' + mod, ''] + G.HL + ['/-! facts of leaf `%s` (pkBridge2, py/leaf_gen_v2.py): same statement `dep_facts` as in the present facts modules -/' % mod, '', 'namespace ' + mod + 'F', '', 'open PTM PTMCore1 PKBR %s %s' % (kinmod, mod), '']
    for i, r in enumerate(recs, 1):
        k = '%s.C%s' % (r['J'], r['V']); H += ['theorem f%d : TubeFactsDC %s CS HS %s (decTubeS %s R0) %s (decTubeS %s R%d) :=' % (i, ly, ch.leanU, ly, r['ex']['leanF'], ly, i), '  %sleaf_dep %s.chart_%s box_ok (%s.certU hU) pU (%s.certJ h%d) e%d' % (('PKBR.R.' if getattr(ch, 'SC', 96) < 64 else ''), k, r['ex']['var'], U, k, i, i)]
    H += ['', '/-- record `i` with parent `j` -/', 'theorem dep_facts (_hL : LayOK %s) {i j : Nat} (hi : i < TS.length) (hj : j < TS.length)' % ly, '    (hpi : PAR.getD i none = some j) (hpj : PAR.getD j none = none)', '    (hki : (TS.getD i default).kind < KT.length) (hkj : (TS.getD j default).kind < KT.length) :', '    ' + rec('i', 'j') + ' := by', '  match i, hi, hpi with',
          '  | 0, _, h => exact absurd h (by intro h; cases h)'] + ['  | %d, _, h => cases h; exact f%d' % (i, i) for i in range(1, n)] + ['  | k + %d, h, _ => exact absurd h (by rw [len_ok]; omega)' % n, '', 'end %sF' % mod, '', '#print axioms %sF.dep_facts' % mod]
    G.w(out, mod + 'Facts', H); return [mod, mod + 'Facts']
