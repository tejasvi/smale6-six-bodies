"""fq_text.py: the Lean texts of the families WT1L.FQ.{RS, LK, L, Rt}, written from numbers: the roots of WDL1.F over charts whose branch is told by the sign of a
quadratic expression ("S roots").  Same certificates, boxes and trees as WDL1.F, another frame around them."""
import re

from f_text import HA, KQ, key, proof, term, tree_lean

HDR = ['', *HA, '']


def text_RS(mod, rect):
    k, c = key(mod)
    return '\n'.join(['import C143L1.CheckV1'] + HDR + ['/-! # %s (wcTau1Line1 emit_Q_v2): separation rectangles of root %s (cell %d). -/' % (mod, k, c), '', 'namespace %s' % mod, '', 'open C143L1', '',
                     'noncomputable def R : Fin 5 → CRect := fun c => ([%s] : List CRect).getD c.val ⟨0, 0, 0, 0⟩' % ', '.join('⟨(%d), (%d), (%d), (%d)⟩' % tuple(r) for r in rect), '', 'end %s' % mod]) + '\n'


def text_LK(mod, ch, ed, pf, Ws, Ms, Ps, order=None):
    """ed 'v9' plain, 'fck' fast checks first (order[j] = 5: the wide one before the packed one, 7: the fast lemma of the chart itself), 'q3' packed check of order 3 first"""
    k, c = key(mod)
    n = len(Ws)
    order = order or [3] * n
    own = 'FCK1.PC.%s' % ch.split('.Ch.')[1]
    K = ['import %s' % x for x in (['C143T3P1.KT3.KQ3b9'] if any(o not in (2, 7) for o in order) else []) + (['C143T3P1.CP.DofPfV1'] if pf else []) + ['TM2GK.Pack', ch] + {'fck': ['FCK1.Q3'], 'q3': ['RT0A.Q3.KcV1']}.get(ed[:3], []) + ([own] if 7 in order else [])]
    K += HDR + ['/-! # %s (wcTau1Line1 emit_Q_v2): %d KrawT leaves of root %s (cell %d), %s literals, existence checks only. -/' % (mod, n, k, c, 'DofPf (c143t3pair1 dofpf_choose_v2)' if pf else 'DofP'), '',
                'namespace %s' % mod, '', 'open HA1.GK HA1.GK.TM2']
    if ed[:3] in ('fck', 'q3'):
        K += ['', 'theorem vbQ0 : RT0A.Q3.vbC %s.F = true := by decide +kernel' % ch]
    if ed[:3] == 'fck':
        K += ['theorem vbW0 : RT0A.Q3W.vbC %s.F = true := by decide +kernel' % ch]
    K += ['', 'noncomputable def Ws : List Nat := [%s]' % ', '.join(map(str, Ws))]
    if pf:
        K += ['noncomputable def Ms : List Nat := [%s]' % ', '.join(map(str, Ms))]
    K += ['noncomputable def Ps : List Nat := [%s]' % ', '.join('0x%x' % p for p in Ps), '']
    fast = ['    | exact FCK1.okQ _ vbQ0 (by decide +kernel)', '    | exact FCK1.okW _ vbW0 (by decide +kernel)']
    for j in range(n):
        d = term(pf, '', j, ch)
        if order[j] == 2:
            K += ['theorem k%d : (%s).kcheckT = true := by' % (j, d), '  decide +kernel', '']
        elif order[j] == 7:
            K += ['theorem k%d : FCK1.OkD (%s) :=' % (j, d), '  %s.ok _ rfl rfl (fun _ => rfl) (by decide +kernel)' % own, '']
        elif ed[:3] == 'fck':
            K += ['theorem k%d : FCK1.OkD (%s) :=' % (j, d), '  by', '    first', *(fast[::-1] if order[j] == 5 else fast), '    | exact FCK1.okV9 (by decide +kernel)', '']
        elif ed == 'q3':
            K += ['theorem k%d : %s (%s) = true :=' % (j, KQ, d), '  by', '    first', '    | exact RT0A.Q3.kcheckK3v4_of_Q _ vbQ0 (by decide +kernel)', '    | exact %s_of_v9 (by decide +kernel)' % KQ, '']
        else:
            K += ['theorem k%d : %s (%s) = true :=' % (j, KQ, d), '  %s_of_v9 (by decide +kernel)' % KQ, '']
    return '\n'.join(K + ['end %s' % mod]) + '\n'


def text_L(mod, lk, rs, ch, cp, K, sgn, ed, pf, CBs):
    """ed 'a' plain, 'p' packed checks first; capital letter: the other wording of the head line"""
    words, ed = 'pc1 |a2|^2 < 1/2^%d, pc2 P sign %s' if ed.isupper() else 'brS chartQ threshold 1/2^%d, label %s', ed.lower()
    Q, n = cp + '.chartQ', len(CBs)
    a = '(%s) (loOf j) (hiOf j) %s.R %s.mask %s.cm %s.pc1 %s.pc2 %s.nzA %s.nzE %s.nzS %s.nzX %s.sN %s.sD' % ((term(pf, lk + '.', 'j', ch), rs) + (Q,) * 10)
    X = ['import WDL1.LeafChkW'] + (['import RT0A.P384.WdlV1', 'import RT0A.P512.WdlV1'] if ed == 'p' else []) + ['import %s' % x for x in (lk, rs, cp)] + HDR + [
        '/-! # %s (wcTau1Line1 emit_Q_v2): S-scheme leaf checks (%s) of the %d leaves of %s. -/' % (mod, words % (K, sgn), n, lk), '', 'namespace %s' % mod, '',
        'open HA1.GK HA1.GK.TM2 C143L1 WDL1', '', 'noncomputable def CBs : List (List Int) := [%s]' % ', '.join('[' + ', '.join('(%d)' % v for v in b) + ']' for b in CBs),
        'noncomputable def loOf (k : Nat) : Nat → Int := fun t => (CBs.getD k []).getD t 0', 'noncomputable def hiOf (k : Nat) : Nat → Int := fun t => (CBs.getD k []).getD (t + 3) 0', '',
        'theorem cAll : ∀ j < %d, leafChkWC %s = true := by' % (n, a)]
    if ed == 'p':
        X += ['  first'] + ['  | exact fun j hj => RT0A.%s.leafChkWC_of_G%s ((by decide +kernel : ∀ j < %d, RT0A.%s.leafChkWCP %s = true) j hj)' % (w, ' _' * 14, n, w, a) for w in ('P384', 'P512')] + ['  | decide +kernel']
    else:
        X += ['  decide +kernel']
    return '\n'.join(X + ['', 'end %s' % mod]) + '\n'


LF = re.compile(r'⟨WT1LB\.FQOkD\.leafOKP_of_okD (\S+) \(cf (\d+)\) rfl rfl \(fun _ => rfl\) (\([^()]*(?:\([^()]*\)[^()]*)*\)|\S+) \(cb (\d+)\) (\S+) (\(\S+\.\w+ \d+ (?:\(by decide\) ?)+\)), by decide \+kernel⟩')
LEM = """theorem leaf_bigP {C : WT1L.MixChartP} {R : Fin 5 → CRect} {cf : Nat → KDataT} {cb : Nat → LBoxK} {k : Nat} {D : KDataT} {L : LBoxK}
    (e : cf k = D) (e2 : cb k = L) (h : WT1L.LeafOKP C R D L) : WT1L.LeafOKP C R (cf k) (cb k) := by
  rw [e, e2]
  exact h

"""


def text_Kt(mod, r, k, base):
    """kill file of an S root: the text of WDL1.F.Kt (base) with the lemmas for these charts; k has the chart module cp more"""
    Q, inst = k['cp'] + '.chartQ', '%s.ChI.%s.chart%s%s' % (r['cns'], r['tag'], r['T'], r['sg'])
    t = base(mod, r, k)
    for x in ('partS', 'partN'):
        t = t.replace('%s_treeD2 %s ' % (x, inst), 'WT1L.KP.%s_treeP %s %s rfl rfl rfl rfl rfl rfl ' % (x, Q, inst))
    t = re.sub(re.escape(k['rt']) + r'\.T (t[SN])\b', k['rt'] + r'.TQ \1', t)
    return t.replace('import WDL1.KillPartV1', 'import WDL1.KillPartV1\nimport WT1L.KillPV1\nimport %s' % k['cp'], 1)


def big_root(t):
    """a tree with many leaves: each look-up of a certificate and of a box in a small theorem of its own"""
    cf = dict(re.findall(r'^  \| (\d+) => ((?:C143T3P1\.CP\.DofPf|DofP) [^\n]*)$', t, re.M))
    cb = dict(re.findall(r'^  \| (\d+) => (⟨[^\n]*⟩)$', t, re.M))
    seen, dec = set(), []

    def f(m):
        ch, k, lk, k2, R, L = m.groups()
        if k not in seen:
            seen.add(k)
            dec.append('theorem c%s : cf %s = %s := by krfl\ntheorem b%s : cb %s = %s := by krfl\ntheorem f%s : WT1L.LeafOKP %s %s (cf %s) (cb %s) :=\n  leaf_bigP c%s b%s (WT1LB.FQOkD.leafOKP_of_okD %s (%s) rfl rfl (fun _ => rfl) %s %s %s %s)\n' % (
                k, k, cf[k], k, k, cb[k], k, ch, R, k, k, k, k, ch, cf[k], lk, cb[k], R, L))
        return '⟨f%s, FCK1.img_big b%s (by decide +kernel)⟩' % (k, k)
    i, j = re.search(r'^theorem TQ : ', t, re.M).start(), re.search(r'^theorem root ', t, re.M).start()
    body = LF.sub(f, t[i:j])
    return 'import FCK1.Big\n' + t[:i] + LEM + '\n'.join(dec) + '\n' + body + t[j:]


def text_Rt(mod, r):
    """r: ch, cp, inst, K, br (number of the branch), fam (family of branches, as text), abc, tree, leaves [(LK, L, place, kind)], rs, cb, ed ('' | 'fck')"""
    k, c = key(mod)
    Q, ch, inst, lv, rs, cb = r['cp'] + '.chartQ', r['ch'], r['inst'], r['leaves'], r['rs'], r['cb']
    q = ['(%s : ℚ)' % x if '/' not in x else '((%s : ℚ) / %s)' % tuple(x.split('/')) for x in r['abc']]
    win, qs = 'WcDiagP (%s : ℝ) (%s : ℝ) (%s : ℝ)' % tuple(q), ' '.join(q)
    drop = '(fun B => dropP %s B = true)' % qs
    mods = list(dict.fromkeys(m for x in lv for m in x[:2]))
    R = (['import WT1LB.FQOkDV1'] if r['ed'] == 'fck' else []) + ['import %s' % x for x in ['WDL1.RootDV2', 'WDL1.WinDV2', 'WDL1.Leaf3DV3', 'WT1L.ChartPV3', r['cp'], cb, rs] + mods] + HDR
    R += ['/-! # %s (wcTau1Line1 emit_Q_v2): S-scheme root %s over cell %d (%d leaves, chart %s, brS %d, T2 = 1/2^%d, window %s). -/' % (mod, k, c, len(lv), ch.split('.Ch.')[1], r['br'], r['K'], win), '',
          'namespace %s' % mod, '', 'open HA1.GK HA1.GK.TM2 L8B.F1.Iv RCLOC RCLOC.EdgeW C143L1 GBQ1E1C WCC1 WDL1', '', 'noncomputable def t : STree := %s' % tree_lean(r['tree']), 'noncomputable def cf : Nat → KDataT']
    R += ['  | %d => %s' % (i, term(x[3] == 'pf', x[0] + '.', x[2], ch)) for i, x in enumerate(lv)] + ['  | _ => DofP 3 6 0 %s.F 0' % ch, 'noncomputable def cb : Nat → LBoxK']
    R += ['  | %d => ⟨%s.loOf %d, %s.hiOf %d⟩' % (i, x[1], x[2], x[1], x[2]) for i, x in enumerate(lv)] + ['  | _ => ⟨fun _ => 0, fun _ => 0⟩', '']

    def leaf(i):
        lk, l, j, kind = lv[i]
        lem = 'WT1L.leafOKP_of_T2' if kind == 't2' else 'WT1LB.FQOkD.leafOKP_of_okD' if r['ed'] == 'fck' and i not in r.get('old', ()) else 'WT1L.leafOKP_of_K3v4'
        return '%s %s (cf %d) rfl rfl (fun _ => rfl) %s.k%d (cb %d) %s.R (%s.cAll %d (by decide))' % (lem, Q, i, lk, j, i, rs, l, j)
    R += ['theorem TQ : WT1L.TreeOKP %s %s.R cf cb %s t %s.C :=' % (Q, rs, drop, cb), proof(r['tree'], 1, leaf).replace('simp only [TreeOKD2]', 'simp only [WT1L.TreeOKP]'), '',
          'theorem root : WT1L.RootEx3P (%s) %s.cls %s %d (cellD %s.C) (treeImgD2 %s cf cb t %s.C)' % (win, inst, r['fam'], r['br'], cb, inst, cb),
          '    (RootSepD2 %s.smask %s.R %s.qs %s.as) := by' % (inst, rs, inst, inst), '  have h := WT1L.rootEx3P_of_treeP %s %s.R cf cb (%s) %s' % (Q, rs, win, drop),
          '    (hdropP %s (by norm_num) (by norm_num) (by norm_num)) t %s.C TQ' % (qs, cb), '  rw [WT1L.treeImgP_eq_D2 %s %s rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl] at h' % (Q, inst), '  exact h', '',
          'end %s' % mod, '', '#print axioms %s.root' % mod]
    t = '\n'.join(R) + '\n'
    return big_root(t) if r.get('big') else t
