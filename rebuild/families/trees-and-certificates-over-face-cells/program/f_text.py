"""f_text.py: the Lean texts of the families WDL1.F.{CB, RS, LK, L, Rt}, written from numbers.

A root is one branch of zeros over one cell of the parameter space, name c<cell>_k<class>_<number>.  Its files:
  CB   the box of the cell                 RS   five rectangles that separate the root from the other branches
  LK   Krawczyk certificates, some leaves a file, each packed into one number
  L    the sign and separation checks at these leaves
  Rt   the tree of boxes over the cell and the theorem `root`
The last eight digits of a name are a checksum of the content; they are taken as they stand.
"""
import re

HA = ('set_option autoImplicit false', 'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0', 'set_option Elab.async false')
NAME = re.compile(r'c(\d+)_k(\d+)_(\d+)_')
KQ = 'C143T3P1.KQ3.kcheckK3v4'


def key(mod):
    """'WDL1.F.LK.c154_k1_107_743332de' -> ('[154, 1, 107]', 154)"""
    m = NAME.match(mod.rsplit('.', 1)[1])
    return '[%s, %s, %s]' % m.groups(), int(m.group(1))


def text_CB(mod, lo, hi, head=''):
    """box of a cell; head: the words of its comment behind the name, when they are not the usual ones"""
    c = int(mod.rsplit('.c', 1)[1])
    head = head or '(wcDiagL1 emit_D3_v1): the cell box C (sig4, w, s) of cell %d.' % c
    return '\n'.join(['import C143L1.CheckV1', 'import WDL1.BoxW', '', 'set_option autoImplicit false', '',
                      '/-! # %s %s -/' % (mod, head), '', 'namespace %s' % mod, '', 'open C143L1 WDL1', '',
                      'def C : LBox := mkBoxW (%d) (%d) (%d) (%d) (%d) (%d)' % (*lo, *hi), '', 'end %s' % mod]) + '\n'


def text_RS(mod, rect, plain=False):
    k, c = key(mod)
    return '\n'.join(['import C143L1.CheckV1', '', 'set_option autoImplicit false', '', '/-! # %s (wcDiagL1 emit_D3_v1): separation rectangles of root %s (cell %d). -/' % (mod, k, c),
                      '', 'namespace %s' % mod, '', 'open C143L1', '', ('' if plain else 'noncomputable ') + 'def R : Fin 5 → CRect := fun c => ([%s] : List CRect).getD c.val ⟨0, 0, 0, 0⟩' % (
                          ', '.join('⟨(%d), (%d), (%d), (%d)⟩' % tuple(r) for r in rect)), '', 'end %s' % mod]) + '\n'


def term(pf, pre, j, ch):
    """one certificate: packed fixed-point numbers (DofP) or packed numbers with short mantissas (DofPf)"""
    if pf:
        return 'C143T3P1.CP.DofPf 3 6 (%sWs.getD %s 0) 7 (%sMs.getD %s 0) %s.F (%sPs.getD %s 0)' % (pre, j, pre, j, ch, pre, j)
    return 'DofP 3 6 (%sWs.getD %s 0) %s.F (%sPs.getD %s 0)' % (pre, j, ch, pre, j)


# editions of LK: imports before / after the chart, proof of one leaf
LK_ED = {
    'v9': (('C143T3P1.KT3.KQ3b9',), (), 1), 'v9x': ((), ('C143T3P1.KT3.KQ3b9',), 1), 'v7': (('C143T3P1.KT3.KQ3c7',), (), 1), 'v4': ((), (), 1),
    'fck': (('C143T3P1.KT3.KQ3b9',), ('FCK1.Q3',), 1), 'fckx': ((), ('C143T3P1.KT3.KQ3b9', 'FCK1.Q3'), 1), 'q3': (('C143T3P1.KT3.KQ3b9',), ('RT0A.Q3.KcV1',), 1),
    'q3x': ((), ('C143T3P1.KT3.KQ3b9', 'RT0A.Q3.KcV1'), 1), 'fck4': ((), ('FCK1.Q3',), 1),
    'e1': ((), (), 1), 'e4': ((), (), 1)}   # first files, not in short floats: plain definitions; 'e4' the same with definitions marked noncomputable


def text_LK(mod, ch, ed, pf, Ws, Ms, Ps, order=None, wide=False):
    """order[j]: 3, 2 (certificate of order 2), 5 (order 3, the wide check stands before the packed one), 7 (order 3, the fast lemma of the chart itself)"""
    k, c = key(mod)
    n = len(Ws)
    order = order or [3] * n
    pre, post, _ = LK_ED[ed]
    o3 = any(o not in (2, 7) for o in order)
    if 7 in order:
        post = post + ('FCK1.PC.%s' % ch.split('.Ch.')[1],)
    if wide:
        im = ['C143T3P1.KT3W.KQ3s3', 'TM2GK.Pack', ch]
    else:
        im = (['C143T3P1.KT3.KQ3c4'] if (pf or ed in ('e1', 'e4')) and o3 else []) + (list(pre) if o3 else []) + (['C143T3P1.CP.DofPfV1'] if pf else []) + ['TM2GK.Pack', ch] + list(post)
    head = ('/-! # %s (wcDiagL1 emit_D3_v5): %d packed-float (DofPf, c143t3pair1 dofpf_choose_v2) KrawT leaves of root %s (cell %d), existence checks only. -/' if pf else
            '/-! # %s (wcDiagL1 emit_D3_v9): %d wide-KBIG (C143T3P1.KT3W) KrawT leaves of root %s (cell %d), existence checks only. -/' if wide else
            '/-! # %s (wcDiagL1 emit_D3_v1): %d packed KrawT leaves of root %s (cell %d), existence checks only. -/') % (mod, n, k, c)
    K = ['import %s' % x for x in im] + ['', *HA, '', head, '', 'namespace %s' % mod, '', 'open HA1.GK HA1.GK.TM2']
    if ed.startswith('fck'):
        K += ['', 'theorem vbQ0 : RT0A.Q3.vbC %s.F = true := by decide +kernel' % ch, 'theorem vbW0 : RT0A.Q3W.vbC %s.F = true := by decide +kernel' % ch]
    elif ed.startswith('q3'):
        K += ['', 'theorem vbQ0 : RT0A.Q3.vbC %s.F = true := by decide +kernel' % ch]
    d0 = '' if ed == 'e1' else 'noncomputable '
    K += ['', '%sdef Ws : List Nat := [%s]' % (d0, ', '.join(map(str, Ws)))]
    if pf:
        K += ['noncomputable def Ms : List Nat := [%s]' % ', '.join(map(str, Ms))]
    K += ['%sdef Ps : List Nat := [%s]' % (d0, ', '.join('0x%x' % p for p in Ps)), '']
    fast = ['    | exact FCK1.okQ _ vbQ0 (by decide +kernel)', '    | exact FCK1.okW _ vbW0 (by decide +kernel)']
    for j in range(n):
        d = term(pf, '', j, ch)
        if order[j] == 2:
            K += ['theorem k%d : (%s).kcheckT = true := by' % (j, d), '  decide +kernel', '']
        elif order[j] == 7:
            K += ['theorem k%d : FCK1.OkD (%s) :=' % (j, d), '  FCK1.PC.%s.ok _ rfl rfl (fun _ => rfl) (by decide +kernel)' % ch.split('.Ch.')[1], '']
        elif wide:
            K += ['theorem k%d : C143T3P1.KT3.kcheckQ3 3 (%s) = true :=' % (j, d), '  C143T3P1.KT3W.kcheckK3v2_sound _ (by decide +kernel)', '']
        elif ed.startswith('fck'):
            K += ['theorem k%d : FCK1.OkD (%s) :=' % (j, d), '  by', '    first', *(fast[::-1] if order[j] == 5 else fast), '    | exact FCK1.okV9 (by decide +kernel)', '']
        elif ed.startswith('q3'):
            K += ['theorem k%d : %s (%s) = true :=' % (j, KQ, d), '  by', '    first', '    | exact RT0A.Q3.kcheckK3v4_of_Q _ vbQ0 (by decide +kernel)', '    | exact %s_of_v9 (by decide +kernel)' % KQ, '']
        elif ed in ('v4', 'e1', 'e4'):
            K += ['theorem k%d : %s (%s) = true := by' % (j, KQ, d), '  decide +kernel', '']
        else:
            K += ['theorem k%d : %s (%s) = true :=' % (j, KQ, d), '  %s_of_%s (by decide +kernel)' % (KQ, 'v7' if ed == 'v7' else 'v9'), '']
    return '\n'.join(K + ['end %s' % mod]) + '\n'


def text_L(mod, lk, rs, cns, tag, T, sg, ed, pf, CBs):
    """ed 'a' one statement for all leaves, 'p' the same with the packed checks first, 's' over a fast copy, 'c' one statement a leaf (first edition)"""
    ch, cs, n = '%s.Ch.%s' % (cns, tag), '%s.ChS.%s' % (cns, tag), len(CBs)
    d = '' if ed == 'c' else 'noncomputable '
    ce = '%s.brCE%s%s %s.magCE%s' % (ch, T, sg, ch, T)
    tail = '%s.R %s.mask %s.cm %s %s.nzA %s.nzE %s.nzS %s.nzX %s.sN %s.sD' % (rs, ch, cs, ce, ch, ch, ch, ch, cs, cs)
    X = ['import WDL1.LeafChkW'] + {'p': ['import RT0A.P384.WdlV1', 'import RT0A.P512.WdlV1'], 's': ['import FCK1.SideT']}.get(ed, []) + ['import %s' % x for x in (lk, rs, ch, cs)]
    X += ['', *HA, '', '/-! # %s (wcDiagL1 emit_D3_v1): leaf checks (posTc, boxIn, inRect / CE separation) of the %d leaves of %s. -/' % (mod, n, lk), '', 'namespace %s' % mod, '',
          'open HA1.GK HA1.GK.TM2 C143L1 WDL1', '', '%sdef CBs : List (List Int) := [%s]' % (d, ', '.join('[' + ', '.join('(%d)' % v for v in b) + ']' for b in CBs)),
          '%sdef loOf (k : Nat) : Nat → Int := fun t => (CBs.getD k []).getD t 0' % d, '%sdef hiOf (k : Nat) : Nat → Int := fun t => (CBs.getD k []).getD (t + 3) 0' % d, '']
    if ed == 'c':
        for j in range(n):
            X += ['theorem c%d : leafChkWC (%s) (loOf %d) (hiOf %d) %s = true := by' % (j, term(pf, lk + '.', j, ch), j, j, tail), '  decide +kernel', '']
    else:
        a = '(%s) (loOf j) (hiOf j) %s' % (term(pf, lk + '.', 'j', ch), tail)
        if ed == 'a':
            X += ['theorem cAll : ∀ j < %d, leafChkWC %s = true := by' % (n, a), '  decide +kernel', '']
        elif ed == 'p':
            X += ['theorem cAll : ∀ j < %d, leafChkWC %s = true := by' % (n, a), '  first'] + [
                '  | exact fun j hj => RT0A.%s.leafChkWC_of_G%s ((by decide +kernel : ∀ j < %d, RT0A.%s.leafChkWCP %s = true) j hj)' % (w, ' _' * 14, n, w, a) for w in ('P384', 'P512')] + ['  | decide +kernel', '']
        else:
            X += ['theorem tAll : ∀ j < %d, FCK1.SideT.T.WDL1.leafChkWC %s = true := by' % (n, a), '  decide +kernel', '',
                  'theorem cAll : ∀ j < %d, leafChkWC %s = true := fun j hj => FCK1.SideT.okWC (tAll j hj)' % (n, a), '']
    return '\n'.join(X + ['end %s' % mod]) + '\n'


def tree_lean(t):
    if t[0] == 'cert':
        return '(.cert %d)' % t[1]
    if t[0] == 'drop':
        return '(.drop %d)' % t[1]
    return '(.node %d (%d) %s %s)' % (t[1], t[2], tree_lean(t[3]), tree_lean(t[4]))


def proof(t, ind, leaf):
    pad = '  ' * ind
    if t[0] == 'cert':
        return '%s⟨%s, by decide +kernel⟩' % (pad, leaf(t[1]))
    if t[0] == 'drop':
        return '%s(by simp only [TreeOKD2]; decide +kernel)' % pad
    return '%s⟨\n%s,\n%s⟩' % (pad, proof(t[3], ind + 1, leaf), proof(t[4], ind + 1, leaf))


def text_Rt(mod, r):
    """r: cns, tag, T, sg, abc (three texts '12'), tree, leaves [(LK module, L module, place, kind)], rs, cb, ed ('' | 'fck'), order of imports by first use;
    kind 'pf' | 'p' (order 3), 't2' (order 2), 'q3' (wide); old: leaves that keep the plain lemma in the edition 'fck', dir: leaves that cite the certificate as it stands; dh: width of the tube that is left out, as text"""
    k, c = key(mod)
    ch, inst = '%s.Ch.%s' % (r['cns'], r['tag']), '%s.ChI.%s.chart%s%s' % (r['cns'], r['tag'], r['T'], r['sg'])
    q = ['(%s : ℚ)' % x if '/' not in x else '((%s : ℚ) / %s)' % tuple(x.split('/')) for x in r['abc']]
    win = 'WcDiagP (%s : ℝ) (%s : ℝ) (%s : ℝ)' % tuple(q)
    qs = ' '.join(q)
    drop = '(fun B => dropP %s B = true)' % qs
    dh = r.get('dh')
    if dh:
        dl = '((%s) / 2)' % ('(%s : ℚ)' % dh if '/' not in dh else '((%s : ℚ) / %s)' % tuple(dh.split('/')))
    lv, rs, cb = r['leaves'], r['rs'], r['cb']
    mods = []
    for x in lv:
        for m in x[:2]:
            if m not in mods:
                mods.append(m)
    mods = r.get('mods') or mods
    R = (['import WDL1.TubeV1'] if dh else []) + (['import FCK1.Face', 'import FCK1.Q3'] if r['ed'] == 'fck' else ['import FCK1.Face'] if r['ed'] == 'fck1' else []) + ['import WDL1.RootDV2', 'import WDL1.WinDV2', 'import WDL1.Leaf3DV3'] + (
        ['import WDL1.Leaf3DQ3V1'] if any(x[3] == 'q3' for x in lv) else []) + ['import %s.ChI.%s' % (r['cns'], r['tag']), 'import %s' % cb, 'import %s' % rs] + ['import %s' % m for m in mods]
    R += ['', *HA, '', '/-! # %s (wcDiagL1 emit_D3_v1): root %s over cell %d (%d leaves, chart %s, instance chart%s%s, window %s). -/' % (mod, k, c, len(lv), r['tag'], r['T'], r['sg'], win), '',
          'namespace %s' % mod, '', 'open HA1.GK HA1.GK.TM2 L8B.F1.Iv RCLOC RCLOC.EdgeW C143L1 GBQ1E1C WCC1 WDL1', '', 'noncomputable def t : STree := %s' % tree_lean(r['tree']),
          'noncomputable def cf : Nat → KDataT']
    R += ['  | %d => %s' % (i, term(x[3] == 'pf', x[0] + '.', x[2], ch)) for i, x in enumerate(lv)] + ['  | _ => DofP 3 6 0 %s.F 0' % ch, 'noncomputable def cb : Nat → LBoxK']
    R += ['  | %d => ⟨%s.loOf %d, %s.hiOf %d⟩' % (i, x[1], x[2], x[1], x[2]) for i, x in enumerate(lv)] + ['  | _ => ⟨fun _ => 0, fun _ => 0⟩', '']

    def leaf(i):
        lk, l, j, kind = lv[i]
        cst = '(%s.cAll %d (by decide))' % (l, j) if not r.get('each') else '%s.c%d' % (l, j)
        if r['ed'].startswith('fck') and i not in r.get('old', ()):
            if i in r.get('dir', ()):
                return 'FCK1.leafOKD2_of_okD %s (cf %d) rfl rfl (fun _ => rfl) %s.k%d (cb %d) %s.R %s' % (inst, i, lk, j, i, rs, cst)
            return 'FCK1.leafOKD2_of_okD %s (cf %d) rfl rfl (fun _ => rfl) (by first | exact %s.k%d | exact FCK1.okD_of_K3 %s.k%d) (cb %d) %s.R %s' % (inst, i, lk, j, lk, j, i, rs, cst)
        return '%s %s (cf %d) rfl rfl (fun _ => rfl) %s.k%d (cb %d) %s.R %s' % ({'q3': 'leafOKD2_of_Q3', 't2': 'leafOKD2_of_T2'}.get(kind, 'leafOKD2_of_K3v4'), inst, i, lk, j, i, rs, cst)
    dr = drop if not dh else '(fun B => dropP %s B = true ∨ tubeIn %s B = true)' % (qs, dl)
    R += ['theorem T : TreeOKD2 %s %s.R cf cb %s t %s.C :=' % (inst, rs, dr, cb), proof(r['tree'], 1, leaf), '']
    if dh:
        return '\n'.join(R + ['theorem root : RootEx3W (%s) %s.cls %s.brb (fun ρ2 ρ3 τ => cellD %s.C ρ2 ρ3 τ ∧ tubeOut %s ρ2 ρ3 τ)' % (win, inst, inst, cb, dl),
                              '    (treeImgD2 %s cf cb t %s.C) (RootSepD2 %s.smask %s.R %s.qs %s.as) :=' % (inst, cb, inst, rs, inst, inst),
                              '  rootEx3W_of_treeD2R %s %s (by norm_num) (by norm_num) (by norm_num) %s %s.R cf cb t %s.C T' % (qs, dl, inst, rs, cb), '', 'end %s' % mod, '', '#print axioms %s.root' % mod]) + '\n'
    R += [
          'theorem root : RootEx3W (%s) %s.cls %s.brb (cellD %s.C)%s(treeImgD2 %s cf cb t %s.C)' % (win, inst, inst, cb, '\n    ' if r.get('nl') else ' ', inst, cb) + (' ' if r.get('nl') else '\n    ') + '(RootSepD2 %s.smask %s.R %s.qs %s.as) :=' % (inst, rs, inst, inst), '  rootEx3W_of_treeD2 %s %s.R cf cb (%s) %s' % (inst, rs, win, drop),
          '    (hdropP %s (by norm_num) (by norm_num) (by norm_num)) t %s.C T' % (qs, cb), '', 'end %s' % mod, '', '#print axioms %s.root' % mod]
    return '\n'.join(R) + '\n'
