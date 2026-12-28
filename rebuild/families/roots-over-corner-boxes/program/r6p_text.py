"""r6p_text.py: the four kinds of Lean text of one root of the family WDL1.R6P, written from one record.

A root is one branch of zeros over one corner box of the parameter space.  Its files are
  RS   five rectangles that separate it from the other branches
  LK   (LF in the third edition) the Krawczyk certificates of its leaves, 642 whole numbers each, packed into one number a leaf
  L    the sign and separation checks at the leaves
  RG   the tree of boxes over the corner box, and the theorem `root`

Record (dict):
  form   'v1' | 'v2' | 'v3f'      edition of the writer (plain, private lemmas a leaf, fast check with the plain one behind it); 'v1q' | 'v2q' = 'v1' | 'v2' with the fast check alone
  base   module base name          cbm  module of the cell box          cls  1 | 2      tag  chart       bb  0..3 branch of the family famThr3
  lname  list of the fold boxes    win  the window as text
  box    [lo, hi] corner box (three whole numbers each, scale 2^80)     excl [[lo, hi], ..] corner boxes left to other tiles
  tree   ('cert', k) | ('drop', 0) | ('node', d, m, t1, t2)             rect  five rectangles of four whole numbers
  nz     {k: {'X': (name, lemma), 'S': k1, 'E': (k1, k2, neg)}}         other nonvanishing witnesses at single leaves
  old    leaves that keep the plain check in 'v1q', 'v2q'
  d35, oc  booleans                chunks  [(module of LK/LF, [k, ..]), ..]     lchunks  [(module of L, [k, ..]), ..]     n  number of unknowns
Certificates: cert[k] = (W, P): width and packed number; leafbox[k] = six whole numbers pc - h, pc + h.
"""

SC = 1 << 80
FNS = ('set_option autoImplicit false', 'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0', 'set_option Elab.async false')
KEXP = {'nco0': 4, 'nco0e': 4, 'nco1': 6, 'nco1rB': 6, 'nco2': 4, 'nco2s1': 4}
BRT = '(GPH1.famThr3 ((1 : ℝ) / 64) ((5 : ℝ) / 4))'
PC12 = [
    ('(GPH1.pcNA 1511157274518286468382720 (.var 3))', '(GPH1.pcIA0 (.var 3))'),
    ('(GPH1.pcNA 1511157274518286468382720 (.var 3))', '(GPH1.pcIB0 (.var 3))'),
    ('(GPH1.pcNA 18889465931478580854784 (.var 3))', '(GPH1.pcNB 1511157274518286468382720 (.var 3))'),
    ('(GPH1.pcNB 18889465931478580854784 (.var 3))', 'GPH1.ceOne')]


def icbrt_floor(n):
    if n <= 0:
        return 0 if n == 0 else -icbrt_ceil(-n)
    x = 1 << -(-n.bit_length() // 3)
    while True:
        y = (2 * x + n // (x * x)) // 3
        if y >= x:
            break
        x = y
    return x


def icbrt_ceil(n):
    if n < 0:
        return -icbrt_floor(-n)
    x = icbrt_floor(n)
    return x if x * x * x == n else x + 1


def chart_of_base(kx, lo, hi):
    """box in the chart variables (sig4^(4/k), -mt, v4) that holds the corner box (scale 2^80)"""
    if kx == 4:
        return ([lo[0], -hi[1], lo[2]], [hi[0], -lo[1], hi[2]])
    return ([icbrt_floor(lo[0] ** 2 * SC), -hi[1], lo[2]], [icbrt_ceil(hi[0] ** 2 * SC), -lo[1], hi[2]])


def boxlit(B):
    return '⟨fun t => ([%s] : List Int).getD t 0, fun t => ([%s] : List Int).getD t 0⟩' % (', '.join('(%d)' % v for v in B[0]), ', '.join('(%d)' % v for v in B[1]))


def tree_lean(t):
    if t[0] == 'cert':
        return '(.cert %d)' % t[1]
    if t[0] == 'drop':
        return '(.drop %d)' % t[1]
    return '(.node %d (%d) %s %s)' % (t[1], t[2], tree_lean(t[3]), tree_lean(t[4]))


def tree_certs(t):
    out, st = [], [t]
    while st:
        x = st.pop()
        if x[0] == 'cert':
            out.append(x[1])
        elif x[0] == 'node':
            st += [x[4], x[3]]
    return out


def proof_tree(t, ind, cert):
    pad = '  ' * ind
    if t[0] == 'drop':
        return '%s(by show _ = true; decide +kernel)' % pad
    if t[0] == 'cert':
        return '%s⟨rfl, rfl, rfl, rfl, rfl, rfl, %s, by decide +kernel⟩' % (pad, cert(t[1]))
    return '%s⟨\n%s,\n%s⟩' % (pad, proof_tree(t[3], ind + 1, cert), proof_tree(t[4], ind + 1, cert))


def names(r):
    ns = 'WDL1.R6P'
    return ns + '.RS.' + r['base'], ns + '.RG.' + r['base']


def nc(r):
    return 'noncomputable ' if r['form'] == 'v3f' else ''


def text_RS(r):
    rsm = names(r)[0]
    return '\n'.join(['import C143L1.CheckV1', '', 'namespace %s' % rsm, '', 'open C143L1', '', '%sdef R : Fin 5 → CRect := fun c => ([%s] : List CRect).getD c.val ⟨0, 0, 0, 0⟩' % (
        nc(r), ', '.join('⟨(%d), (%d), (%d), (%d)⟩' % tuple(x) for x in r['rect'])), '', 'end %s' % rsm]) + '\n'


def text_LQ(lk, tag, n, certs, old=()):
    """certificates with the fast check alone ('v1q', 'v2q'); old: places that keep the plain one"""
    ch = 'WGL1.NF.Ch.%s' % tag
    K = ['import FCK1.Ch.%s' % tag, 'import FCK1.Slow', 'import TM2GK.Pack', 'import %s' % ch, '', *FNS, '', 'namespace %s' % lk, '', 'open HA1.GK HA1.GK.TM2', '',
         'def Ws : List Nat := [%s]' % ', '.join(str(w) for w, p in certs), 'def Ps : List Nat := [%s]' % ', '.join('0x%x' % p for w, p in certs), '']
    for j in range(len(certs)):
        K += ['theorem k%d : FCK1.OkD (DofP 3 %d (Ws.getD %d 0) %s.F (Ps.getD %d 0)) :=' % (j, n, j, ch, j), '  FCK1.okD_of_SDK2 (SDKraw1.kcheckSDK2_of_v9 (by decide +kernel))' if j in old else '  FCK1.Ch.%s.ok _ rfl rfl (fun _ => rfl) (by decide +kernel)' % tag, '']
    return '\n'.join(K + ['end %s' % lk]) + '\n'


def text_LK(lk, tag, n, certs):
    """plain certificates (first and second edition)"""
    ch = 'WGL1.NF.Ch.%s' % tag
    K = ['import SDKraw1.KrawSDK9V1', 'import TM2GK.Pack', 'import %s' % ch, '', *FNS, '', 'namespace %s' % lk, '', 'open HA1.GK HA1.GK.TM2', '',
         'def Ws : List Nat := [%s]' % ', '.join(str(w) for w, p in certs), 'def Ps : List Nat := [%s]' % ', '.join('0x%x' % p for w, p in certs), '']
    for j in range(len(certs)):
        K += ['theorem k%d : SDKraw1.kcheckSDK2 (DofP 3 %d (Ws.getD %d 0) %s.F (Ps.getD %d 0)) = true :=' % (j, n, j, ch, j), '  SDKraw1.kcheckSDK2_of_v9 (by decide +kernel)', '']
    return '\n'.join(K + ['end %s' % lk]) + '\n'


def text_LF(lk, tag, n, certs):
    """certificates with the fast check first and the plain one behind it (third edition)"""
    ch = 'WGL1.NF.Ch.%s' % tag
    K = ['import FCK1.Ch.%s' % tag, 'import FCK1.Slow', 'import TM2GK.Pack', 'import %s' % ch, '', *FNS, '', 'namespace %s' % lk, '', 'open HA1.GK HA1.GK.TM2', '',
         'noncomputable def Ws : List Nat := [%s]' % ', '.join(str(w) for w, p in certs), 'noncomputable def Ps : List Nat := [%s]' % ', '.join('0x%x' % p for w, p in certs), '']
    for j in range(len(certs)):
        K += ['theorem k%d : FCK1.OkD (DofP 3 %d (Ws.getD %d 0) %s.F (Ps.getD %d 0)) := by' % (j, n, j, ch, j), '  first', '  | refine FCK1.Ch.%s.ok _ rfl rfl (fun _ => rfl) ?_' % tag,
              '    decide +kernel', '  | refine FCK1.okD_of_SDK2 (SDKraw1.kcheckSDK2_of_v9 ?_)', '    decide +kernel', '']
    return '\n'.join(K + ['end %s' % lk]) + '\n'


def params(r):
    (a, b), t = r['box'], []
    return ' '.join('(C143L1.qv (%d))' % x for x in (a[0], b[0], a[1], b[1], a[2], b[2]))


def text_L(r, lm, ks, leafbox):
    """side checks of the leaves ks"""
    rsm, tag, nz, form = names(r)[0], r['tag'], r['nz'], r['form']
    where = {k: (lk, j) for lk, c in r['chunks'] for j, k in enumerate(c)}
    lks = []
    for k in ks:
        if where[k][0] not in lks:
            lks.append(where[k][0])
    p, ch, d = params(r), 'WGL1.NF.Ch.%s' % tag, nc(r)
    inst = '(WGL1.NF.FamY.%s.chartAp %s)' % (tag, p)
    pc1, pc2 = PC12[r['bb']]
    L = ['import WDL1.LeafChkW', 'import GPH1.FamThr3V1'] + (['import GPH1.NzAltV2'] if any(k in nz for k in ks) else []) + ['import %s' % x for x in lks] + [
        'import %s' % rsm, 'import WGL1.NF.FamY.%s' % tag, '', *FNS, '', 'namespace %s' % lm, '', 'open HA1.GK HA1.GK.TM2 C143L1 WDL1', '',
        '%sdef CBs : List (List Int) := [%s]' % (d, ', '.join('[' + ', '.join('(%d)' % v for v in leafbox[k]) + ']' for k in ks)),
        '%sdef loOf (k : Nat) : Nat → Int := fun t => (CBs.getD k []).getD t 0' % d, '%sdef hiOf (k : Nat) : Nat → Int := fun t => (CBs.getD k []).getD (t + 3) 0' % d, '']
    for j, k in enumerate(ks):
        lk, i = where[k]
        ov = nz.get(k, {})
        e = '(GPH1.prodCE %d %d %s 4 6)' % (ov['E'][0], ov['E'][1], 'true' if ov['E'][2] else 'false') if 'E' in ov else inst + '.nzE'
        s = 'GPH1.ceOne' if r['d35'] else ('(GPH1.linCE %d 5)' % ov['S'] if 'S' in ov else inst + '.nzS')
        x = ov['X'][0] if 'X' in ov else inst + '.nzX'
        L += ['theorem c%d : leafChkG (DofP 3 %d (%s.Ws.getD %d 0) %s.F (%s.Ps.getD %d 0)) (loOf %d) (hiOf %d) %s.R %s.mask %s %s %s.nzA %s %s %s %s.sN %s.sD = true := by' % (
            j, r['n'], lk, i, ch, lk, i, j, j, rsm, inst, pc1, pc2, inst, e, s, x, inst, inst), '  decide +kernel', '']
    return '\n'.join(L + ['end %s' % lm]) + '\n'


def text_RG(r):
    rsm, rgm = names(r)
    tag, nz, form, bb, cls, cbm, win, d35 = r['tag'], r['nz'], r['form'], r['bb'], r['cls'], r['cbm'], r['win'], r['d35']
    fast, plain, old = form in ('v3f', 'v1q', 'v2q'), form in ('v1', 'v1q'), r.get('old', ())
    R, p, ch = rsm + '.R', params(r), 'WGL1.NF.Ch.%s' % tag
    kx = KEXP[tag[2:]]
    lkof = {k: (lk, j) for lk, c in r['chunks'] for j, k in enumerate(c)}
    lof = {k: (lm, j) for lm, c in r['lchunks'] for j, k in enumerate(c)}
    used = sorted(set(tree_certs(r['tree'])))
    P0 = '(WGL1.NF.FamY.%s.fam %s)' % (tag, p)
    El = '[%s]' % ', '.join(boxlit(B) for B in r['excl'])
    Q = '(fun ρ2 ρ3 τ => A2FB1.PF.PFold %s ρ2 ρ3 τ ∨ GPH1.InCornList %s ρ2 ρ3 τ ∨ ρ2 ≤ 20)' % (r['lname'], El)
    P = '(GPH1.restrictFam %s %s)' % (P0, Q)
    b0 = '(WGL1.NF.FamY.%s.chartAp %s)' % (tag, p)
    b1 = '(GPH1.MixChartG.restrictQ %s %s)' % (b0, Q)

    def wrap(g):
        x = '(GPH1.R6PX3.%s.wrapP %s (GPH1.R6PX3.%s.ha2_base %s) %d)' % (tag, g, tag, p, bb)
        return '(GPH1.D35Bridge.wrapD35_%s %s %s %s rfl (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl)' % (tag[:2], p, Q, x) if d35 else x
    inst = wrap(b1)

    def leaf(k):
        g, ov = b1, nz.get(k, {})
        if 'X' in ov:
            g = '(GPH1.MixChartG.withNz %s %s (%s _ rfl))' % (g, ov['X'][0], ov['X'][1])
        if 'S' in ov:
            g = '(GPH1.MixChartG.withNzS %s (GPH1.linCE %d 5) (GPH1.nzS_of_lin _ %d 5 rfl))' % (g, ov['S'], ov['S'])
        if 'E' in ov:
            a, b, ng = ov['E'][0], ov['E'][1], 'true' if ov['E'][2] else 'false'
            g = '(GPH1.MixChartG.withNzE %s (GPH1.prodCE %d %d %s 4 6) (GPH1.nzE_of_prod _ %d %d %s 4 6 rfl))' % (g, a, b, ng, a, b, ng)
        return wrap(g)
    M = '(GPH1.R6PX3.%s.pfxwM %s %s %s)' % (tag, p, r['lname'], El)
    if r['oc']:
        Y = 'WGL1.NF.FamY.%s' % tag
        cv = ' ρ2 ρ3 τ h2 (WGL1.cornM_nonneg ρ2 ρ3 h2 h12) (WGL1.cornV_nonneg ρ2 τ h2 hτ)'
        M = ('(GPH1.addOutCellY %d %s %s (%s.hR2 %s) (%s.hR3 %s) (GPH1.R6PX3.%s.htau\' %s) (fun ρ2 ρ3 τ h2 h3 h19 hτ h1 h12 hreg => ⟨%s.alg2%s, %s.alg3%s, %s.algT%s⟩) %s)'
             % (kx, P0, Q, Y, p, Y, p, tag, p, Y, cv, Y, cv, Y, cv, M))
    mods = []
    for k in used:                                   # order of the imports: chunk by chunk, certificates before checks (third edition: all certificates first)
        for m in ((lkof[k][0],) if form == 'v3f' else (lkof[k][0], lof[k][0])):
            if m not in mods:
                mods.append(m)
    if form == 'v3f':
        for k in used:
            if lof[k][0] not in mods:
                mods.append(lof[k][0])
    G = (['import FCK1.Leaf'] if fast else []) + (['import GPH1.D35BridgeV1'] if d35 else []) + (['import GPH1.OutCellYV1'] if r['oc'] else []) + [
        'import GPH1.R6PX3.%s' % tag, 'import A2FB1.PFoldBoxesV1', 'import %s' % cbm, 'import %s' % rsm] + ['import %s' % m for m in mods] + [
        '', *FNS, '', 'namespace %s' % rgm, '', 'open HA1.GK HA1.GK.TM2 L8B.F1.Iv RCLOC RCLOC.EdgeW C143L1 GBQ1E1C WCC1 WDL1 WT1L', '']
    G += ['noncomputable def t : STree := %s' % tree_lean(r['tree']), 'noncomputable def cf : Nat → KDataT']
    G += ['  | %d => DofP 3 %d (%s.Ws.getD %d 0) %s.F (%s.Ps.getD %d 0)' % (k, r['n'], lkof[k][0], lkof[k][1], ch, lkof[k][0], lkof[k][1]) for k in used] + ['  | _ => DofP 3 %d 0 %s.F 0' % (r['n'], ch)]
    G += ['noncomputable def cb : Nat → LBoxK'] + ['  | %d => ⟨%s.loOf %d, %s.hiOf %d⟩' % (k, lof[k][0], lof[k][1], lof[k][0], lof[k][1]) for k in used] + ['  | _ => ⟨fun _ => 0, fun _ => 0⟩']
    chty = 'GPH1.D35Bridge.MixChartGPD35' if d35 else 'WT1L.MixChartGP'
    if plain:
        c0 = inst
        if nz:
            G += ['noncomputable def Chs : Nat → %s %s' % (chty, P)] + ['  | %d => %s' % (k, leaf(k)) for k in sorted(nz)] + ['  | _ => %s' % inst]
        CHS = 'Chs' if nz else '(fun _ => %s)' % inst
    else:
        c0 = 'ch0'
        G += ['noncomputable def ch0 : %s %s := %s' % (chty, P, inst)]
        if nz:
            G += ['noncomputable def Chs : Nat → %s %s' % (chty, P)] + ['  | %d => %s' % (k, leaf(k)) for k in sorted(nz)] + ['  | _ => ch0']
        CHS = 'Chs' if nz else '(fun _ => ch0)'
    at = (lambda k: '(Chs %d)' % k) if nz else (lambda k: c0)
    if plain:
        def cert(k):
            return ('FCK1.leafOKGP_of_okD' if fast and k not in old else 'GPH1.leafOKGP_of_SDK2') + ' %s (cf %d) rfl rfl (fun _ => rfl) %s.k%d (cb %d) %s %s.c%d' % (at(k), k, lkof[k][0], lkof[k][1], k, R, lof[k][0], lof[k][1])
    else:
        ty = 'GPH1.D35Bridge.LeafOKGPD35' if d35 else 'WT1L.LeafOKGP'
        lem = ('FCK1.leafOKGPD35_of_okD' if d35 else 'FCK1.leafOKGP_of_okD') if fast else ('GPH1.D35Bridge.leafOKGPD35_of_SDK2' if d35 else 'GPH1.leafOKGP_of_SDK2')
        G += ['private theorem lf_%d : %s %s %s (cf %d) (cb %d) := %s %s (cf %d) rfl rfl (fun _ => rfl) %s.k%d (cb %d) %s %s.c%d' % (
            k, ty, at(k), R, k, k, lem if k not in old else 'GPH1.D35Bridge.leafOKGPD35_of_SDK2' if d35 else 'GPH1.leafOKGP_of_SDK2', at(k), k, lkof[k][0], lkof[k][1], k, R, lof[k][0], lof[k][1]) for k in used]

        def cert(k):
            return 'lf_%d' % k
    G += ['%sdef Btop : LBoxK := %s' % (nc(r), boxlit(chart_of_base(kx, *r['box']))), '', 'theorem hI : %s.imgOK %s.C Btop = true := by decide +kernel' % (P, cbm), '']
    sep = '%s.mask %s.qs %s.as' % (c0, c0, c0)
    G += ['theorem T : %s %s %s %s.C %d %s %d %s %s %s cf cb t Btop :=' % ('GPH1.D35Bridge.TreeOKCPD35' if d35 else 'GPH1.TreeOKCP2', P, M, cbm, cls, BRT, bb, sep, CHS, R),
          proof_tree(r['tree'], 1, cert), '']
    G += ['theorem root : %s (%s) %d %s %d (fun ρ2 ρ3 τ => cellD %s.C ρ2 ρ3 τ ∧ %s.reg ρ2 ρ3 τ)' % ('GPH1.D35Bridge.RootEx3P_D35' if d35 else 'WT1L.RootEx3P', win, cls, BRT, bb, cbm, P),
          '    (%s %s %s cf cb t) (RootSepD2 %s.mask %s %s.qs %s.as) :=' % ('GPH1.D35Bridge.treeImgCPD35' if d35 else 'WT1L.treeImgCP', P, CHS, c0, R, c0, c0),
          '  %s %s %s %d %s %d %s %s %s cf cb (%s) (wcDiagP_19 _ _ _) %s.C Btop hI t T' % ('GPH1.D35Bridge.rootEx3P_D35_of_treeCP2' if d35 else 'GPH1.rootEx3P_of_treeCP2', P, M, cls, BRT, bb, sep, CHS, R, win, cbm),
          '', 'end %s' % rgm, '', '#print axioms %s.root' % rgm]
    return '\n'.join(G) + '\n'
