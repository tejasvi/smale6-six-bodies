"""The Lean files of one leaf (one box of the three parameters, one of the two near roots), 120 tubes a leaf:
  <leaf>RecV1    the record: the box, 120 tubes and the tube of the first unknown, the tables of the pairs
  <leaf>Ch<c>V1  the tube test for the tubes of block c, decided by the kernel
  <leaf>Sep<g>V1 the tubes of the rows of group g are apart from all later ones, decided by the kernel
  <leaf>V1       everything joined: the regular family of the box and the piece with its 120 solutions
A test of a block is stated in one of three forms (C: the plain test, U and V: two faster evaluations of the same test, carried over to the plain one in the last file)."""
PFX, LAY, LAYMOD, K, SEPP = 'NPGC1L', 'LAY_n3d8s184', 'PTMCore1.LayV1', 120, 600
# chart -> namespace of its table of equations, module that holds it
TABLES = {'T': ('NPGC1.TabCT2', 'NPGC1.TabCT2V1'), 'M': ('NPGC1.TabCM', 'NPGC1.TabCMV1'), 'M4': ('NPGC1.TabCM4', 'NPGC1.TabCM4V1'), 'S4': ('NPGC1.TabCS4', 'NPGC1.TabCS4V1'),
          'Tm': ('NPGC1.TabCT2MM', 'NPGC1.TabCT2MMV1'), 'M4m': ('NPGC1.TabCM4MM', 'NPGC1.TabCM4MMV1'), 'S4m': ('NPGC1.TabCS4MM', 'NPGC1.TabCS4MMV1'),
          'M4w': ('NPGC1.TabCM4MMV2', 'NPGC1.TabCM4MMV2'), 'S4w': ('NPGC1.TabCS4MMV2', 'NPGC1.TabCS4MMV2'), 'Tp': ('NPGC1.TabCT2MP3', 'NPGC1.TabCT2MPV3')}
OPT = 'set_option autoImplicit false\nset_option maxRecDepth 100000\n'
def ns(leaf): return '%s.D3PTMT.%s' % (PFX, leaf)
def chunks(ch): return [(a, min(ch, K - a)) for a in range(0, K, ch)]
def groups():
    out, cur, cnt = [], [], 0
    for i in range(K):
        cur.append(i); cnt += K - 1 - i
        if cnt >= SEPP: out.append(cur); cur, cnt = [], 0
    return out + [cur] if cur else out
FORM = {'C': ('', 'chunkBC'), 'U': ('import FPTM.ChunkV1\n', 'FPTM.chunkBU'), 'V': ('import FPTM.EvalV1\nimport FPTMD.ChunkV1\n', 'FPTMD.chunkBV')}
def ch_text(leaf, c, ch, tab, form):
    a, k = chunks(ch)[c]; t, tm = TABLES[tab]; imp, test = FORM[form]; n = ns(leaf)
    s = 'import %s.%sRecV1\nimport %s\n%s\n%sset_option maxHeartbeats 0\n\nnamespace %s\n\nopen PTM PTMCore1\n\n' % (PFX, leaf, tm, imp, OPT, n)
    for i in range(a, a + k): s += 'theorem t%d : %s %s %s.KT (pins %s CS HS) R %d 1 = true := by decide +kernel\n\n' % (i, test, LAY, t, LAY, i)
    return s + 'end %s\n\n' % n + ''.join('#print axioms %s.t%d\n' % (n, i) for i in range(a, a + k))
def sep_text(leaf, g):
    n = ns(leaf); rows = groups()[g]
    s = 'import %s.%sRecV1\nimport PTMCore1.LeafCoreV2\nimport SPSP1.D3PTMSepRowsV1\n\n%sset_option maxHeartbeats 0\n\nnamespace %s\n\nopen PTM PTMCore1 SPSP1.D3PTM\n\n' % (PFX, leaf, OPT, n)
    for i in rows: s += 'theorem s%d : sepRB %s (keysOfC %s R) %d KSM %d 1 = true := by decide +kernel\n\n' % (i, LAY, LAY, K, i)
    return s + 'end %s\n\n' % n + ''.join('#print axioms %s.s%d\n' % (n, i) for i in rows)
def top_text(leaf, ch, tab, forms, last, root, rec):
    """forms: one letter a block; last: C, U or V, the form of the last file itself, or A: as C, but the axioms of every theorem are printed; rec: name of the record in the head"""
    every = last == 'A'; last = 'C' if every else last
    t = TABLES[tab][0]; n = ns(leaf); PS = '(pins %s CS HS)' % LAY; KT = t + '.KT'; T = t + '.tab_n3d8'; KEYS = '(keysOfC %s R)' % LAY; carry = {'U': 'FPTM.chunkBC_of_U', 'V': 'FPTMD.chunkBC_of_V'}
    tube = lambda i: 't%d' % i if forms[i // ch] == 'C' else '(%s t%d)' % (carry[forms[i // ch]], i)
    s = ''.join('import %s.%sCh%dV1\n' % (PFX, leaf, c) for c in range(len(chunks(ch)))) + ''.join('import %s.%sSep%dV1\n' % (PFX, leaf, g) for g in range(len(groups())))
    s += 'import NPGC1.LeafNBGSV2\n' + {'C': '', 'U': 'import FPTM.EvalSoundV1\n', 'V': 'import FPTM.EvalSoundV1\nimport FPTMD.ChunkSoundV1\n'}[last] + '\n%sset_option maxHeartbeats 0\n\n' % OPT
    s += '/-! # %s.%sV1 (gen/emit_tab_leaf_v9.py): the cs2 piece of far root %s of %s -/\n\nnamespace %s\n\nopen PTM PTMCore1 SPSP1.D3PTM\n\n' % (PFX, leaf, root, rec, n)
    s += 'theorem c1 : chunkBC %s %s %s R 0 1 = true := %s\n\n' % (LAY, KT, PS, tube(0))
    for i in range(1, K): s += 'theorem c%d : chunkBC %s %s %s R 0 %d = true := @chunkBC_cat %s %s %s R %d 0 1 c%d %s\n\n' % (i + 1, LAY, KT, PS, i + 1, LAY, KT, PS, i, i, tube(i))
    s += 'theorem hlen : R.length = %d := by decide +kernel\n\ntheorem chunk_all : chunkBC %s %s %s R 0 R.length = true := by\n  rw [hlen]\n  exact c%d\n\n' % (K, LAY, KT, PS, K)
    s += 'theorem tubeU_ok : tubeBC %s %s (pins %s CS HS) RU = true := %s\n\n' % (LAY, KT, LAY, {'C': 'by decide +kernel', 'U': 'FPTM.tubeBC_of_U (by decide +kernel)', 'V': 'FPTMD.tubeBC_of_V (by decide +kernel)'}[last])
    s += 'theorem side_ok : sideB %s.nK (fun _ => []) R RU = true := by decide +kernel\n\ntheorem menu_ok : menuSideB %s.specM R = true := by decide +kernel\n\n' % (T, T)
    s += 'theorem r0 : sepRB %s %s %d KSM 0 1 = true := s0\n\n' % (LAY, KEYS, K)
    for i in range(1, K): s += 'theorem r%d : sepRB %s %s %d KSM 0 %d = true := @sepRB_cat %s %s %d KSM %d 0 1 r%d s%d\n\n' % (i, LAY, KEYS, K, i + 1, LAY, KEYS, K, i, i - 1, i)
    s += 'theorem sep_ok : sepB %s %s (pairsOf R.length KSM) = true := by\n  rw [hlen]\n  exact sepB_pairsOf_of_rows r%d\n\n' % (LAY, KEYS, K - 1)
    s += 'theorem sepS_ok : sepSB %s (keysOfC %s R) (quadsOf R.length KNM SGM) = true := by decide +kernel\n\n' % (LAY, LAY)
    s += 'theorem hks_ok : hksBNX R KSM KNM SGM %s.xdT = true := by decide +kernel\n\ntheorem hksc_ok : NPGC1.GlueS.hkscB R KSM %s.ncT = true := by decide +kernel\n\n' % (T, T)
    s += 'theorem lay_ok : LayOK %s := ⟨%s_ok, by decide, by decide⟩\n\n' % (LAY, LAY); arg = '%s lay_ok rfl box_ok rfl R RU side_ok menu_ok chunk_all tubeU_ok rfl KSM KNM SGM sep_ok sepS_ok hks_ok hksc_ok' % T
    s += '/-- the count-free regular family over the corner chart system of the table -/\nnoncomputable def reg :=\n  NPGC1.GlueS.regOfTabNBGS2 %s\n\n' % arg
    s += 'theorem count_ok : 120 ≤ R.length := by\n  rw [hlen]\n  all_goals decide\n\nnoncomputable def piece : RGK1.D3G.PieceC (CHTail.LC.LeadCoreS 1) :=\n  NPGC1.GlueS.pieceOfTabNBGS2 %s count_ok\n\nend %s\n\n' % (arg, n)
    names = ['c%d' % i for i in range(1, K + 1)] + 'hlen chunk_all tubeU_ok side_ok menu_ok'.split() + ['r%d' % i for i in range(K)] + 'sep_ok sepS_ok hks_ok hksc_ok lay_ok reg count_ok piece'.split()
    return s + ''.join('#print axioms %s.%s\n' % (n, x) for x in names if every) + ''.join('#print axioms %s.%s\n' % (n, x) for x in ('chunk_all', 'tubeU_ok', 'side_ok', 'sep_ok', 'sepS_ok', 'hks_ok', 'piece', 'reg', 'hksc_ok') if not every)
def tube_text(r):
    """one tube: kind, centre polynomials, radii, inverse derivative, start values (none), kill atoms, keys"""
    hx = lambda h: '(nathex%% "%s")' % (h[2:] if h.startswith('0x') else h); pr = lambda p: '(%s, %s)' % (hx(p[0]), hx(p[1])); ls = lambda f, x: '[' + ', '.join(f(y) for y in x) + ']'
    def ke(e): return '(.out %d)' % int(e[1]) if e[0] == 'out' else '(.conj %s)' % ke(e[1]) if e[0] == 'conj' else '(.mul %s %s)' % (ke(e[1]), ke(e[2]))
    def ka(a):
        t = a[0]
        if t == 'ge': return '.ge %s %d' % (ke(a[1]), int(a[2]))
        if t == 'lt': return '.lt %s %s %d %d' % (ke(a[1]), ke(a[2]), int(a[3]), int(a[4]))
        if t in ('imNe', 'reNeg', 'reNegS'): return '.%s %s' % (t, ke(a[1]))
        assert t == 'ltQ', t; return '.ltQ %s %s %d %d %d' % (ke(a[1]), ke(a[2]), int(a[3]), int(a[4]), int(a[5]))
    key = lambda q: '(%s, %s, (nat_lit %d), (nat_lit %d))' % (hx(q[0]), hx(q[1]), int(q[2]), int(q[3]))
    return '⟨%d, %s, %s, %s, %s, %s, %s⟩' % (int(r['kind']), ls(pr, r['cen']), ls(lambda x: str(int(x)), r['rad']), ls(lambda w: ls(pr, w), r['Y']), ls(pr, r.get('seed') or []), ls(ka, r.get('atoms') or []), ls(key, r.get('keys') or []))
def rec_text(leaf, root, rec, edition, box, R):
    """box: centre and half width of the three parameters as integers (unit 2^-60); R: the finished tubes of one near root; edition: 1 or 2, two ways to write the definitions of the tables"""
    T = [t['rec'] for t in R['tubes']]; assert len(T) == K, len(T); ksm = [[0] * K for _ in range(K)]; knm = [[0] * K for _ in range(K)]; sgm = [[False] * K for _ in range(K)]
    for i, j, k in R['pairs']: ksm[min(i, j)][max(i, j)] = int(k)
    for i, j, k, s in R['quads']: knm[min(i, j)][max(i, j)] = int(k); sgm[min(i, j)][max(i, j)] = bool(s)
    assert len(R['pairs']) == K * (K - 1) // 2; mat = lambda M, f: '[' + ',\n  '.join('[' + ', '.join(f(x) for x in r) + ']' for r in M) + ']'; nc = 'noncomputable ' if edition == 2 else ''; n = ns(leaf); cs, hs = box
    s = 'import PTMCore1.RBCoreV2\nimport %s\n\n%s\n/-! # %s.%sRecV1 (gen/emit_tab_leaf_v8.py): far root %s of %s\n%d class records, 1 u-tube record. -/\n\nnamespace %s\n\nopen PTM PTMCore1\n\n' % (LAYMOD, OPT, PFX, leaf, root, rec, K, n)
    ls = lambda f, x: '[' + ', '.join(f(y) for y in x) + ']'
    s += nc + 'def CS : List Int := %s\n' % ls(lambda c: '(Int.ofNat (nat_lit %d))' % c if c >= 0 else '(Int.negSucc (nat_lit %d))' % (-c - 1), cs) + nc + 'def HS : List Nat := %s\n\n' % ls(lambda h: '(nat_lit %d)' % h, hs)
    s += 'theorem box_ok : boxB %s CS HS = true := by decide +kernel\n\nnoncomputable def RU : TubeC := %s\n\n' % (LAY, tube_text(R['utube'])) + ''.join('noncomputable def RC%d : TubeC := %s\n\n' % (i, tube_text(r)) for i, r in enumerate(T))
    s += 'noncomputable def R : List TubeC := [%s]\n\n' % ', '.join('RC%d' % i for i in range(K))
    return s + nc + 'def KSM : List (List Nat) := %s\n\n' % mat(ksm, str) + nc + 'def KNM : List (List Nat) := %s\n\n' % mat(knm, str) + nc + 'def SGM : List (List Bool) := %s\n\nend %s\n' % (mat(sgm, lambda b: 'true' if b else 'false'), n)
