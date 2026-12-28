"""texts.py: the 26 Lean files of one piece. NAMERecV1 holds the numbers (box, 120 tubes, keys for every pair); NAMECh0V1 .. NAMECh11V1 check
ten tubes each; NAMESep0V1 .. NAMESep11V1 check that the tubes are apart, by rows; NAMEV1 joins them to the piece. Only the first holds numbers."""
LAY, K, STEP, ROWS, PRE = 'LAY_n3d8s184', 120, 10, 600, 'PMC1P'
OPTS = 'set_option autoImplicit false\nset_option maxRecDepth 100000\n'
MORE = OPTS + 'set_option maxHeartbeats 0\n\n'
# families of the 120 tubes in the compiled form: five band families, then the third window family, XC, XEL, XEC
FAMILY = [0] * 36 + [1] * 12 + [2] * 12 + [3] * 24 + [4] * 12 + [5] * 6 + [14] * 6 + [11] * 6 + [12] * 6


def names(chart, version):
    """table, module of the table, short list of kinds, its constant"""
    t = 'TabCorn%s%sPMV1' % (version, chart)
    short = 'PMC1.KTCornRF1' if chart == 'R' else 'PMC1.KTCorn%s%s' % (version, chart)
    return 'PMC1.CT.%s.tab_n3d8' % t, 'PMC1.' + t, short, 'PMC1.KS%s.KT_%s' % ({'F1': '', 'F2': '2', 'F3': '3'}[version], chart)


def groups():
    out, cur, n = [], [], 0
    for i in range(K):
        cur.append(i)
        n += K - 1 - i
        if n >= ROWS:
            out.append(cur)
            cur, n = [], 0
    return out + ([cur] if cur else [])


def ch_text(mod, c, chart, version, form):
    ns, rows = PRE + '.' + mod, range(c * STEP, (c + 1) * STEP)
    tab, tabmod, short, KT = names(chart, version)
    s = 'import %s.%sRecV1\nimport %s\n' % (PRE, mod, short)
    if form == 'compiled':
        s += 'import QXC1.CompKBCV1\n' + ''.join('import QXC1.CKPMC1%s%sK%dV1\n' % (version, chart, f) for f in sorted({FAMILY[i] for i in rows}))
    s += '\n%snamespace %s\n\nopen PTM PTMCore1\n\n' % (MORE, ns)
    for i in rows:
        s += 'theorem t%d : chunkBC %s %s (pins %s CS HS) R %d 1 = true := ' % (i, LAY, KT, LAY, i)
        s += 'QXC1.CompK.bc (QXC1.CKPMC1%s%s.K%d.chunk (a := %d) rfl (by decide +kernel))\n\n' % (version, chart, FAMILY[i], i) if form == 'compiled' else 'by decide +kernel\n\n'
    return s + 'end %s\n\n' % ns + ''.join('#print axioms %s.t%d\n' % (ns, i) for i in rows)


def sep_text(mod, g):
    ns, rows = PRE + '.' + mod, groups()[g]
    s = 'import %s.%sRecV1\nimport PTMCore1.LeafCoreV2\nimport SPSP1.D3PTMSepRowsV1\n\n%s' % (PRE, mod, MORE)
    s += 'namespace %s\n\nopen PTM PTMCore1 SPSP1.D3PTM\n\n' % ns
    for i in rows:
        s += 'theorem s%d : sepRB %s (keysOfC %s R) %d KSM %d 1 = true := by decide +kernel\n\n' % (i, LAY, LAY, K, i)
    return s + 'end %s\n\n' % ns + ''.join('#print axioms %s.s%d\n' % (ns, i) for i in rows)


def join_text(mod, root, rec, chart, version):
    ns = PRE + '.' + mod
    tab, tabmod, short, KT = names(chart, version)
    PS, KEYS = '(pins %s CS HS)' % LAY, '(keysOfC %s R)' % LAY
    s = ''.join('import %s.%sCh%dV1\n' % (PRE, mod, c) for c in range(K // STEP)) + ''.join('import %s.%sSep%dV1\n' % (PRE, mod, g) for g in range(len(groups())))
    s += 'import %s\nimport LGB.LeafNbV4\n\n%s' % (tabmod, MORE)
    s += '/-! # %s.%sV1: the corner piece of root %s of %s -/\n\n' % (PRE, mod, root, rec)
    s += 'namespace %s\n\nopen PTM PTMCore1 SPSP1.D3PTM SPSP3.D3PTMB\n\n' % ns
    s += 'theorem c1 : chunkBC %s %s %s R 0 1 = true := t0\n\n' % (LAY, KT, PS)
    for i in range(1, K):
        s += 'theorem c%d : chunkBC %s %s %s R 0 %d = true := @chunkBC_cat %s %s %s R %d 0 1 c%d t%d\n\n' % (i + 1, LAY, KT, PS, i + 1, LAY, KT, PS, i, i, i)
    s += 'theorem hlen : R.length = %d := by decide +kernel\n\n' % K
    s += 'theorem chunk_all : chunkBC %s %s %s R 0 R.length = true := by\n  rw [hlen]\n  exact c%d\n\n' % (LAY, KT, PS, K)
    s += 'theorem tubeU_ok : tubeBC %s %s %s RU = true := by decide +kernel\n\n' % (LAY, KT, PS)
    s += 'theorem side_ok : sideB %s.nK (fun _ => []) R RU = true := by decide +kernel\n\n' % tab
    s += 'theorem menu_ok : menuSideB %s.specM R = true := by decide +kernel\n\n' % tab
    s += 'theorem r0 : sepRB %s %s %d KSM 0 1 = true := s0\n\n' % (LAY, KEYS, K)
    for i in range(1, K):
        s += 'theorem r%d : sepRB %s %s %d KSM 0 %d = true := @sepRB_cat %s %s %d KSM %d 0 1 r%d s%d\n\n' % (i, LAY, KEYS, K, i + 1, LAY, KEYS, K, i, i - 1, i)
    s += 'theorem sep_ok : sepB %s %s (pairsOf R.length KSM) = true := by\n  rw [hlen]\n  exact sepB_pairsOf_of_rows r%d\n\n' % (LAY, KEYS, K - 1)
    s += 'theorem sepS_ok : sepSB %s %s (quadsOf R.length KNM SGM) = true := by decide +kernel\n\n' % (LAY, KEYS)
    s += 'theorem hks_ok : hksBNb2 R KSM KNM SGM %s.ckT %s.xdT = true := by decide +kernel\n\n' % (tab, tab)
    s += 'theorem lay_ok : LayOK %s := ⟨%s_ok, by decide, by decide⟩\n\n' % (LAY, LAY)
    s += 'theorem count_ok : %d ≤ R.length := by\n  rw [hlen]\n  all_goals decide\n\n' % K
    s += 'noncomputable def piece : RGK1.D3G.PieceC (CHTail.LC.LeadCoreS 1) :=\n  LGB.pieceOfTabNb4LB %s lay_ok rfl box_ok rfl R RU side_ok menu_ok chunk_all tubeU_ok rfl KSM KNM SGM sep_ok sepS_ok hks_ok count_ok\n\n' % tab
    return s + 'end %s\n\n' % ns + ''.join('#print axioms %s.%s\n' % (ns, n) for n in ('chunk_all', 'tubeU_ok', 'side_ok', 'menu_ok', 'sep_ok', 'sepS_ok', 'hks_ok', 'piece'))


def hexa(h):
    return '(nathex%% "%s")' % (h[2:] if h.startswith('0x') else h)


def pair(p):
    return '(%s, %s)' % (hexa(p[0]), hexa(p[1]))


def out_term(e):
    if e[0] == 'out':
        return '(.out %d)' % int(e[1])
    return '(.%s %s)' % (e[0], ' '.join(out_term(x) for x in e[1:]))


def test_term(a):
    return '.%s %s' % (a[0], ' '.join(out_term(x) if isinstance(x, (list, tuple)) else str(int(x)) for x in a[1:]))


def tube(r, family=None):
    return '⟨%d, [%s], [%s], [%s], [%s], [%s], [%s]⟩' % (
        int(r['kind']) if family is None else family, ', '.join(map(pair, r['cen'])), ', '.join(str(int(x)) for x in r['rad']),
        ', '.join('[' + ', '.join(map(pair, row)) + ']' for row in r['Y']), ', '.join(map(pair, r['seed'])), ', '.join(map(test_term, r['atoms'])),
        ', '.join('(%s, %s, (nat_lit %d), (nat_lit %d))' % (hexa(q[0]), hexa(q[1]), int(q[2]), int(q[3])) for q in r['keys']))


def rec_text(mod, root, rec, d):
    R = d['roots'][str(root)]
    T = [t['rec'] for t in R['tubes']]
    if len(T) != K or len(R['pairs']) != K * (K - 1) // 2:
        raise SystemExit('%s: %d tubes, %d pairs' % (mod, len(T), len(R['pairs'])))
    ksm, knm, sgm = [[[z] * K for _ in range(K)] for z in ('0', '0', 'false')]
    for i, j, k in R['pairs']:
        ksm[min(i, j)][max(i, j)] = str(k)
    for i, j, k, g in R['quads']:
        knm[min(i, j)][max(i, j)], sgm[min(i, j)][max(i, j)] = str(k), 'true' if g else 'false'
    mat = lambda M: '[' + ',\n  '.join('[' + ', '.join(row) + ']' for row in M) + ']'  # noqa: E731
    s = 'import PTMCore1.RBCoreV2\nimport PTMCore1.LayV1\n\n%s\n' % OPTS
    s += '/-! # %s.%sRecV1: root %s of %s\n%d class records, 1 u-tube record (kind 19). -/\n\nnamespace %s.%s\n\nopen PTM PTMCore1\n\n' % (PRE, mod, root, rec, K, PRE, mod)
    s += 'def CS : List Int := [%s]\n' % ', '.join('(Int.ofNat (nat_lit %d))' % c if c >= 0 else '(Int.negSucc (nat_lit %d))' % (-c - 1) for c in map(int, d['box']['cs']))
    s += 'def HS : List Nat := [%s]\n\n' % ', '.join('(nat_lit %d)' % int(h) for h in d['box']['hs'])
    s += 'theorem box_ok : boxB %s CS HS = true := by decide +kernel\n\nnoncomputable def RU : TubeC := %s\n\n' % (LAY, tube(R['utube'], 19))
    s += ''.join('noncomputable def RC%d : TubeC := %s\n\n' % (i, tube(r)) for i, r in enumerate(T))
    s += 'noncomputable def R : List TubeC := [%s]\n\n' % ', '.join('RC%d' % i for i in range(K))
    return s + 'def KSM : List (List Nat) := %s\n\ndef KNM : List (List Nat) := %s\n\ndef SGM : List (List Bool) := %s\n\nend %s.%s\n' % (mat(ksm), mat(knm), mat(sgm), PRE, mod)
