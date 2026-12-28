"""writes the Lean texts of one box of the twelve solutions, for the charts of the strip"""
import json, os, sys

def hexlit(h):
    h = h[2:] if h.startswith('0x') else h
    return '(nathex%% "%s")' % h

def pair(p):
    return '(%s, %s)' % (hexlit(p[0]), hexlit(p[1]))

def ke(e):
    t = e[0]
    if t == 'out':
        return '(.out %d)' % int(e[1])
    if t == 'conj':
        return '(.conj %s)' % ke(e[1])
    if t == 'mul':
        return '(.mul %s %s)' % (ke(e[1]), ke(e[2]))
    raise ValueError('KE ' + repr(e))

def ka(a):
    t = a[0]
    if t == 'ge':
        return '.ge %s %d' % (ke(a[1]), int(a[2]))
    if t == 'lt':
        return '.lt %s %s %d %d' % (ke(a[1]), ke(a[2]), int(a[3]), int(a[4]))
    if t == 'imNe':
        return '.imNe %s' % ke(a[1])
    if t == 'reNeg':
        return '.reNeg %s' % ke(a[1])
    if t == 'reNegS':
        return '.reNegS %s' % ke(a[1])
    if t == 'ltQ':
        return '.ltQ %s %s %d %d %d' % (ke(a[1]), ke(a[2]), int(a[3]), int(a[4]), int(a[5]))
    raise ValueError('KA ' + repr(a))

def key(q):
    return '(%s, %s, (nat_lit %d), (nat_lit %d))' % (hexlit(q[0]), hexlit(q[1]), int(q[2]), int(q[3]))

def tubec(r):
    cen = '[' + ', '.join(pair(p) for p in r['cen']) + ']'
    rad = '[' + ', '.join(str(int(x)) for x in r['rad']) + ']'
    Y = '[' + ', '.join('[' + ', '.join(pair(p) for p in row) + ']' for row in r['Y']) + ']'
    seed = '[' + ', '.join(pair(p) for p in (r.get('seed') or [])) + ']'
    atoms = '[' + ', '.join(ka(a) for a in (r.get('atoms') or [])) + ']'
    keys = '[' + ', '.join(key(q) for q in (r.get('keys') or [])) + ']'
    return '⟨%d, %s, %s, %s, %s, %s, %s⟩' % (int(r['kind']), cen, rad, Y, seed, atoms, keys)

def write_new(path, text):
    if os.path.exists(path):
        sys.exit('refusing to overwrite ' + path)
    with open(path, 'w') as f:
        f.write(text)
    print('WROTE', path, len(text))

def main():
    (js, root, mod, kind, tab, tabmod, KT, LAY, laymod, ch, test, okz) = sys.argv[1:13]
    sepp = int(sys.argv[13]) if len(sys.argv) > 13 else 600
    ch = int(ch); test = test == '1'
    d = json.load(open(js))
    R = d['roots'][root]
    tubes = [t['rec'] for t in R['tubes']]
    K = len(tubes)
    cs = [int(x) for x in d['box']['cs']]; hs = [int(x) for x in d['box']['hs']]
    PFX = os.environ.get('EMIT_PFX', 'SPSNH1')
    ns = PFX + '.D3PTMT.' + mod
    base = os.environ['EMIT_BASE']
    assert base.endswith('/') and os.path.isdir(base), base
    ksm = [[0] * K for _ in range(K)]; knm = [[0] * K for _ in range(K)]; sgm = [[False] * K for _ in range(K)]
    seen = set()
    for (i, j, k) in R.get('pairs') or []:
        i, j = min(i, j), max(i, j)
        ksm[i][j] = int(k); seen.add((i, j))
    for q in R.get('quads') or []:
        i, j, k, sg = q
        i, j = min(i, j), max(i, j)
        knm[i][j] = int(k); sgm[i][j] = bool(sg)
    missing = [(i, j) for i in range(K) for j in range(i + 1, K) if (i, j) not in seen]
    if missing:
        sys.exit('pairs missing: %d, first %r' % (len(missing), missing[:5]))
    mat = lambda M, f: '[' + ',\n  '.join('[' + ', '.join(f(x) for x in row) + ']' for row in M) + ']'
    src = 'import PTMCore1.RBCoreV2\nimport %s\n\nset_option autoImplicit false\nset_option maxRecDepth 100000\n\n' % laymod
    src += '/-! # %s.%sRecV1 (spsNearH1 gen/emit_tab_leaf_ns_v2.py): far root %s of %s\n%d class records, 1 u-tube record. -/\n\n' % (PFX, mod, root, os.path.basename(js), K)
    src += 'namespace %s\n\nopen PTM PTMCore1\n\n' % ns
    src += 'def CS : List Int := [%s]\n' % ', '.join('(Int.ofNat (nat_lit %d))' % c if c >= 0 else '(Int.negSucc (nat_lit %d))' % (-c - 1) for c in cs)
    src += 'def HS : List Nat := [%s]\n\n' % ', '.join('(nat_lit %d)' % h for h in hs)
    src += 'theorem box_ok : boxB %s CS HS = true := by decide +kernel\n\n' % LAY
    src += 'noncomputable def RU : TubeC := %s\n\n' % tubec(R['utube'])
    for i, r in enumerate(tubes):
        src += 'noncomputable def RC%d : TubeC := %s\n\n' % (i, tubec(r))
    src += 'noncomputable def R : List TubeC := [%s]\n\n' % ', '.join('RC%d' % i for i in range(K))
    src += 'def KSM : List (List Nat) := %s\n\n' % mat(ksm, str)
    src += 'def KNM : List (List Nat) := %s\n\n' % mat(knm, str)
    src += 'def SGM : List (List Bool) := %s\n\n' % mat(sgm, lambda b: 'true' if b else 'false')
    src += 'end %s\n' % ns
    write_new(base + mod + 'RecV1.lean', src)
    chunks = [(a, min(ch, K - a)) for a in range(0, K, ch)]
    for c, (a, k) in enumerate(chunks):
        s = 'import %s.%sRecV1\nimport %s\n\nset_option autoImplicit false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n' % (PFX, mod, tabmod)
        s += 'namespace %s\n\nopen PTM PTMCore1\n\n' % ns
        for i in range(a, a + k):
            s += 'theorem t%d : chunkBC %s %s (pins %s CS HS) R %d 1 = true := by decide +kernel\n\n' % (i, LAY, KT, LAY, i)
        s += 'end %s\n\n' % ns
        for i in range(a, a + k):
            s += '#print axioms %s.t%d\n' % (ns, i)
        write_new(base + mod + 'Ch%dV1.lean' % c, s)
    groups, cur, cnt = [], [], 0
    for i in range(K):
        cur.append(i)
        cnt += K - 1 - i
        if cnt >= sepp:
            groups.append(cur); cur, cnt = [], 0
    if cur:
        groups.append(cur)
    for g, rows in enumerate(groups):
        s = 'import %s.%sRecV1\nimport PTMCore1.LeafCoreV2\nimport SPSP1.D3PTMSepRowsV1\n\nset_option autoImplicit false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n' % (PFX, mod)
        s += 'namespace %s\n\nopen PTM PTMCore1 SPSP1.D3PTM\n\n' % ns
        for i in rows:
            s += 'theorem s%d : sepRB %s (keysOfC %s R) %d KSM %d 1 = true := by decide +kernel\n\n' % (i, LAY, LAY, K, i)
        s += 'end %s\n\n' % ns
        for i in rows:
            s += '#print axioms %s.s%d\n' % (ns, i)
        write_new(base + mod + 'Sep%dV1.lean' % g, s)
    s = ''.join('import %s.%sCh%dV1\n' % (PFX, mod, c) for c in range(len(chunks)))
    s += ''.join('import %s.%sSep%dV1\n' % (PFX, mod, g) for g in range(len(groups)))
    s += ({'pt2': 'import SPSP1.D3PTMLeafV3PT2\n', 'near': 'import SPSP1.D3PTMLeafNV1\n', 'nearx': 'import SPSP1.D3PTMLeafNV2\n', 'nears': 'import SPSNH1.D3PTMLeafNsV1\n', 'nearxs': 'import SPSNH1.D3PTMLeafNXsV1\n', 'e2s': 'import SPSNH1.D3PTMLeafNsEV1\n', 'e2sc': 'import SPSNH1.D3PTMLeafNsEcV1\n', 'e2g': 'import SPSNH1.D3PTMLeafNBGEcXV1\n'}.get(kind, 'import SPSP1.D3PTMLeafV3\n')) + '\nset_option autoImplicit false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n'
    s += '/-! # %s.%sV1 (spsNearH1 gen/emit_tab_leaf_ns_v2.py): the %s piece of far root %s of %s%s -/\n\n' % (PFX, mod, kind, root, os.path.basename(js), ' (TEST: conditional on the count)' if test else '')
    s += 'namespace %s\n\nopen PTM PTMCore1 SPSP1.D3PTM\n\n' % ns
    PS = '(pins %s CS HS)' % LAY
    s += 'theorem c1 : chunkBC %s %s %s R 0 1 = true := t0\n\n' % (LAY, KT, PS)
    for i in range(1, K):
        s += 'theorem c%d : chunkBC %s %s %s R 0 %d = true := @chunkBC_cat %s %s %s R %d 0 1 c%d t%d\n\n' % (
            i + 1, LAY, KT, PS, i + 1, LAY, KT, PS, i, i, i)
    s += 'theorem hlen : R.length = %d := by decide +kernel\n\n' % K
    s += 'theorem chunk_all : chunkBC %s %s %s R 0 R.length = true := by\n  rw [hlen]\n  exact c%d\n\n' % (LAY, KT, PS, K)
    s += 'theorem tubeU_ok : tubeBC %s %s (pins %s CS HS) RU = true := by decide +kernel\n\n' % (LAY, KT, LAY)
    if kind in ('near', 'nearx', 'nears', 'nearxs', 'e2s', 'e2sc', 'e2g'):
        s += 'theorem side_ok : sideB %s.nK (fun _ => []) R RU = true := by decide +kernel\n\n' % tab
        s += 'theorem menu_ok : menuSideB %s.specM R = true := by decide +kernel\n\n' % tab
    else:
        s += 'theorem side_ok : sideB %s.nK %s.spec R RU = true := by decide +kernel\n\n' % (tab, tab)
    KEYS = '(keysOfC %s R)' % LAY
    s += 'theorem r0 : sepRB %s %s %d KSM 0 1 = true := s0\n\n' % (LAY, KEYS, K)
    for i in range(1, K):
        s += 'theorem r%d : sepRB %s %s %d KSM 0 %d = true := @sepRB_cat %s %s %d KSM %d 0 1 r%d s%d\n\n' % (
            i, LAY, KEYS, K, i + 1, LAY, KEYS, K, i, i - 1, i)
    s += 'theorem sep_ok : sepB %s %s (pairsOf R.length KSM) = true := by\n  rw [hlen]\n  exact sepB_pairsOf_of_rows r%d\n\n' % (
        LAY, KEYS, K - 1)
    s += 'theorem sepS_ok : sepSB %s (keysOfC %s R) (quadsOf R.length KNM SGM) = true := by decide +kernel\n\n' % (LAY, LAY)
    if kind in ('near', 'nears'):
        s += 'theorem hks_ok : hksB R KSM KNM SGM = true := by decide +kernel\n\n'
    elif kind in ('nearx', 'nearxs'):
        s += 'theorem hks_ok : hksBNX R KSM KNM SGM %s.xdT = true := by decide +kernel\n\n' % tab
    elif kind == 'e2s':
        s += 'theorem hks_ok : SPSNH1.D3PTM.hksBNsE R KSM KNM SGM %s.ckT = true := by decide +kernel\n\n' % tab
    elif kind == 'e2sc':
        s += 'theorem hks_ok : SPSNH1.D3PTM.hksBNsEc R KSM KNM SGM %s.ckT %s.ceT = true := by decide +kernel\n\n' % (tab, tab)
    elif kind == 'e2g':
        s += 'theorem hks_ok : SPSNH1.D3PTMG.hksBNXEc R KSM KNM SGM %s.xdT %s.ckT %s.ceT = true := by decide +kernel\n\n' % (tab, tab, tab)
    elif kind == 'pt2':
        s += 'theorem hks_ok : hksBPT2 R KSM KNM SGM %s.ckT %s.xdT = true := by decide +kernel\n\n' % (tab, tab)
    else:
        s += 'theorem hks_ok : hksB6 R KSM KNM SGM %s.xdT = true := by decide +kernel\n\n' % tab
    s += 'theorem lay_ok : LayOK %s := ⟨%s_ok, by decide, by decide⟩\n\n' % (LAY, LAY)
    if kind == 'face':
        hk = '108 ≤ R.length'
        call = 'facePieceOfTab6 %s %s lay_ok rfl box_ok rfl R RU side_ok chunk_all tubeU_ok rfl KSM KNM SGM sep_ok sepS_ok hks_ok' % (tab, okz)
    elif kind == 'nearxs':
        hk = '120 ≤ R.length'
        call = 'SPSNH1.D3PTM.pieceOfTabNXs %s lay_ok rfl box_ok rfl R RU side_ok menu_ok chunk_all tubeU_ok rfl KSM KNM SGM sep_ok sepS_ok hks_ok' % tab
    elif kind == 'nears':
        hk = '120 ≤ R.length'
        call = 'SPSNH1.D3PTM.pieceOfTabNs %s lay_ok rfl box_ok rfl R RU side_ok menu_ok chunk_all tubeU_ok rfl KSM KNM SGM sep_ok sepS_ok hks_ok' % tab
    elif kind == 'nearx':
        hk = '120 ≤ R.length'
        call = 'pieceOfTabNX %s lay_ok rfl box_ok rfl R RU side_ok menu_ok chunk_all tubeU_ok rfl KSM KNM SGM sep_ok sepS_ok hks_ok' % tab
    elif kind == 'near':
        hk = '120 ≤ R.length'
        call = 'pieceOfTabN %s lay_ok rfl box_ok rfl R RU side_ok menu_ok chunk_all tubeU_ok rfl KSM KNM SGM sep_ok sepS_ok hks_ok' % tab
    elif kind == 'pt2':
        hk = '120 ≤ R.length'
        call = 'pieceOfTabPT2 %s lay_ok rfl box_ok rfl R RU side_ok chunk_all tubeU_ok rfl KSM KNM SGM sep_ok sepS_ok hks_ok' % tab
    else:
        hk = '120 ≤ R.length'
        call = 'pieceOfTab6 %s lay_ok rfl box_ok rfl R RU side_ok chunk_all tubeU_ok rfl KSM KNM SGM sep_ok sepS_ok hks_ok' % tab
    if kind == 'e2g':
        s += ('/-- the count-free regular family of this label E2 tube family (for the label join) -/\n'
              'noncomputable def reg :=\n'
              '  SPSNH1.D3PTMG.regOfTabNBGEc %s lay_ok rfl box_ok rfl R RU side_ok menu_ok chunk_all tubeU_ok rfl KSM KNM SGM sep_ok\n'
              '    sepS_ok hks_ok\n\n'
              'theorem reg_K : reg.K = R.length :=\n'
              '  SPSNH1.D3PTMG.regOfTabNBGEc_K %s lay_ok rfl box_ok rfl R RU side_ok menu_ok chunk_all tubeU_ok rfl KSM KNM SGM sep_ok\n'
              '    sepS_ok hks_ok\n\n'
              '/-- the tube facts of this label E2 family (no count; for the label join) -/\n'
              'theorem boxOK : SPSNH1.D3PTMG.BoxTubesOKNBGEc CS HS (SPSNH1.D3PTMG.boxTubesOfNBGEc %s %s.nK %s.pk R.length\n'
              '    (R.map (decTube %s)) (kixOf R (fun i => (side_of_B side_ok i.2).1)) KSM KNM SGM (decTube %s RU)) :=\n'
              '  SPSNH1.D3PTMG.boxOKOfTabNBGEc %s lay_ok rfl box_ok rfl R RU side_ok menu_ok chunk_all tubeU_ok rfl KSM KNM SGM sep_ok\n'
              '    sepS_ok hks_ok\n\n') % (tab, tab, LAY, tab, tab, LAY, LAY, tab)
    elif kind == 'e2sc':
        s += ('/-- the facts of this tube family (no count; for spsplane1\'s join) -/\n'
              'theorem boxOK : SPSNH1.D3PTM.BoxTubesOKNsEc CS HS (SPSNH1.D3PTM.boxTubesOfNsEc %s %s.nK %s.pk R.length\n'
              '    (R.map (decTube %s)) (kixOf R (fun i => (side_of_B side_ok i.2).1)) KSM KNM SGM (decTube %s RU)) :=\n'
              '  SPSNH1.D3PTM.boxOKOfTabNsEc %s lay_ok rfl box_ok rfl R RU side_ok menu_ok chunk_all tubeU_ok rfl KSM KNM SGM sep_ok\n'
              '    sepS_ok hks_ok\n\n') % (LAY, tab, tab, LAY, LAY, tab)
    elif kind == 'e2s':
        s += ('/-- the facts of this tube family (no count; for spsplane1\'s joinPieceNE) -/\n'
              'theorem boxOK : SPSNH1.D3PTM.BoxTubesOKNsE CS HS (SPSNH1.D3PTM.boxTubesOfNsE %s %s.nK %s.pk R.length\n'
              '    (R.map (decTube %s)) (kixOf R (fun i => (side_of_B side_ok i.2).1)) KSM KNM SGM (decTube %s RU)) :=\n'
              '  SPSNH1.D3PTM.boxOKOfTabNsE %s lay_ok rfl box_ok rfl R RU side_ok menu_ok chunk_all tubeU_ok rfl KSM KNM SGM sep_ok\n'
              '    sepS_ok hks_ok\n\n') % (LAY, tab, tab, LAY, LAY, tab)
    elif test:
        s += '/-- TEST: the piece, conditional on the count -/\nnoncomputable def piece (hK : %s) : RGK1.D3G.PieceC (CHTail.LC.LeadCoreS 1) :=\n  %s hK\n\n' % (hk, call)
    else:
        s += 'theorem count_ok : %s := by\n  rw [hlen]\n  all_goals decide\n\nnoncomputable def piece : RGK1.D3G.PieceC (CHTail.LC.LeadCoreS 1) :=\n  %s count_ok\n\n' % (hk, call)
    s += 'end %s\n\n' % ns
    for nm in ['chunk_all', 'tubeU_ok', 'side_ok', 'sep_ok', 'sepS_ok', 'hks_ok'] + (['reg', 'reg_K', 'boxOK'] if kind == 'e2g' else
                                                                                ['boxOK' if kind in ('e2s', 'e2sc') else 'piece']):
        s += '#print axioms %s.%s\n' % (ns, nm)
    write_new(base + mod + 'V1.lean', s)
    print('K', K, 'chunks', chunks)

if __name__ == '__main__':
    main()
