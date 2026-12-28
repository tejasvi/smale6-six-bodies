"""writes the Lean texts of one box from its record"""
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

def emit_export(PFX, ns, base, mod, kind, root, js, tab, KT, LAY, K, chunks, groups):
    k = kind == 'fxk'
    s = ''.join('import %s.%sCh%dV1\n' % (PFX, mod, c) for c in range(len(chunks)))
    s += ''.join('import %s.%sSep%dV1\n' % (PFX, mod, g) for g in range(len(groups)))
    s += 'import SPSP1.D3PTMExportV%s\n\nset_option autoImplicit false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n' % ('2' if k else '1')
    s += '/-! # %s.%sV1 (gen/emit_tab_leaf_v10.py, KIND %s): the EXPORT facts of far root %s of %s (d3cert1: FTubesOK6, key / chart enclosures) -/\n\n' % (PFX, mod, kind, root, os.path.basename(js))
    s += 'namespace %s\n\nopen PTM PTMCore1 SPSP1.D3PTM\n\n' % ns
    PS = '(pins %s CS HS)' % LAY
    s += 'theorem c1 : chunkBC %s %s %s R 0 1 = true := t0\n\n' % (LAY, KT, PS)
    for i in range(1, K):
        s += 'theorem c%d : chunkBC %s %s %s R 0 %d = true := @chunkBC_cat %s %s %s R %d 0 1 c%d t%d\n\n' % (
            i + 1, LAY, KT, PS, i + 1, LAY, KT, PS, i, i, i)
    s += 'theorem hlen : R.length = %d := by decide +kernel\n\n' % K
    s += 'theorem chunk_all : chunkBC %s %s %s R 0 R.length = true := by\n  rw [hlen]\n  exact c%d\n\n' % (LAY, KT, PS, K)
    if k:
        s += 'theorem sideX_ok : sideXK %s.nK %s.kchk R = true := by decide +kernel\n\n' % (tab, tab)
    else:
        s += 'theorem sideX_ok : sideX %s.nK %s.spec R = true := by decide +kernel\n\n' % (tab, tab)
    KEYS = '(keysOfC %s R)' % LAY
    s += 'theorem r0 : sepRB %s %s %d KSM 0 1 = true := s0\n\n' % (LAY, KEYS, K)
    for i in range(1, K):
        s += 'theorem r%d : sepRB %s %s %d KSM 0 %d = true := @sepRB_cat %s %s %d KSM %d 0 1 r%d s%d\n\n' % (
            i, LAY, KEYS, K, i + 1, LAY, KEYS, K, i, i - 1, i)
    s += 'theorem sep_ok : sepB %s %s (pairsOf R.length KSM) = true := by\n  rw [hlen]\n  exact sepB_pairsOf_of_rows r%d\n\n' % (
        LAY, KEYS, K - 1)
    s += 'theorem sepS_ok : sepSB %s (keysOfC %s R) (quadsOf R.length KNM SGM) = true := by decide +kernel\n\n' % (LAY, LAY)
    s += 'theorem hks_ok : hksB6 R KSM KNM SGM %s.xdT = true := by decide +kernel\n\n' % tab
    s += 'theorem lay_ok : LayOK %s := ⟨%s_ok, by decide, by decide⟩\n\n' % (LAY, LAY)
    sx = 'sideXK_of_B' if k else 'sideX_of_B'
    xb, fl, xe, xu = ('xboxK', 'ftubesOK6_of_leafK', 'xEncK', 'xUenc01K') if k else ('xbox', 'ftubesOK6_of_leaf', 'xEnc', 'xUenc01')
    s += 'theorem hk : ∀ i : Fin R.length, (R.getD i default).kind < %s.nK := fun i => (%s sideX_ok i.2).1\n\n' % (tab, sx)
    s += '/-- the record tubes as `BoxTubes6` data (d3cert1: `memT P a z := memX CS HS D P i z`) -/\nnoncomputable def D : BoxTubes6 := %s %s %s R hk KSM KNM SGM\n\n' % (xb, LAY, tab)
    s += 'theorem ftubes_ok : FTubesOK6 CS HS D :=\n  %s %s lay_ok rfl box_ok rfl R sideX_ok chunk_all KSM KNM SGM sep_ok sepS_ok hks_ok\n\n' % (fl, tab)
    s += 'theorem enc_ok : ∀ i < R.length, ∀ k < 5, encG %s R i k = true := by decide +kernel\n\n' % LAY
    s += 'theorem uenc_ok : ∀ i < R.length, uencG %s R i 0 = true ∧ uencG %s R i 1 = true := by decide +kernel\n\n' % (LAY, LAY)
    s += ('/-- d3cert1 hEnc: the common keys `kapC P u2 u3 X k`, `k < 5`, of a point of tube `i` lie in `encX` -/\n'
          'theorem enc_mem : ∀ P, inF6 CS HS P → ∀ (i : Fin R.length) (k : ℕ), k < 5 → ∀ (u2 u3 : ℂ) (X : D3Mult.D3Inst.D3Sol),\n'
          '    memX CS HS D P i ((D.pk i).CK.zOf P u2 u3 X) → (encX %s R i k).mem (kapC P u2 u3 X k) :=\n'
          '  fun P hP i k hk5 u2 u3 X hz => %s %s lay_ok rfl box_ok rfl R hk sideX_ok chunk_all KSM KNM SGM P hP i k hk5\n'
          '    (enc_ok i i.2 k hk5) u2 u3 X hz\n\n') % (LAY, xe, tab)
    s += ('/-- d3cert1 hUenc: `z 0` / `z 1` of a point of tube `i` lie in `uencX .. 0` / `uencX .. 1` -/\n'
          'theorem uenc_mem : ∀ P, InBox 60 CS HS P → ∀ (i : Fin R.length) (z : ℕ → ℂ), memX CS HS D P i z →\n'
          '    (uencX %s R i 0).mem (z 0) ∧ (uencX %s R i 1).mem (z 1) :=\n'
          '  fun P hB i z hz => %s %s lay_ok rfl box_ok R hk chunk_all KSM KNM SGM P hB i (uenc_ok i i.2).1 (uenc_ok i i.2).2 z hz\n\n') % (
        LAY, LAY, xu, tab)
    s += 'end %s\n\n' % ns
    for nm in ['chunk_all', 'sideX_ok', 'sep_ok', 'sepS_ok', 'hks_ok', 'ftubes_ok', 'enc_ok', 'uenc_ok', 'enc_mem', 'uenc_mem']:
        s += '#print axioms %s.%s\n' % (ns, nm)
    write_new(base + mod + 'V1.lean', s)


def main():
    (js, root, mod, kind, tab, tabmod, KT, LAY, laymod, ch, test, okz) = sys.argv[1:13]
    sepp = int(sys.argv[13]) if len(sys.argv) > 13 else 600
    ch = int(ch); test = test == '1'
    d = json.load(open(js))
    R = d['roots'][root]
    kenv = os.environ.get('EMIT_KINDS', '0,1,2' if kind in ('an', 'nearb', 'ang', 'angsu') else '')
    ktc = [os.environ.get(v) for v in ('KTC_CORE', 'KTC_CONST', 'KTC_EQ', 'KTC_TRANS')]
    assert all(ktc) or not any(ktc), 'KTC_* must be all set or none'
    ktc = ktc if all(ktc) else None
    sepc = os.environ.get('SEPC') == '1'
    sepg = int(os.environ.get('SEPG', '0'))
    dec4 = os.environ.get('DEC4') == '1'
    sep1 = os.environ.get('SEP1') == '1'
    assert not dec4 or sepc, 'DEC4 needs SEPC=1'
    assert not sep1 or sepg > 0, 'SEP1 needs SEPG'
    if kind in ('fx', 'fxk'):
        assert ktc is None and not sepc and sepg == 0, 'KTC / SEPC / SEPG not supported for export kinds'
    keep = set(int(x) for x in kenv.split(',') if x.strip()) if kenv.strip() else None
    idx = [i for i, t in enumerate(R['tubes']) if keep is None or int(t['rec']['kind']) in keep]
    newi = {old: new for new, old in enumerate(idx)}
    tubes = [R['tubes'][i]['rec'] for i in idx]
    K = len(tubes)
    print('tubes kept %d of %d (kinds %s)' % (K, len(R['tubes']), kenv or 'all'))
    cs = [int(x) for x in d['box']['cs']]; hs = [int(x) for x in d['box']['hs']]
    PFX = os.environ.get('EMIT_PFX', 'SPSP1')
    ns = PFX + '.D3PTMT.' + mod
    base = os.environ['EMIT_BASE']
    assert base.endswith('/') and os.path.isdir(base), base
    ksm = [[0] * K for _ in range(K)]; knm = [[0] * K for _ in range(K)]; sgm = [[False] * K for _ in range(K)]
    seen = set()
    for (i, j, k) in R.get('pairs') or []:
        if i not in newi or j not in newi:
            continue
        i, j = newi[i], newi[j]
        i, j = min(i, j), max(i, j)
        ksm[i][j] = int(k); seen.add((i, j))
    for q in R.get('quads') or []:
        i, j, k, sg = q
        if i not in newi or j not in newi:
            continue
        i, j = newi[i], newi[j]
        i, j = min(i, j), max(i, j)
        knm[i][j] = int(k); sgm[i][j] = bool(sg)
    missing = [(i, j) for i in range(K) for j in range(i + 1, K) if (i, j) not in seen]
    if missing:
        sys.exit('pairs missing: %d, first %r' % (len(missing), missing[:5]))
    mat = lambda M, f: '[' + ',\n  '.join('[' + ', '.join(f(x) for x in row) + ']' for row in M) + ']'
    src = 'import PTMCore1.RBCoreV2\nimport %s\n\nset_option autoImplicit false\nset_option maxRecDepth 100000\n\n' % laymod
    src += '/-! # %s.%sRecV1 (gen/emit_tab_leaf_v8.py): far root %s of %s\n%d class records, 1 u-tube record. -/\n\n' % (PFX, mod, root, os.path.basename(js), K)
    src += 'namespace %s\n\nopen PTM PTMCore1\n\n' % ns
    src += 'def CS : List Int := [%s]\n' % ', '.join('(Int.ofNat (nat_lit %d))' % c if c >= 0 else '(Int.negSucc (nat_lit %d))' % (-c - 1) for c in cs)
    src += 'def HS : List Nat := [%s]\n\n' % ', '.join('(nat_lit %d)' % h for h in hs)
    src += 'theorem box_ok : boxB %s CS HS = true := by decide +kernel\n\n' % LAY
    src += 'noncomputable def RU : TubeC := %s\n\n' % (tubec(R['utube']) if R.get('utube') else 'default')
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
        s = 'import %s.%sRecV1\nimport %s\n%s\nset_option autoImplicit false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n' % (PFX, mod, ktc[0] if ktc else tabmod, 'import FPTMD.ChunkV1\n' if dec4 else '')
        s += 'namespace %s\n\nopen PTM PTMCore1\n\n' % ns
        for i in range(a, a + k):
            s += 'theorem t%d : %s %s %s (pins %s CS HS) R %d 1 = true := by decide +kernel\n\n' % (i, 'FPTMD.chunkBV' if dec4 else 'chunkBC', LAY, ktc[1] if ktc else KT, LAY, i)
        s += 'end %s\n\n' % ns
        for i in range(a, a + k):
            s += '#print axioms %s.t%d\n' % (ns, i)
        write_new(base + mod + 'Ch%dV1.lean' % c, s)
    budget = sepg if sepg > 0 else sepp
    groups, cur, cnt = [], [], 0
    for i in range(K):
        cur.append(i)
        cnt += K - 1 - i
        if cnt >= budget:
            groups.append(cur); cur, cnt = [], 0
    if cur:
        groups.append(cur)
    SEPF = 'SPSP4.PTK.sepRBc' if sepc else 'sepRB'
    SEPI = 'import PTMCore1.LeafCoreV2\nimport SPSP4.PTKSepCoreV1\n' if sepc else 'import PTMCore1.LeafCoreV2\nimport SPSP1.D3PTMSepRowsV1\n'
    if dec4:
        SEPI += 'import FPTMD.DecV1\n'
    SKEY = 'FPTMD.keysOfF' if dec4 else 'keysOfC'
    sepmods = 1 if sep1 else len(groups)
    s1buf = ''
    for g, rows in enumerate(groups):
        if sep1:
            s1buf += 'theorem s%d : %s %s (%s %s R) %d KSM %d %d = true := by decide +kernel\n\n' % (g, SEPF, LAY, SKEY, LAY, K, rows[0], len(rows))
            continue
        s = 'import %s.%sRecV1\n%s\nset_option autoImplicit false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n' % (PFX, mod, SEPI)
        s += 'namespace %s\n\nopen PTM PTMCore1%s\n\n' % (ns, '' if sepc else ' SPSP1.D3PTM')
        if sepg > 0:
            s += 'theorem s%d : %s %s (%s %s R) %d KSM %d %d = true := by decide +kernel\n\n' % (g, SEPF, LAY, SKEY, LAY, K, rows[0], len(rows))
        else:
            for i in rows:
                s += 'theorem s%d : %s %s (%s %s R) %d KSM %d 1 = true := by decide +kernel\n\n' % (i, SEPF, LAY, SKEY, LAY, K, i)
        s += 'end %s\n\n' % ns
        for nm in (['s%d' % g] if sepg > 0 else ['s%d' % i for i in rows]):
            s += '#print axioms %s.%s\n' % (ns, nm)
        write_new(base + mod + 'Sep%dV1.lean' % g, s)
    if sep1:
        s = 'import %s.%sRecV1\n%s\nset_option autoImplicit false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n' % (PFX, mod, SEPI)
        s += 'namespace %s\n\nopen PTM PTMCore1%s\n\n' % (ns, '' if sepc else ' SPSP1.D3PTM')
        s += s1buf + 'end %s\n\n' % ns
        for g in range(len(groups)):
            s += '#print axioms %s.s%d\n' % (ns, g)
        write_new(base + mod + 'Sep0V1.lean', s)
    if kind in ('fx', 'fxk'):
        emit_export(PFX, ns, base, mod, kind, root, js, tab, KT, LAY, K, chunks, groups)
        print('K', K, 'chunks', chunks)
        return
    s = ''.join('import %s.%sCh%dV1\n' % (PFX, mod, c) for c in range(len(chunks)))
    s += ''.join('import %s.%sSep%dV1\n' % (PFX, mod, g) for g in range(sepmods))
    s += 'import SPSP4.PTMDec4SepV1\nimport FPTMD.ChunkSoundV1\n' if dec4 else ''
    s += (('import %s\nimport %s\n' % (ktc[2], tabmod)) if ktc else '') + ('import SPSP4.PTKSepEqV1\n' if sepc else '')
    s += ({'pt2': 'import SPSP1.D3PTMLeafV3PT2\n', 'near': 'import SPSP1.D3PTMLeafNV1\n', 'nearx': 'import SPSP1.D3PTMLeafNV2\n', 'an': 'import SPSP1.D3PTMLeafNBV1\n', 'nearb': 'import SPSP1.D3PTMLeafNBNearV1\n', 'ang': 'import SPSP1.D3PTMLeafNBGV2\n', 'angsu': 'import SPSP1.D3PTMLeafNBGV2\n', 'facek': 'import SPSP1.D3PTMLeafV4\n', 'mmk': 'import SPSP1.D3PTMLeafV4\n', 'pt2k': 'import SPSP1.D3PTMLeafV4PT2\n'}.get(kind, 'import SPSP1.D3PTMLeafV3\n')) + '\nset_option autoImplicit false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n'
    s += '/-! # %s.%sV1 (gen/emit_tab_leaf_v9.py): the %s piece of far root %s of %s%s -/\n\n' % (PFX, mod, kind, root, os.path.basename(js), ' (TEST: conditional on the count)' if test else '')
    s += 'namespace %s\n\nopen PTM PTMCore1 SPSP1.D3PTM\n\n' % ns
    PS = '(pins %s CS HS)' % LAY
    TW0 = (lambda t: '(FPTMD.chunkBC_of_V %s)' % t) if dec4 else (lambda t: t)
    TW = (lambda t: '(%s %s)' % (ktc[3], TW0(t))) if ktc else TW0
    s += 'theorem c1 : chunkBC %s %s %s R 0 1 = true := %s\n\n' % (LAY, KT, PS, TW('t0'))
    for i in range(1, K):
        s += 'theorem c%d : chunkBC %s %s %s R 0 %d = true := @chunkBC_cat %s %s %s R %d 0 1 c%d %s\n\n' % (
            i + 1, LAY, KT, PS, i + 1, LAY, KT, PS, i, i, TW('t%d' % i))
    s += 'theorem hlen : R.length = %d := by decide +kernel\n\n' % K
    s += 'theorem chunk_all : chunkBC %s %s %s R 0 R.length = true := by\n  rw [hlen]\n  exact c%d\n\n' % (LAY, KT, PS, K)
    s += 'theorem tubeU_ok : tubeBC %s %s (pins %s CS HS) RU = true := %s\n\n' % (LAY, KT, LAY, 'FPTMD.tubeBC_of_V (by decide +kernel)' if dec4 else 'by decide +kernel')
    if kind in ('near', 'nearx', 'an', 'nearb', 'ang', 'angsu'):
        s += 'theorem side_ok : sideB %s.nK (fun _ => []) R RU = true := by decide +kernel\n\n' % tab
        s += 'theorem menu_ok : menuSideB %s.specM R = true := by decide +kernel\n\n' % tab
    elif kind in ('facek', 'mmk', 'pt2k'):
        s += 'theorem side_ok : sideBK %s.nK %s.kchk R RU = true := by decide +kernel\n\n' % (tab, tab)
    else:
        s += 'theorem side_ok : sideB %s.nK %s.spec R RU = true := by decide +kernel\n\n' % (tab, tab)
    KEYS = '(keysOfC %s R)' % LAY
    SW = (lambda t: '(SPSP4.PTK.sepRB_of_c %s)' % (('(by rw [← FPTMD.keysOfF_eq]; exact %s)' % t) if dec4 else t)) if sepc else (lambda t: t)
    if sepg > 0:
        a = len(groups[0])
        s += 'theorem r0 : sepRB %s %s %d KSM 0 %d = true := %s\n\n' % (LAY, KEYS, K, a, SW('s0'))
        for g in range(1, len(groups)):
            k = len(groups[g])
            s += 'theorem r%d : sepRB %s %s %d KSM 0 %d = true := @sepRB_cat %s %s %d KSM %d 0 %d r%d %s\n\n' % (
                g, LAY, KEYS, K, a + k, LAY, KEYS, K, a, k, g - 1, SW('s%d' % g))
            a += k
        rlast = len(groups) - 1
    else:
        s += 'theorem r0 : sepRB %s %s %d KSM 0 1 = true := %s\n\n' % (LAY, KEYS, K, SW('s0'))
        for i in range(1, K):
            s += 'theorem r%d : sepRB %s %s %d KSM 0 %d = true := @sepRB_cat %s %s %d KSM %d 0 1 r%d %s\n\n' % (
                i, LAY, KEYS, K, i + 1, LAY, KEYS, K, i, i - 1, SW('s%d' % i))
        rlast = K - 1
    s += 'theorem sep_ok : sepB %s %s (pairsOf R.length KSM) = true := by\n  rw [hlen]\n  exact sepB_pairsOf_of_rows r%d\n\n' % (
        LAY, KEYS, rlast)
    s += 'theorem sepS_ok : sepSB %s (keysOfC %s R) (quadsOf R.length KNM SGM) = true := by %sdecide +kernel\n\n' % (LAY, LAY, 'rw [← FPTMD.keysOfF_eq]; ' if dec4 else '')
    if kind == 'near':
        s += 'theorem hks_ok : hksB R KSM KNM SGM = true := by decide +kernel\n\n'
    elif kind in ('nearx', 'an', 'nearb', 'ang', 'angsu'):
        s += 'theorem hks_ok : hksBNX R KSM KNM SGM %s.xdT = true := by decide +kernel\n\n' % tab
    elif kind in ('pt2', 'pt2k'):
        s += 'theorem hks_ok : hksBPT2 R KSM KNM SGM %s.ckT %s.xdT = true := by decide +kernel\n\n' % (tab, tab)
    else:
        s += 'theorem hks_ok : hksB6 R KSM KNM SGM %s.xdT = true := by decide +kernel\n\n' % tab
    s += 'theorem lay_ok : LayOK %s := ⟨%s_ok, by decide, by decide⟩\n\n' % (LAY, LAY)
    if kind == 'facek':
        hk = '108 ≤ R.length'
        call = 'facePieceOfTab6K %s %s lay_ok rfl box_ok rfl R RU side_ok chunk_all tubeU_ok rfl KSM KNM SGM sep_ok sepS_ok hks_ok' % (tab, okz)
    elif kind == 'mmk':
        hk = '120 ≤ R.length'
        call = 'pieceOfTab6K %s lay_ok rfl box_ok rfl R RU side_ok chunk_all tubeU_ok rfl KSM KNM SGM sep_ok sepS_ok hks_ok' % tab
    elif kind == 'face':
        hk = '108 ≤ R.length'
        call = 'facePieceOfTab6 %s %s lay_ok rfl box_ok rfl R RU side_ok chunk_all tubeU_ok rfl KSM KNM SGM sep_ok sepS_ok hks_ok' % (tab, okz)
    elif kind == 'nearb':
        hk = '120 ≤ R.length'
        call = 'pieceOfTabNB (%s).toNB lay_ok rfl box_ok rfl R RU side_ok menu_ok chunk_all tubeU_ok rfl KSM KNM SGM sep_ok sepS_ok hks_ok' % tab
        s += ('/-- the count-free near regular family over sysN (regular side of split pieces over N) -/\nnoncomputable def reg :=\n'
              '  regOfTabNB (%s).toNB lay_ok rfl box_ok rfl R RU side_ok menu_ok chunk_all tubeU_ok rfl KSM KNM SGM sep_ok sepS_ok hks_ok\n\n') % tab
    elif kind in ('ang', 'angsu'):
        hk = '120 ≤ R.length'
        call = '%s %s lay_ok rfl box_ok rfl R RU side_ok menu_ok chunk_all tubeU_ok rfl KSM KNM SGM sep_ok sepS_ok hks_ok' % (
            'pieceOfTabNBGsu' if kind == 'angsu' else 'pieceOfTabNBG', tab)
        s += ('/-- the count-free labeled regular family -/\nnoncomputable def reg :=\n'
              '  regOfTabNBG %s lay_ok rfl box_ok rfl R RU side_ok menu_ok chunk_all tubeU_ok rfl KSM KNM SGM sep_ok sepS_ok hks_ok\n\n') % (
            ('(%s).toLeafTabNBG' % tab) if kind == 'angsu' else tab)
    elif kind == 'an':
        hk = '120 ≤ R.length'
        call = 'pieceOfTabNB %s lay_ok rfl box_ok rfl R RU side_ok menu_ok chunk_all tubeU_ok rfl KSM KNM SGM sep_ok sepS_ok hks_ok' % tab
        s += ('/-- the count-free regular family (regular side of pieceSplitG) -/\nnoncomputable def reg :=\n'
              '  regOfTabNB %s lay_ok rfl box_ok rfl R RU side_ok menu_ok chunk_all tubeU_ok rfl KSM KNM SGM sep_ok sepS_ok hks_ok\n\n') % tab
    elif kind == 'nearx':
        hk = '120 ≤ R.length'
        call = 'pieceOfTabNX %s lay_ok rfl box_ok rfl R RU side_ok menu_ok chunk_all tubeU_ok rfl KSM KNM SGM sep_ok sepS_ok hks_ok' % tab
    elif kind == 'near':
        hk = '120 ≤ R.length'
        call = 'pieceOfTabN %s lay_ok rfl box_ok rfl R RU side_ok menu_ok chunk_all tubeU_ok rfl KSM KNM SGM sep_ok sepS_ok hks_ok' % tab
    elif kind == 'pt2k':
        hk = '120 ≤ R.length'
        call = 'pieceOfTabPT2K %s lay_ok rfl box_ok rfl R RU side_ok chunk_all tubeU_ok rfl KSM KNM SGM sep_ok sepS_ok hks_ok' % tab
    elif kind == 'pt2':
        hk = '120 ≤ R.length'
        call = 'pieceOfTabPT2 %s lay_ok rfl box_ok rfl R RU side_ok chunk_all tubeU_ok rfl KSM KNM SGM sep_ok sepS_ok hks_ok' % tab
    else:
        hk = '120 ≤ R.length'
        call = 'pieceOfTab6 %s lay_ok rfl box_ok rfl R RU side_ok chunk_all tubeU_ok rfl KSM KNM SGM sep_ok sepS_ok hks_ok' % tab
    PT = 'RGK1.D3G.PieceC (D3ASM1.Core.LeadCoreSU 1)' if kind == 'angsu' else 'RGK1.D3G.PieceC (CHTail.LC.LeadCoreS 1)'
    if test:
        s += '/-- TEST: the piece, conditional on the count -/\nnoncomputable def piece (hK : %s) : %s :=\n  %s hK\n\n' % (hk, PT, call)
    else:
        s += 'theorem count_ok : %s := by\n  rw [hlen]\n  all_goals decide\n\nnoncomputable def piece : %s :=\n  %s count_ok\n\n' % (hk, PT, call)
    s += 'end %s\n\n' % ns
    for nm in ['chunk_all', 'tubeU_ok', 'side_ok', 'sep_ok', 'sepS_ok', 'hks_ok', 'piece'] + (['reg'] if kind in ('an', 'nearb', 'ang', 'angsu') else []):
        s += '#print axioms %s.%s\n' % (ns, nm)
    write_new(base + mod + 'V1.lean', s)
    print('K', K, 'chunks', chunks)

if __name__ == '__main__':
    main()
