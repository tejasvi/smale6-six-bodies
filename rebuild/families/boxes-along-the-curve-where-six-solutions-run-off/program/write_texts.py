"""the texts of one box out of its record: numbers, tests of the tubes, tests that they are apart, and the last file"""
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


def tubec(r, kind=None):
    cen = '[' + ', '.join(pair(p) for p in r['cen']) + ']'
    rad = '[' + ', '.join(str(int(x)) for x in r['rad']) + ']'
    Y = '[' + ', '.join('[' + ', '.join(pair(p) for p in row) + ']' for row in r['Y']) + ']'
    seed = '[' + ', '.join(pair(p) for p in (r.get('seed') or [])) + ']'
    atoms = '[' + ', '.join(ka(a) for a in (r.get('atoms') or [])) + ']'
    keys = '[' + ', '.join(key(q) for q in (r.get('keys') or [])) + ']'
    return '⟨%d, %s, %s, %s, %s, %s, %s⟩' % (int(r['kind']) if kind is None else kind, cen, rad, Y, seed, atoms, keys)


def write_new(path, text):
    if os.path.exists(path):
        sys.exit('refusing to overwrite ' + path)
    with open(path, 'w') as f:
        f.write(text)
    print('WROTE', path, len(text))


def main():
    (js, root, mod, tab, tabmod, KT, LAY, laymod, ch, test) = sys.argv[1:11]
    sepp = int(sys.argv[11]) if len(sys.argv) > 11 else 600
    ch = int(ch); test = test == '1'
    uix = int(os.environ.get('EMIT_UIX', '19'))
    keep = os.environ.get('EMIT_KEEP_KINDS', '')
    d = json.load(open(js))
    assert d['layout'] == LAY, (d['layout'], LAY)
    Rr = d['roots'][root]
    tubes0 = [t['rec'] for t in Rr['tubes']]
    if keep:
        kk = set(int(x) for x in keep.split(','))
        idx = [i for i, t in enumerate(tubes0) if int(t['kind']) in kk]
        assert test, 'EMIT_KEEP_KINDS needs TEST=1'
    else:
        idx = list(range(len(tubes0)))
    newi = {o: n for n, o in enumerate(idx)}
    tubes = [tubes0[i] for i in idx]
    K = len(tubes)
    PFX = os.environ['EMIT_PFX']
    ns = PFX + '.' + mod
    base = os.environ['EMIT_BASE']
    assert base.endswith('/') and os.path.isdir(base), base
    ksm = [[0] * K for _ in range(K)]; knm = [[0] * K for _ in range(K)]; sgm = [[False] * K for _ in range(K)]
    seen = set()
    for (i, j, k) in Rr.get('pairs') or []:
        if i not in newi or j not in newi:
            continue
        i, j = newi[i], newi[j]
        i, j = min(i, j), max(i, j)
        ksm[i][j] = int(k); seen.add((i, j))
    for q in Rr.get('quads') or []:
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
    if 'box' in d:      # without it only the files without numbers are asked for
        cs = [int(x) for x in d['box']['cs']]; hs = [int(x) for x in d['box']['hs']]
        src = 'import PTMCore1.RBCoreV2\nimport %s\n\nset_option autoImplicit false\nset_option maxRecDepth 100000\n\n' % laymod
        src += '/-! # %s.%sRecV1 (pmCorner1, gen/emit_tab_leaf_corner_pm_v1.py): root %s of %s\n%d class records%s, 1 u-tube record (kind %d). -/\n\n' % (
            PFX, mod, root, os.path.basename(js), K, ' (kept kinds %s)' % keep if keep else '', uix)
        src += 'namespace %s\n\nopen PTM PTMCore1\n\n' % ns
        src += 'def CS : List Int := [%s]\n' % ', '.join('(Int.ofNat (nat_lit %d))' % c if c >= 0 else '(Int.negSucc (nat_lit %d))' % (-c - 1) for c in cs)
        src += 'def HS : List Nat := [%s]\n\n' % ', '.join('(nat_lit %d)' % h for h in hs)
        src += 'theorem box_ok : boxB %s CS HS = true := by decide +kernel\n\n' % LAY
        src += 'noncomputable def RU : TubeC := %s\n\n' % tubec(Rr['utube'], uix)
        for i, r in enumerate(tubes):
            src += 'noncomputable def RC%d : TubeC := %s\n\n' % (i, tubec(r))
        src += 'noncomputable def R : List TubeC := [%s]\n\n' % ', '.join('RC%d' % i for i in range(K))
        src += 'def KSM : List (List Nat) := %s\n\n' % mat(ksm, str)
        src += 'def KNM : List (List Nat) := %s\n\n' % mat(knm, str)
        src += 'def SGM : List (List Bool) := %s\n\n' % mat(sgm, lambda b: 'true' if b else 'false')
        src += 'end %s\n' % ns
        write_new(base + mod + 'RecV1.lean', src)
    chh = int(os.environ.get("EMIT_CHH", str(ch)))
    chunks, a = [], 0
    while a < K:
        hv = int(tubes[a]["kind"]) >= 10
        lim, k = (chh if hv else ch), 1
        while a + k < K and k < lim and (int(tubes[a + k]["kind"]) >= 10) == hv:
            k += 1
        chunks.append((a, k))
        a += k
    for c, (a, k) in enumerate(chunks):
        s = 'import %s.%sRecV1\nimport %s\n\nset_option autoImplicit false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n' % (
            PFX, mod, os.environ.get('EMIT_KTMOD', tabmod))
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
    for gi, rows in enumerate(groups):
        s = 'import %s.%sRecV1\nimport PTMCore1.LeafCoreV2\nimport SPSP1.D3PTMSepRowsV1\n\nset_option autoImplicit false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n' % (PFX, mod)
        s += 'namespace %s\n\nopen PTM PTMCore1 SPSP1.D3PTM\n\n' % ns
        for i in rows:
            s += 'theorem s%d : sepRB %s (keysOfC %s R) %d KSM %d 1 = true := by decide +kernel\n\n' % (i, LAY, LAY, K, i)
        s += 'end %s\n\n' % ns
        for i in rows:
            s += '#print axioms %s.s%d\n' % (ns, i)
        write_new(base + mod + 'Sep%dV1.lean' % gi, s)
    s = ''.join('import %s.%sCh%dV1\n' % (PFX, mod, c) for c in range(len(chunks)))
    s += ''.join('import %s.%sSep%dV1\n' % (PFX, mod, gi) for gi in range(len(groups)))
    chart = os.environ.get("EMIT_CHART", "PW")
    assert chart in ("PW", "QW"), chart
    s += "import %s\nimport LGB.LeafNbV4\nimport NPXLC1.PD.DomPQV1\n\nset_option autoImplicit false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n" % tabmod
    s += '/-! # %s.%sV1 (pmCorner1, gen/emit_tab_leaf_corner_pm_v2.py): the corner piece of root %s of %s%s -/\n\n' % (
        PFX, mod, root, os.path.basename(js), ' (TEST: conditional on the count)' if test else '')
    s += 'namespace %s\n\nopen PTM PTMCore1 SPSP1.D3PTM SPSP3.D3PTMB\n\n' % ns
    PS = '(pins %s CS HS)' % LAY
    s += 'theorem c1 : chunkBC %s %s %s R 0 1 = true := t0\n\n' % (LAY, KT, PS)
    for i in range(1, K):
        s += 'theorem c%d : chunkBC %s %s %s R 0 %d = true := @chunkBC_cat %s %s %s R %d 0 1 c%d t%d\n\n' % (
            i + 1, LAY, KT, PS, i + 1, LAY, KT, PS, i, i, i)
    s += 'theorem hlen : R.length = %d := by decide +kernel\n\n' % K
    s += 'theorem chunk_all : chunkBC %s %s %s R 0 R.length = true := by\n  rw [hlen]\n  exact c%d\n\n' % (LAY, KT, PS, K)
    s += 'theorem tubeU_ok : tubeBC %s %s (pins %s CS HS) RU = true := by decide +kernel\n\n' % (LAY, KT, LAY)
    s += 'theorem side_ok : sideB %s.nK (fun _ => []) R RU = true := by decide +kernel\n\n' % tab
    s += 'theorem menu_ok : menuSideB %s.specM R = true := by decide +kernel\n\n' % tab
    KEYS = '(keysOfC %s R)' % LAY
    s += 'theorem r0 : sepRB %s %s %d KSM 0 1 = true := s0\n\n' % (LAY, KEYS, K)
    for i in range(1, K):
        s += 'theorem r%d : sepRB %s %s %d KSM 0 %d = true := @sepRB_cat %s %s %d KSM %d 0 1 r%d s%d\n\n' % (
            i, LAY, KEYS, K, i + 1, LAY, KEYS, K, i, i - 1, i)
    s += 'theorem sep_ok : sepB %s %s (pairsOf R.length KSM) = true := by\n  rw [hlen]\n  exact sepB_pairsOf_of_rows r%d\n\n' % (
        LAY, KEYS, K - 1)
    s += 'theorem sepS_ok : sepSB %s (keysOfC %s R) (quadsOf R.length KNM SGM) = true := by decide +kernel\n\n' % (LAY, LAY)
    s += 'theorem hks_ok : hksBNb2 R KSM KNM SGM %s.ckT %s.xdT = true := by decide +kernel\n\n' % (tab, tab)
    s += 'theorem lay_ok : LayOK %s := ⟨%s_ok, by decide, by decide⟩\n\n' % (LAY, LAY)
    hk = '120 ≤ R.length'
    s += "theorem dom_ok : NPXLC1.PD.dom%sB CS HS = true := by decide\n\n" % chart
    call = "NPXLC1.PD.pieceOfTabPinB %s lay_ok rfl box_ok rfl (NPXLC1.PD.dom%sc_of_B rfl dom_ok) R RU side_ok menu_ok chunk_all tubeU_ok rfl KSM KNM SGM sep_ok sepS_ok hks_ok" % (tab, chart)
    if test:
        s += '/-- TEST: the piece, conditional on the count -/\nnoncomputable def piece (hK : %s) : RGK1.D3G.PieceC (CHTail.LC.LeadCoreS 1) :=\n  %s hK\n\n' % (hk, call)
    else:
        s += 'theorem count_ok : %s := by\n  rw [hlen]\n  all_goals decide\n\nnoncomputable def piece : RGK1.D3G.PieceC (CHTail.LC.LeadCoreS 1) :=\n  %s count_ok\n\n' % (hk, call)
    s += 'end %s\n\n' % ns
    for nm in ['chunk_all', 'tubeU_ok', 'side_ok', 'menu_ok', 'sep_ok', 'sepS_ok', 'hks_ok', 'piece']:
        s += '#print axioms %s.%s\n' % (ns, nm)
    write_new(base + mod + 'V1.lean', s)
    print('K', K, 'chunks', chunks, 'groups', len(groups))


if __name__ == '__main__':
    main()
