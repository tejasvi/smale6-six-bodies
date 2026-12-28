"""the Lean texts of the 12 crossing tubes of a leaf near the double root and of the join with its regular tubes (tables of the first two charts).
texts(arguments, settings, record, write) calls write(file name, text) once a file."""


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
    k = int(r['kind']) if kind is None else int(kind)
    cen = '[' + ', '.join((pair(p) for p in r['cen'])) + ']'
    rad = '[' + ', '.join((str(int(x)) for x in r['rad'])) + ']'
    Y = '[' + ', '.join(('[' + ', '.join((pair(p) for p in row)) + ']' for row in r['Y'])) + ']'
    seed = '[' + ', '.join((pair(p) for p in r.get('seed') or [])) + ']'
    atoms = '[' + ', '.join((ka(a) for a in r.get('atoms') or [])) + ']'
    keys = '[' + ', '.join((key(q) for q in r.get('keys') or [])) + ']'
    return '⟨%d, %s, %s, %s, %s, %s, %s⟩' % (k, cen, rad, Y, seed, atoms, keys)
HDR = 'set_option autoImplicit false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n'

def texts(arguments, settings, record, write):
    js, root, modv, regmod, regns, tab, tabv, tabvmod, ktv, LAY, ch, xg = arguments[0:12]
    ch = int(ch)
    xg = int(xg)
    regk = [int(x) for x in settings.get('REG_KINDS', '0,1,2').split(',') if x.strip()]
    vk = [int(x) for x in settings.get('V_KINDS', '5,6').split(',') if x.strip()]
    vmap = {k: n for n, k in enumerate(vk)}
    d = record
    Rt = d['roots'][root]
    allt = [t['rec'] for t in Rt['tubes']]
    idxR = [i for i, r in enumerate(allt) if int(r['kind']) in regk]
    idxV = [i for i, r in enumerate(allt) if int(r['kind']) in vmap]
    newR = {o: n for n, o in enumerate(idxR)}
    newV = {o: n for n, o in enumerate(idxV)}
    KR, KV = (len(idxR), len(idxV))
    other = [i for i in range(len(allt)) if i not in newR and i not in newV]
    if other:
        raise ValueError('tubes of other kinds: %r' % sorted(set((int(allt[i]['kind']) for i in other))))
    if not Rt.get('utube'):
        raise ValueError('root has no utube')
    pk = {}
    for i, j, k in Rt.get('pairs') or []:
        pk[min(i, j), max(i, j)] = int(k)
    pq = {}
    for q in Rt.get('quads') or []:
        i, j, k, sg = q
        pq[min(i, j), max(i, j)] = (int(k), bool(sg))
    ksm = [[0] * KV for _ in range(KV)]
    knm = [[0] * KV for _ in range(KV)]
    sgm = [[False] * KV for _ in range(KV)]
    miss = []
    for a in range(KV):
        for b in range(a + 1, KV):
            o = (idxV[a], idxV[b])
            if o not in pk:
                miss.append(o)
                continue
            ksm[a][b] = pk[o]
            if o in pq:
                knm[a][b], sgm[a][b] = pq[o]
    ksx = [[0] * KV for _ in range(KR)]
    hist = {}
    for a in range(KR):
        for b in range(KV):
            o = (min(idxR[a], idxV[b]), max(idxR[a], idxV[b]))
            if o not in pk:
                miss.append(o)
                continue
            k = pk[o]
            if k not in (0, 1, 13, 14):
                raise ValueError('cross pair %r has key %d (allowed 0, 1, 13, 14)' % (o, k))
            ksx[a][b] = k
            hist[k] = hist.get(k, 0) + 1
    if miss:
        raise ValueError('pairs missing: %d, first %r' % (len(miss), miss[:5]))
    ns = 'SPSP2.D3PTMT.' + modv
    PS = '(pins %s %s.CS %s.HS)' % (LAY, regns, regns)
    mat = lambda M, f: '[' + ',\n  '.join(('[' + ', '.join((f(x) for x in row)) + ']' for row in M)) + ']'
    src = 'import %sRecV1\n\n' % regmod + HDR
    src += '/-! # SPSP2.%sRecV1 (spsplane2, gen/emit_vleaf_v1.py): the V tubes of far root %s of %s\n%d V records (record kinds %s -> V-leaf kinds %s), V-V pair matrices, %d x %d regular x V cross keys `KSX`. CS / HS / RU are `%s`. -/\n\n' % (modv, root, js, KV, vk, [vmap[k] for k in vk], KR, KV, regns)
    src += 'namespace %s\n\nopen PTM PTMCore1\n\n' % ns
    for n, o in enumerate(idxV):
        src += 'noncomputable def RC%d : TubeC := %s\n\n' % (n, tubec(allt[o], vmap[int(allt[o]['kind'])]))
    src += 'noncomputable def R : List TubeC := [%s]\n\n' % ', '.join(('RC%d' % n for n in range(KV)))
    src += 'def KSM : List (List Nat) := %s\n\n' % mat(ksm, str)
    src += 'def KNM : List (List Nat) := %s\n\n' % mat(knm, str)
    src += 'def SGM : List (List Bool) := %s\n\n' % mat(sgm, lambda b: 'true' if b else 'false')
    src += 'def KSX : List (List Nat) := %s\n\n' % mat(ksx, str)
    src += 'end %s\n' % ns
    write(modv + 'RecV1.lean', src)
    chunks = [(a, min(ch, KV - a)) for a in range(0, KV, ch)]
    for c, (a, k) in enumerate(chunks):
        s = 'import SPSP2.%sRecV1\nimport %s\n\n' % (modv, tabvmod) + HDR
        s += 'namespace %s\n\nopen PTM PTMCore1\n\n' % ns
        for i in range(a, a + k):
            s += 'theorem t%d : chunkBC %s %s %s R %d 1 = true := by decide +kernel\n\n' % (i, LAY, ktv, PS, i)
        s += 'end %s\n\n' % ns
        for i in range(a, a + k):
            s += '#print axioms %s.t%d\n' % (ns, i)
        write(modv + 'Ch%dV1.lean' % c, s)
    s = 'import SPSP2.%sRecV1\nimport PTMCore1.LeafCoreV2\nimport SPSP1.D3PTMSepRowsV1\n\n' % modv + HDR
    s += 'namespace %s\n\nopen PTM PTMCore1 SPSP1.D3PTM\n\n' % ns
    for i in range(KV):
        s += 'theorem s%d : sepRB %s (keysOfC %s R) %d KSM %d 1 = true := by decide +kernel\n\n' % (i, LAY, LAY, KV, i)
    s += 'end %s\n\n' % ns
    for i in range(KV):
        s += '#print axioms %s.s%d\n' % (ns, i)
    write(modv + 'Sep0V1.lean', s)
    xgroups = [list(range(a, min(a + xg, KV))) for a in range(0, KV, xg)]
    for g, rows in enumerate(xgroups):
        s = 'import SPSP2.%sRecV1\nimport SPSP2.D3PTMXAsmV1\n\n' % modv + HDR
        s += 'namespace %s\n\nopen PTM PTMCore1\n\n' % ns
        for j in rows:
            s += 'theorem x%d : sepB %s (keysOfC %s (%s.R ++ R)) (SPSP2.D3PTMV.xjRow %s.R.length %d KSX) = true := by decide +kernel\n\n' % (j, LAY, LAY, regns, regns, j)
        s += 'end %s\n\n' % ns
        for j in rows:
            s += '#print axioms %s.x%d\n' % (ns, j)
        write(modv + 'X%dV1.lean' % g, s)
    s = ''.join(('import SPSP2.%sCh%dV1\n' % (modv, c) for c in range(len(chunks))))
    s += 'import SPSP2.%sSep0V1\nimport SPSP2.D3PTMLeafVV4\n\n' % modv + HDR
    s += '/-! # SPSP2.%sV1 (spsplane2, gen/emit_vleaf_v2.py): the extended V leaf of far root %s of %s over `%s` -/\n\n' % (modv, root, js, tabv)
    s += 'namespace %s\n\nopen PTM PTMCore1 SPSP1.D3PTM SPSP2.D3PTMV\n\n' % ns
    s += 'theorem c1 : chunkBC %s %s %s R 0 1 = true := t0\n\n' % (LAY, ktv, PS)
    for i in range(1, KV):
        s += 'theorem c%d : chunkBC %s %s %s R 0 %d = true := @chunkBC_cat %s %s %s R %d 0 1 c%d t%d\n\n' % (i + 1, LAY, ktv, PS, i + 1, LAY, ktv, PS, i, i, i)
    s += 'theorem hlen : R.length = %d := by decide +kernel\n\n' % KV
    s += 'theorem chunk_all : chunkBC %s %s %s R 0 R.length = true := by\n  rw [hlen]\n  exact c%d\n\n' % (LAY, ktv, PS, KV)
    s += 'theorem side_ok : sideB %s.nK (fun _ => []) R %s.RU = true := by decide +kernel\n\n' % (tabv, regns)
    s += 'theorem menu_ok : menuSideK %s.menuK R = true := by decide +kernel\n\n' % tabv
    KEYS = '(keysOfC %s R)' % LAY
    s += 'theorem r0 : sepRB %s %s %d KSM 0 1 = true := s0\n\n' % (LAY, KEYS, KV)
    for i in range(1, KV):
        s += 'theorem r%d : sepRB %s %s %d KSM 0 %d = true := @sepRB_cat %s %s %d KSM %d 0 1 r%d s%d\n\n' % (i, LAY, KEYS, KV, i + 1, LAY, KEYS, KV, i, i - 1, i)
    s += 'theorem sep_ok : sepB %s %s (pairsOf R.length KSM) = true := by\n  rw [hlen]\n  exact sepB_pairsOf_of_rows r%d\n\n' % (LAY, KEYS, KV - 1)
    s += 'theorem sepS_ok : sepSB %s (keysOfC %s R) (quadsOf R.length KNM SGM) = true := by decide +kernel\n\n' % (LAY, LAY)
    s += 'theorem hks_ok : hksBVX3 R KSM KNM SGM = true := by decide +kernel\n\n'
    s += 'theorem lay_ok : LayOK %s := ⟨%s_ok, by decide, by decide⟩\n\n' % (LAY, LAY)
    s += "/-- the V record data (u-tube = the regular leaf's `RU`) -/\nnoncomputable def DV := boxOfTabVX3 %s.toTab R %s.RU side_ok KSM KNM SGM\n\n" % (tabv, regns)
    s += 'theorem hV : BoxTubesOKVX3 %s.CS %s.HS DV :=\n  boxOKOfTabVX3K %s lay_ok rfl %s.box_ok rfl R %s.RU side_ok menu_ok chunk_all KSM KNM SGM sep_ok sepS_ok hks_ok\n\n' % (regns, regns, tabv, regns, regns)
    s += 'end %s\n\n' % ns
    for nm in ['chunk_all', 'side_ok', 'menu_ok', 'sep_ok', 'sepS_ok', 'hks_ok', 'hV']:
        s += '#print axioms %s.%s\n' % (ns, nm)
    write(modv + 'V1.lean', s)
    s = 'import %sV1\nimport SPSP2.%sV1\n' % (regmod, modv)
    s += ''.join(('import SPSP2.%sX%dV1\n' % (modv, g) for g in range(len(xgroups))))
    s += 'import SPSP2.D3PTMXKV1\n\n' + HDR
    s += '/-! # SPSP2.%sJV1 (spsplane2, gen/emit_vleaf_v2.py): the JOINT piece of far root %s of %s: regular leaf `%s` (%d tubes) +\nV leaf `%s` (%d tubes, same box and u-tube) + %d regular x V cross checks -> `SPSP2.D3PTMV.pieceJointNB` -/\n\n' % (modv, root, js, regns, KR, ns, KV, KR * KV)
    s += 'namespace %s\n\nopen PTM PTMCore1 SPSP1.D3PTM SPSP2.D3PTMV\n\n' % ns
    XT = 'sepB %s (keysOfC %s (%s.R ++ R)) (SPSP2.D3PTMV.xjRow %s.R.length j KSX) = true' % (LAY, LAY, regns, regns)
    s += 'theorem xall%d : ∀ j, j < %d → %s\n' % (KV, KV, XT)
    for j in range(KV):
        s += '  | %d, _ => x%d\n' % (j, j)
    s += '  | n + %d, h => absurd h (by omega)\n\n' % KV
    s += 'theorem xall : ∀ j, j < R.length → %s := by\n  rw [hlen]\n  exact xall%d\n\n' % (XT, KV)
    s += 'theorem xk_ok : SPSP2.D3PTMV.xjkBX %s.R R KSX %s.xdT = true := by decide +kernel\n\n' % (regns, tab)
    s += 'theorem count_ok : 108 ≤ %s.R.length := by\n  rw [%s.hlen]\n  all_goals decide\n\n' % (regns, regns)
    s += 'theorem countV_ok : 120 ≤ %s.R.length + R.length := by\n  rw [%s.hlen, hlen]\n  all_goals decide\n\n' % (regns, regns)
    s += '/-- **the joint W / C piece of this record** (pieceSplitG at S* (1, -1): %d regular + %d V tubes) -/\nnoncomputable def piece : RGK1.D3G.PieceC (CHTail.LC.LeadCoreS 1) :=\n  pieceJointNBX3K %s %s.lay_ok rfl %s.box_ok rfl %s.R %s.RU %s.side_ok %s.menu_ok %s.chunk_all %s.tubeU_ok rfl\n    %s.KSM %s.KNM %s.SGM %s.sep_ok %s.sepS_ok %s.hks_ok\n    %s R side_ok menu_ok chunk_all KSM KNM SGM sep_ok sepS_ok hks_ok KSX xall xk_ok (fun _ h => h) count_ok countV_ok\n\n' % (KR, KV, tab, regns, regns, regns, regns, regns, regns, regns, regns, regns, regns, regns, regns, regns, regns, tabv)
    s += 'end %s\n\n' % ns
    for nm in ['xall', 'xk_ok', 'count_ok', 'countV_ok', 'piece']:
        s += '#print axioms %s.%s\n' % (ns, nm)
    write(modv + 'JV1.lean', s)
