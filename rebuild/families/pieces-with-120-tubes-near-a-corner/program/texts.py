"""The texts of a corner piece: <name>RecV1 (the records of its 120 classes and of the common tube U), <name>Ch<n>V1 (the kernel checks ten records each),
<name>Sep<n>V1 (the records differ from each other) and <name>V1 (the piece). Only RecV1 holds numbers."""
CLASSES, PER_CHUNK, PAIRS = 120, 10, 600
LAY, KIND_U = 'LAY_n3d8s184', 19
OPTIONS = 'set_option autoImplicit false\nset_option maxRecDepth 100000\n'


def groups():
    """rows of the triangle of pairs, about PAIRS pairs a file"""
    out, now, n = [], [], 0
    for i in range(CLASSES):
        now.append(i)
        n += CLASSES - 1 - i
        if n >= PAIRS:
            out.append(now)
            now, n = [], 0
    return out + [now] if now else out


def chunk(name, base, n):
    space = 'MMCT1P.' + name
    rows = range(n * PER_CHUNK, min((n + 1) * PER_CHUNK, CLASSES))
    s = 'import %sRecV1\nimport MMCT1.KTCornF%sV1\n\n%sset_option maxHeartbeats 0\n\nnamespace %s\n\nopen PTM PTMCore1\n\n' % (space, base, OPTIONS, space)
    for i in rows:
        s += 'theorem t%d : chunkBC %s MMCT1.KSF.KT_%s (pins %s CS HS) R %d 1 = true := by decide +kernel\n\n' % (i, LAY, base, LAY, i)
    return s + 'end %s\n\n' % space + ''.join('#print axioms %s.t%d\n' % (space, i) for i in rows)


def apart(name, n):
    space = 'MMCT1P.' + name
    rows = groups()[n]
    s = 'import %sRecV1\nimport PTMCore1.LeafCoreV2\nimport SPSP1.D3PTMSepRowsV1\n\n%sset_option maxHeartbeats 0\n\n' % (space, OPTIONS)
    s += 'namespace %s\n\nopen PTM PTMCore1 SPSP1.D3PTM\n\n' % space
    for i in rows:
        s += 'theorem s%d : sepRB %s (keysOfC %s R) %d KSM %d 1 = true := by decide +kernel\n\n' % (i, LAY, LAY, CLASSES, i)
    return s + 'end %s\n\n' % space + ''.join('#print axioms %s.s%d\n' % (space, i) for i in rows)


def piece(name, root, source, base):
    space, table, kinds, k = 'MMCT1P.' + name, 'MMCT1.CT.TabCornF%sV1.tab_n3d8' % base, 'MMCT1.KSF.KT_' + base, CLASSES
    pins, keys = '(pins %s CS HS)' % LAY, '(keysOfC %s R)' % LAY
    s = ''.join('import %sCh%dV1\n' % (space, c) for c in range(-(-k // PER_CHUNK))) + ''.join('import %sSep%dV1\n' % (space, g) for g in range(len(groups())))
    s += 'import MMCT1.TabCornF%sV1\nimport SPSP3.D3PTMLeafNbV4\n\n%sset_option maxHeartbeats 0\n\n' % (base, OPTIONS)
    s += '/-! # %sV1 (mmCornTab1, gen/emit_tab_leaf_corner_v3.py): the corner piece of root %s of %s -/\n\n' % (space, root, source)
    s += 'namespace %s\n\nopen PTM PTMCore1 SPSP1.D3PTM SPSP3.D3PTMB\n\n' % space
    s += 'theorem c1 : chunkBC %s %s %s R 0 1 = true := t0\n\n' % (LAY, kinds, pins)
    for i in range(1, k):
        s += 'theorem c%d : chunkBC %s %s %s R 0 %d = true := @chunkBC_cat %s %s %s R %d 0 1 c%d t%d\n\n' % (i + 1, LAY, kinds, pins, i + 1, LAY, kinds, pins, i, i, i)
    s += 'theorem hlen : R.length = %d := by decide +kernel\n\n' % k
    s += 'theorem chunk_all : chunkBC %s %s %s R 0 R.length = true := by\n  rw [hlen]\n  exact c%d\n\n' % (LAY, kinds, pins, k)
    s += 'theorem tubeU_ok : tubeBC %s %s %s RU = true := by decide +kernel\n\n' % (LAY, kinds, pins)
    s += 'theorem side_ok : sideB %s.nK (fun _ => []) R RU = true := by decide +kernel\n\n' % table
    s += 'theorem menu_ok : menuSideB %s.specM R = true := by decide +kernel\n\n' % table
    s += 'theorem r0 : sepRB %s %s %d KSM 0 1 = true := s0\n\n' % (LAY, keys, k)
    for i in range(1, k):
        s += 'theorem r%d : sepRB %s %s %d KSM 0 %d = true := @sepRB_cat %s %s %d KSM %d 0 1 r%d s%d\n\n' % (i, LAY, keys, k, i + 1, LAY, keys, k, i, i - 1, i)
    s += 'theorem sep_ok : sepB %s %s (pairsOf R.length KSM) = true := by\n  rw [hlen]\n  exact sepB_pairsOf_of_rows r%d\n\n' % (LAY, keys, k - 1)
    s += 'theorem sepS_ok : sepSB %s %s (quadsOf R.length KNM SGM) = true := by decide +kernel\n\n' % (LAY, keys)
    s += 'theorem hks_ok : hksBNb2 R KSM KNM SGM %s.ckT %s.xdT = true := by decide +kernel\n\n' % (table, table)
    s += 'theorem lay_ok : LayOK %s := ⟨%s_ok, by decide, by decide⟩\n\n' % (LAY, LAY)
    s += 'theorem count_ok : 120 ≤ R.length := by\n  rw [hlen]\n  all_goals decide\n\nnoncomputable def piece : RGK1.D3G.PieceC (CHTail.LC.LeadCoreS 1) :=\n'
    s += '  pieceOfTabNb4B %s lay_ok rfl box_ok rfl R RU side_ok menu_ok chunk_all tubeU_ok rfl KSM KNM SGM sep_ok sepS_ok hks_ok count_ok\n\nend %s\n\n' % (table, space)
    return s + ''.join('#print axioms %s.%s\n' % (space, x) for x in ('chunk_all', 'tubeU_ok', 'side_ok', 'menu_ok', 'sep_ok', 'sepS_ok', 'hks_ok', 'piece'))


def number(h):
    return '(nathex%% "%x")' % h


def pair(p):
    return '(%s, %s)' % (number(p[0]), number(p[1]))


def expression(e):
    if e[0] == 'out':
        return '(.out %d)' % int(e[1])
    return '(.%s %s)' % (e[0], ' '.join(expression(x) for x in e[1:]))


def atom(a):
    n = {'ge': 1, 'lt': 2, 'imNe': 1, 'reNeg': 1, 'reNegS': 1, 'ltQ': 2}[a[0]]
    return '.%s %s' % (a[0], ' '.join([expression(x) for x in a[1:1 + n]] + ['%d' % int(x) for x in a[1 + n:]]))


def tube(r, kind):
    rows = '[' + ', '.join('[' + ', '.join(pair(p) for p in row) + ']' for row in r['Y']) + ']'
    keys = '[' + ', '.join('(%s, %s, (nat_lit %d), (nat_lit %d))' % (number(q[0]), number(q[1]), int(q[2]), int(q[3])) for q in r['keys']) + ']'
    return '⟨%d, %s, %s, %s, %s, %s, %s⟩' % (kind, '[' + ', '.join(pair(p) for p in r['cen']) + ']', '[' + ', '.join(str(int(x)) for x in r['rad']) + ']', rows,
                                             '[' + ', '.join(pair(p) for p in r['seed']) + ']', '[' + ', '.join(atom(a) for a in r['atoms']) + ']', keys)


def matrix(M, f):
    return '[' + ',\n  '.join('[' + ', '.join(f(x) for x in row) + ']' for row in M) + ']'


def records(name, root, source, box, common, tubes, pairs, quads):
    space, k = 'MMCT1P.' + name, len(tubes)
    even, odd, sign = [[0] * k for _ in range(k)], [[0] * k for _ in range(k)], [[False] * k for _ in range(k)]
    for i, j, key in pairs:
        even[i][j] = key
    for i, j, key, s in quads:
        odd[i][j], sign[i][j] = key, s
    s = 'import PTMCore1.RBCoreV2\nimport PTMCore1.LayV1\n\n%s\n' % OPTIONS
    s += '/-! # %sRecV1 (mmCornTab1, gen/emit_tab_leaf_corner_v2.py): root %s of %s\n%d class records, 1 u-tube record (kind %d). -/\n\n' % (space, root, source, k, KIND_U)
    s += 'namespace %s\n\nopen PTM PTMCore1\n\n' % space
    s += 'def CS : List Int := [%s]\n' % ', '.join('(Int.ofNat (nat_lit %d))' % c if c >= 0 else '(Int.negSucc (nat_lit %d))' % (-c - 1) for c in box[0])
    s += 'def HS : List Nat := [%s]\n\n' % ', '.join('(nat_lit %d)' % h for h in box[1])
    s += 'theorem box_ok : boxB %s CS HS = true := by decide +kernel\n\nnoncomputable def RU : TubeC := %s\n\n' % (LAY, tube(common, KIND_U))
    for i, r in enumerate(tubes):
        s += 'noncomputable def RC%d : TubeC := %s\n\n' % (i, tube(r, int(r['kind'])))
    s += 'noncomputable def R : List TubeC := [%s]\n\n' % ', '.join('RC%d' % i for i in range(k))
    s += 'def KSM : List (List Nat) := %s\n\ndef KNM : List (List Nat) := %s\n\n' % (matrix(even, str), matrix(odd, str))
    return s + 'def SGM : List (List Bool) := %s\n\nend %s\n' % (matrix(sign, lambda b: 'true' if b else 'false'), space)
