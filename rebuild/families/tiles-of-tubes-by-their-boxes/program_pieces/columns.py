"""columns.py: the files about a whole column of tubes: WE3P (the tests of all its tiles as records, and what follows) and H2E3KT (no solution of a certain kind in its tiles)"""
ARMS = dict(rp=('re+', 0, 'rep'), rm=('re-', 1, 'rem'), ip=('im+', 2, 'imp'), im=('im-', 3, 'imm'), iq=('ip2', 2, 'ip2'), jq=('im2', 3, 'im2'))
box = lambda v: 'CBall.mk (%d) (%d) (%d) (%d)' % tuple(v)
def every(proofs, end="forall_nil'", cons='List.forall_mem_cons.2 ⟨%s, '): return ''.join(cons % p for p in proofs) + end + '⟩' * len(proofs)

def column(name, tubes, lo, hi, m5):
    """WE3P_<name>.  tubes: arm -> (tiles T (step, part, x2, h), faces F, their tests LT and LF); lo, hi: the interval of the first unknown; m5: made with the kit M5"""
    first = tubes['rp'][0]; KA, KB, HMIN = min(t[2][0] for t in first), max(t[2][1] for t in first), first[0][3][0]; ends, holds, chk = '(%d) (%d) (%d)' % (KA, KB, HMIN), 'chkRecE3 (%d) (%d) ' % (lo, hi), 'chkArm' + 'M5' * m5; B, I = [], []; add = B.append
    for a, (T, F, LT, LF) in tubes.items():
        data, tests = 'E3UD_%s_%s' % (name, a), 'E3UC_%s_%s_' % (name, a); I += ['import ' + data] + ['import %s%02d' % (tests, i) for i in range((len(T) + len(F) + 59) // 60)]; add('/-! ### arm %s (dir %d), data %s -/' % (*ARMS[a][:2], data))
        def record(r, tile, number, L):
            its = ['⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩'] * (tile[0] == 'T') + ['⟨%d, %s, %s, %s⟩' % ({'Im': 1, 'Re': 2, 'In': 3}[k], box(x + (0, 0)), box(h), 'dTile, 0, 0, 0' if k != 'In' else '%s.%s, 1, %s, 0' % (data, to, to[1:]) if to[0] == 'F' else '%s.%s, 0, %s' % (data, to, to[1:].replace('_', ', '))) for k, x, h, to in L]
            part = lambda k: 'andL (' * k + '%s%02d.%s_all' % (tests, number // 60, tile) + ')' * k; n = len(its)
            add('noncomputable def %s : TRec := ⟨%s.%s, %s.V%s, [%s]⟩' % (r, data, tile, data, tile.lstrip('T'), ',\n    '.join(its)))
            add('theorem %s_ok : %s%s = true :=\n  chkRecE3_mk (%s)\n    (%s)' % (r, holds, r, part(n), every(['andR (%s)' % part(k) for k in range(n - 1, -1, -1)], 'fun _ h => absurd h (by simp)'))); return r
        steps, rows = {}, []
        for i, t in enumerate(T): steps.setdefault(t[0], []).append(i)
        for k, s in steps.items():
            R = [record('%s_R%d_%d' % (a, k, j), 'T%d_%d' % (k, j), i, LT[i]) for j, i in enumerate(s)]; r = '%s_row%d' % (a, k); rows.append(r)
            add('noncomputable def %s : List TRec := [%s]' % (r, ', '.join(R))); add('theorem %s_ok : ∀ r ∈ %s, %sr = true :=\n  %s' % (r, r, holds, every([x + '_ok' for x in R])))
        R = [record('%s_F%d' % (a, i), 'F%d' % i, len(T) + i, L) for i, L in enumerate(LF)]
        add('noncomputable def %s_rows : List (List TRec) := [%s]' % (a, ', '.join(rows))); add('theorem %s_rows_ok : ∀ row ∈ %s_rows, ∀ r ∈ row, %sr = true :=\n  %s' % (a, a, holds, every([x + '_ok' for x in rows])))
        add('noncomputable def %s_faces : List TRec := [%s]' % (a, ', '.join(R))); add('theorem %s_faces_ok : ∀ f ∈ %s_faces, %sf = true :=\n  %s' % (a, a, holds, every([x + '_ok' for x in R]))); add('noncomputable def arm_%s : ArmRec := ⟨%d, %s_rows, %s_faces⟩' % (a, ARMS[a][1], a, a))
    for a in tubes: add('theorem chk_%s : %s arm_%s %s = true := by decide +kernel' % (a, chk, a, ends))
    add('noncomputable def arms : List ArmRec := [%s]' % ', '.join('arm_' + a for a in tubes)); add('theorem hchk : ∀ A ∈ arms, %s A %s = true :=\n  %s' % (chk, ends, every(['chk_' + a for a in tubes])))
    add('theorem hrows : ∀ A ∈ arms, ∀ row ∈ A.rows, ∀ r ∈ row, %sr = true :=\n  %s' % (holds, every([a + '_rows_ok' for a in tubes]))); add('theorem hfaces : ∀ A ∈ arms, ∀ f ∈ A.faces, %sf = true :=\n  %s' % (holds, every([a + '_faces_ok' for a in tubes])))
    add('/-- **the column facts** (E3, N orientation) of %s row 0 (x2 in [%d, %d], x3 D_near [%d, %d], HMIN %d; scale 2^36) -/' % (name, KA, KB, lo, hi, HMIN))
    add('theorem colFacts : ColFactsE3N arms (%d) (%d) (%d) (%d) :=\n  colFactsE3N_of%s arms %s (%d) (%d) (by decide) hchk (fun A hA => hrec_of_rows (hrows A hA)) hfaces' % (lo, hi, KA, KB, 'M5' * m5, ends, lo, hi)); M = 'WE3P_' + name
    return '\n'.join(I) + '''
import %s

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-! %s (p1hE1f1, py/emit_colpf_e3.py): column facts (E3 chart, N orientation) of c25kp E3 escape tube column %s:
tile / face records (c25kp E3UD literals) with `chkRecE3` from the emitted check theorems, decided arm checks, `colFacts : ColFactsE3N arms LO HI KA KB`
(closed, bounded zero fibres, cover off `E_innerE3N arms`). -/

noncomputable section

namespace %s

open HpureE3Zone2 WallCE WallE1 WallTube WallTube2 WallTube3 WallTubeE3AL2 WallTubeColX WallTubeColX3

theorem andL {a b : Bool} (h : (a && b) = true) : a = true := by cases a <;> simp_all
theorem andR {a b : Bool} (h : (a && b) = true) : b = true := by cases a <;> cases b <;> simp_all

%s

end %s

#print axioms %s.colFacts
''' % ('E3UnionKitM5_e3union1' if m5 else 'WallTubeColE3N3c_p1hE1f1_v1', M, name, M, '\n\n'.join(B), M, M)

def kills(name, tiles):
    """H2E3KT_<name>.  tiles: (arm, tile)"""
    M = 'H2E3KT_' + name; L = ['import H2E3HTileV1'] + ['import E3UD_%s_%s' % (name, a) for a in sorted({a for a, _ in tiles})] + ['', 'set_option maxRecDepth 100000', '', "/-! %s (hpH2, gen_e3hk_tiles_v1): E3 scope kills (kernel V2) on the %d tube tiles of c25kp's E3 column %s. -/" % (M, len(tiles), name), '', 'namespace ' + M, 'open H2E3HK H2E3HK2 H2E3HTile WallTube', '']
    tag = lambda a, t: t + '_' + ARMS[a][2]; full = lambda a, t: 'E3UD_%s_%s.%s' % (name, a, t)
    for a, t in tiles: L += ['def t_%s : E3HTree := E3HTree.leaf' % tag(a, t), 'theorem %s_kill : chkTileKillE3 %s t_%s = true := by decide +kernel' % (tag(a, t), full(a, t), tag(a, t))]
    P = [tiles[i:i + 64] for i in range(0, len(tiles), 64)]; m = len(P) - 1; says = 'chkTileKillE3 T t = true'
    for i, p in enumerate(P): L += ['', 'noncomputable def tiles%d : List TTile := [%s]' % (i, ', '.join(full(*x) for x in p)), 'theorem kill%d : ∀ T ∈ tiles%d, ∃ t : E3HTree, %s :=\n  %s' % (i, i, says, every(['⟨t_%s, %s_kill⟩' % (tag(*x), tag(*x)) for x in p], 'fun _ h => False.elim (List.not_mem_nil h)', 'List.forall_mem_cons.mpr ⟨%s, '))]
    return '\n'.join(L + ['', 'noncomputable def tiles : List TTile := ' + ''.join('(tiles%d ++ ' % i for i in range(m)) + 'tiles%d' % m + ')' * m, 'theorem col_kill : ∀ T ∈ tiles, ∃ t : E3HTree, %s := %s' % (says, every(['kill%d' % i for i in range(m)], 'kill%d' % m, 'List.forall_mem_append.mpr ⟨%s, ')), '', 'end ' + M, '', '#print axioms %s.col_kill' % M, ''])
