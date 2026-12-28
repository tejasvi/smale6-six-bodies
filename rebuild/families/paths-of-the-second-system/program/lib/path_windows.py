"""path_windows.py CHAIN OUT LEG: the two files that join the boxes of one leg: RCC147A.<LEG>.TubeData (bounds of the solution on every slab of the parameter) and RCC147A.<LEG>.PathC (the hulls of the boxes and the statement for the whole leg)."""
import os, sys
sys.set_int_max_str_digits(0)
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import tube_v1 as T
CHAIN, OUT, LEG = sys.argv[1:4]
B, n, NSUB, G = 1 << 512, 24, 8, 5
XS = [int(l) for l in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'data', 'slabs.txt'))]; M = len(XS) - 1
PROG, SLM, DM, PM, BP = 'RouteC.RCC147_Prog_E2wPos', 'RCC147A.Slabs.XSE2', 'RCC147A.%s.TubeData' % LEG, 'RCC147A.%s.PathC' % LEG, 'RCC147.%s' % LEG


def ns(m): return 'RouteC.' + m.replace('.', '_')
def z(v): return 2 * v if v >= 0 else -2 * v - 1


def pack(L):
    W = max(8, (max(L).bit_length() + 7) // 8 * 8); N = 0
    for x in reversed(L): N = (N << W) | x
    return W, N


def write(m, lines):
    p = os.path.join(OUT, *m.split('.')) + '.lean'; os.makedirs(os.path.dirname(p), exist_ok=True); open(p, 'x').write('\n'.join(lines) + '\n')


write(SLM, ['import RC.SlabDefs', '', '/-! partc4 CaseII L2: the slab partition of [-31/64, 63/64] (%d slabs; geometric toward t = -1/2, 0, 1) -/' % M, '', 'namespace %s' % ns(SLM), '', 'open RouteC', '', 'def XS : List Nat := [' + ', '.join(str(B + x) for x in XS) + ']', '', 'theorem XS_ok : slabsOK XS = true := by decide +kernel', '', 'end %s' % ns(SLM)])
boxes, tubes, ranges = T.path_tubes([CHAIN], XS); cr = {j: T.to_cr(r) for j, r in tubes.items()}; loN = B + boxes[-1]['cg'] - boxes[-1]['hN']; hiN = B + boxes[0]['cg'] + boxes[0]['hN']; N = len(boxes)
for k, b in enumerate(boxes):
    jl, jh = ranges[k]; lo, hi = b['cg'] - b['hN'], b['cg'] + b['hN']
    assert jl <= jh and jh + 1 < len(XS) and lo <= XS[jl + 1] and (jl == 0 or XS[jl] < lo) and XS[jh] <= hi and (jh + 2 == len(XS) or hi < XS[jh + 1]), (LEG, k, jl, jh)
flats = [[x for c, r in cr.get(j, [[0, 0]] * n) for x in (z(c), r)] for j in range(M)]; WS = max(8, (max(max(f) for f in flats).bit_length() + 7) // 8 * 8); CW = 2 * n * WS; groups = []
for s in range(0, M, G):
    t = 0
    for f in reversed(flats[s:s + G]):
        u = 0
        for x in reversed(f): u = (u << WS) | x
        t = (t << CW) | u
    groups.append(t)
write(DM, ['import RC.HOPackDefs4', '', '/-! partc4 CaseII L2: tube data of %s over the %d slabs of %s (groups of %d) -/' % (LEG, M, SLM, G), '', 'namespace %s' % ns(DM), '', 'open RouteC', '', 'noncomputable section', '',
           'def Tg : List Nat := [' + ',\n  '.join(str(t) for t in groups) + ']', '', 'def TT : List (List (List Nat)) := (List.range %d).map (fun j =>' % M,
           '  nth [] (decHp %d 1 %d (Nat.land (Nat.shiftRight (nth 0 Tg (Nat.div j %d)) (Nat.mul (Nat.mod j %d) %d)) (Nat.sub (Nat.shiftLeft 1 %d) 1))) 0)' % (n, WS, G, G, CW, CW), '', 'end', '', 'end %s' % ns(DM)])
names = ['%s.B%d.b' % (ns(BP), k) for k in range(N)]; alts = ' | '.join(['rfl'] * N)
t = ['import RC.CensusG', 'import RC.CensusPath', 'import %s' % SLM, 'import %s' % DM] + ['import %s.Box%d' % (BP, k) for k in range(N)] + ['', '/-! partc4 CaseII L2: path window with hulls and tubes of %s (%d boxes) -/' % (LEG, N), '', 'namespace %s' % ns(PM), '',
     'open RouteC C116L.E3P128 %s %s %s' % (PROG, ns(SLM), ns(DM)), '', 'noncomputable section', '', 'def bs : List HBox := [' + ', '.join(names) + ']', '', 'theorem pairs_ok : chkPairsHb bs = true := by decide +kernel', '']
for k, b in enumerate(boxes):
    WH, H = pack([x for row in b['H'] for cen, rad in row for x in (z(cen), rad)]); jl, jh = ranges[k]
    t += ['def H%d : List (List (List Nat)) := decHp %d %d %d %d' % (k, n, NSUB, WH, H), 'theorem hull%d : hullBox %s 8 H%d = true := by decide +kernel' % (k, names[k], k), 'theorem slab%d : boxSlabs %d %s 8 H%d XS TT %d %d = true := by decide +kernel' % (k, n, names[k], k, jl, jh), '']
t += ['theorem all_ok : ∀ x ∈ bs, chkHB 24 10 5 prog outs x = true := by', '  intro x hx', '  simp only [bs, List.mem_cons, List.mem_nil_iff, or_false] at hx', '  rcases hx with ' + alts] + ['  · exact %s.B%d.box_ok' % (ns(BP), k) for k in range(N)] + ['',
      'theorem box_all : ∀ x ∈ bs, ∃ H jl jh, hullBox x 8 H = true ∧ boxSlabs 24 x 8 H XS TT jl jh = true := by', '  intro x hx', '  simp only [bs, List.mem_cons, List.mem_nil_iff, or_false] at hx', '  rcases hx with ' + alts] + ['  · exact ⟨H%d, _, _, hull%d, slab%d⟩' % (k, k, k) for k in range(N)] + ['',
      'def loN : Nat := %d' % loN, '', 'def hiN : Nat := %d' % hiN, '', 'theorem lo_eq : cLoH %s = val loN := by' % names[-1], '  rw [cLoH_eq _ (by decide +kernel)]', '  congr 1 <;> decide +kernel', '', 'theorem hi_eq : cHiH %s = val hiN := by' % names[0], '  rw [cHiH_eq]', '  congr 1 <;> decide +kernel', '',
      'theorem path_ok : PathOKG 24 prog outs XS (val loN) (val hiN) TT := fun c h1 h2 => by', "  have h1' : cLoH %s ≤ c := by rw [lo_eq]; exact h1" % names[-1], "  have h2' : c ≤ cHiH %s := by rw [hi_eq]; exact h2" % names[0],
      '  obtain ⟨_, _, _, _, z, _, hs, _, ht⟩ := windowHbTN (ns := 8) (by norm_num) (by norm_num) %s' % names[0], '    [' + ', '.join(names[1:]) + '] all_ok (chkPairsHb_chn _ _ pairs_ok) XS_ok box_all c', "    (by simpa using h1') h2'", '  exact ⟨z, hs, ht⟩', '', '#print axioms path_ok', '', 'end', '', 'end %s' % ns(PM)]
write(PM, t)
