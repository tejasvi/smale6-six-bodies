"""Tube data of a path over the common slabs of c, and the module that joins the boxes of both legs to a path."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.set_int_max_str_digits(0)
import tube_v1 as T
B = 1 << 512
mode, ROOT, SLM, SPD = (sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4]))
XS = T.slabs(SPD)
SNS = 'RouteC.' + SLM.replace('.', '_')

def path_of(mod):
    return os.path.join(ROOT, *mod.split('.')) + '.lean'

def z(v):
    return 2 * v if v >= 0 else -2 * v - 1

def pack(L):
    W = max(8, (max(L).bit_length() + 7) // 8 * 8)
    N = 0
    for x in reversed(L):
        N = N << W | x
    return (W, N)
if mode == 'slabs':
    p = path_of(SLM)
    os.makedirs(os.path.dirname(p), exist_ok=True)
    open(p, 'x').write('\n'.join(['import RC.SlabDefs', '', '/-! partc4 census: the global slab partition of R1 = [1/10000, 1000] (%d slabs, %d per decade,' % (len(XS) - 1, SPD), 'geometric, with the decade points and 2; biased `c` values, grid 2^-128) -/', '', 'namespace %s' % SNS, '', 'open RouteC', '', 'def XS : List Nat := [' + ', '.join((str(B + x) for x in XS)) + ']', '', 'theorem XS_ok : slabsOK XS = true := by decide +kernel', '', 'end %s' % SNS, '']))
    print('wrote', p, len(XS) - 1, 'slabs')
    sys.exit(0)
if mode == 'data':
    UPC, DNC, DM = sys.argv[5:8]
    UP, DN, PM = (UPC, DNC, None)
    G = int(sys.argv[8]) if len(sys.argv) > 8 else 20
else:
    UPC, DNC, UP, DN, DM, PM = sys.argv[5:11]
    G = int(sys.argv[11]) if len(sys.argv) > 11 else 20
boxes, tubes, ranges = T.path_tubes([UPC, DNC], XS)
NUP = sum((1 for _ in open(os.path.join(UPC, 'boxes.jsonl'))))
NDN = len(boxes) - NUP
M = len(XS) - 1
n = 22
ns = 8
rows_cr = {j: T.to_cr(r) for j, r in tubes.items()}
for k, b in enumerate(boxes):
    jl, jh = ranges[k]
    lo, hi = (b['cg'] - b['hN'], b['cg'] + b['hN'])
    assert jl <= jh and jh + 1 < len(XS) and (lo <= XS[jl + 1]) and (jl == 0 or XS[jl] < lo) and (XS[jh] <= hi) and (jh + 2 == len(XS) or hi < XS[jh + 1]), (k, jl, jh)
    w = 2 * b['hN'] // ns
    for j in range(jl, jh + 1):
        for s in range(ns):
            slo, shi = (lo + s * w, lo + (s + 1) * w)
            if slo <= XS[j + 1] and XS[j] <= shi:
                for (ch, rh), (ct, rt) in zip(b['H'][s], rows_cr[j]):
                    assert ct - rt <= ch - rh and ch + rh <= ct + rt
flats = [[x for c, r in rows_cr.get(jj, [[0, 0]] * n) for x in (z(c), r)] for jj in range(M)]
WS = max(8, (max((max(f) for f in flats)).bit_length() + 7) // 8 * 8)
CW = 2 * n * WS
groups = []
for g in range(0, M, G):
    T_ = 0
    for f in reversed(flats[g:g + G]):
        N_ = 0
        for x in reversed(f):
            N_ = N_ << WS | x
        T_ = T_ << CW | N_
    groups.append(T_)
DNS = 'RouteC.' + DM.replace('.', '_')
_dtxt = '\n'.join(['import RC.HOPackDefs4', '', '/-! partc4 census: tube data of %s / %s over the %d slabs of %s: groups of %d slabs, slab j in' % (UP, DN, M, SLM, G), 'group j / %d at bits [(j %% %d) CW, (j %% %d + 1) CW), CW = %d (22 rows [zigzag centre, radius] of %d bits); zero rows outside the path -/' % (G, G, G, CW, WS), '', 'namespace %s' % DNS, '', 'open RouteC', '', 'noncomputable section', '', 'def Tg : List Nat := [' + ',\n  '.join((str(t) for t in groups)) + ']', '', 'def TT : List (List (List Nat)) := (List.range %d).map (fun j =>' % M, '  nth [] (decHp 22 1 %d (Nat.land (Nat.shiftRight (nth 0 Tg (Nat.div j %d)) (Nat.mul (Nat.mod j %d) %d)) (Nat.sub (Nat.shiftLeft 1 %d) 1))) 0)' % (WS, G, G, CW, CW), '', 'end', '', 'end %s' % DNS, ''])
if os.path.exists(path_of(DM)):
    assert open(path_of(DM)).read() == _dtxt, 'existing tube data module differs: ' + path_of(DM)
else:
    os.makedirs(os.path.dirname(path_of(DM)), exist_ok=True)
    open(path_of(DM), 'x').write(_dtxt)
if mode == 'data':
    print('wrote', path_of(DM), len(rows_cr), 'slabs with tubes,', len(groups), 'groups')
    sys.exit(0)
NSU, NSD = ('RouteC.' + UP.replace('.', '_'), 'RouteC.' + DN.replace('.', '_'))
bnames = [(NSU, k) for k in range(NUP)] + [(NSD, k) for k in range(NDN)]
names = ['%s.B%d.b' % (ns_, k) for ns_, k in bnames]
N = len(names)
alts = ' | '.join(['rfl'] * N)
PNS = 'RouteC.' + PM.replace('.', '_')
txt = ['import RC.CensusPath', 'import %s' % SLM, 'import %s' % DM] + ['import %s.Box%d' % (UP, k) for k in range(NUP)] + ['import %s.Box%d' % (DN, k) for k in range(NDN)] + ['', '/-! partc4 census path window with tubes (version 4): %s (%d boxes) joined with %s (%d boxes) -/' % (UP, NUP, DN, NDN), '', 'namespace %s' % PNS, '', 'open RouteC C116L.E3P128 RouteC.RC_HOProg4_X1R %s %s' % (SNS, DNS), '', 'noncomputable def bs : List HBox := [' + ', '.join(names) + ']', '', 'theorem pairs_ok : chkPairsHb bs = true := by decide +kernel', '']
for i, (ns_, k) in enumerate(bnames):
    jl, jh = ranges[i]
    txt.append('theorem slab%d : boxSlabs 22 %s.B%d.b 8 %s.B%d.H XS TT %d %d = true := by decide +kernel' % (i, ns_, k, ns_, k, jl, jh))
txt += ['', 'theorem all_ok : ∀ x ∈ bs, chkHB 22 10 5 prog outs x = true := by', '  intro x hx', '  simp only [bs, List.mem_cons, List.mem_nil_iff, or_false] at hx', '  rcases hx with ' + alts] + ['  · exact %s.B%d.box_ok' % (ns_, k) for ns_, k in bnames] + ['', 'theorem box_all : ∀ x ∈ bs, ∃ H jl jh, hullBox x 8 H = true ∧ satBox 1 x 8 H = true ∧ boxSlabs 22 x 8 H XS TT jl jh = true := by', '  intro x hx', '  simp only [bs, List.mem_cons, List.mem_nil_iff, or_false] at hx', '  rcases hx with ' + alts] + ['  · exact ⟨%s.B%d.H, _, _, %s.B%d.hull_ok, %s.B%d.sat_ok, slab%d⟩' % (ns_, k, ns_, k, ns_, k, i) for i, (ns_, k) in enumerate(bnames)] + ['', '/-- Every `c` of the path range has a zero in the `K`-region of a covering box, unique in its `r`-region, passing the box', 'saturation list, and inside the tube box of every slab containing `c`. -/', 'theorem window (c : ℝ) (h1 : cLoH %s ≤ c) (h2 : c ≤ cHiH %s) :' % (names[-1], names[0]), '    ∃ x ∈ bs, cLoH x ≤ c ∧ c ≤ cHiH x ∧', '      ∃ z : Fin 22 → ℝ, InRegion 22 x x.K c z ∧ (∀ j : Fin 22, sysF (22 + 1) prog outs j (ext 22 z c) = 0) ∧', "        (∀ z' : Fin 22 → ℝ, InRegion 22 x x.r c z' → (∀ j : Fin 22, sysF (22 + 1) prog outs j (ext 22 z' c) = 0) → z' = z) ∧", '        GenX1R (zc 11 z) ∧', '        ∀ j, j + 1 < XS.length → val (nth 0 XS j) ≤ c → c ≤ val (nth 0 XS (j + 1)) → InHB (zr z) (nth [] TT j) := by', '  obtain ⟨x, hx, hl, hh, z, hz, hs, hu, _, g1, ht⟩ := windowHbT (ns := 8) (chart := 1) (by norm_num) (by norm_num) %s' % names[0], '    [' + ', '.join(names[1:]) + '] all_ok (chkPairsHb_chn _ _ pairs_ok) XS_ok box_all (by norm_num) (by norm_num) c', '    (by simpa using h1) h2', '  exact ⟨x, hx, hl, hh, z, hz, hs, hu, g1 (by norm_num), ht⟩', '', 'def loN : Nat := %d' % (B + boxes[-1]['cg'] - boxes[-1]['hN']), '', 'def hiN : Nat := %d' % (B + boxes[0]['cg'] + boxes[0]['hN']), '', 'theorem lo_eq : cLoH %s = val loN := by' % names[-1], '  rw [cLoH_eq _ (by decide +kernel)]', '  congr 1 <;> decide +kernel', '', 'theorem hi_eq : cHiH %s = val hiN := by' % names[0], '  rw [cHiH_eq]', '  congr 1 <;> decide +kernel', '', 'theorem path_ok : PathOK XS (val loN) (val hiN) TT := fun c h1 h2 => by', '  obtain ⟨_, _, _, _, z, _, hs, _, hg, ht⟩ := window c (by rw [lo_eq]; exact h1) (by rw [hi_eq]; exact h2)', '  exact ⟨z, hs, hg, ht⟩', '', '#print axioms window', '#print axioms path_ok', '', 'end %s' % PNS, '']
open(path_of(PM), 'x').write('\n'.join(txt))
print('wrote', path_of(DM), path_of(PM), N, 'boxes,', len(rows_cr), 'slabs with tubes,', len(groups), 'groups')
