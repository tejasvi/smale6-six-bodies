#!/usr/bin/env python3
"""the chart modules of the flat chart, once for all surfaces: FWSE.CF (rows of wchart_v2 as a program), FWSE.CFJ, CFJ_ok (joined program), FWSE.CFK (traces of the rows and of the light kill, `ch` for every data `C`), FWSE.CFS (the twelve data T013.C ..)."""
import sys, os, subprocess
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [HERE, os.path.join(HERE, '..', 'pk2fast_v2'), os.path.join(HERE, '..')]
import pk2_gen_v7 as G, wchart_v2 as WC
from emit_lean_v3 import ins_lean
SRC = sys.argv[1]; F = SRC + '/FWSE/'; os.makedirs(F, exist_ok=True); fn = F + 'rows_flat.py'; WC.rowsfile(0, 1, 2, fn); RM = G.load_rows(fn); body, outB = G.chart_body(RM, RM.NX); assert RM.NX == 10
opt = 'set_option autoImplicit false\nset_option maxRecDepth 1000000\nset_option maxHeartbeats %d\n\n'; N = 11
b, o = '[' + ', '.join(ins_lean(t) for t in body) + ']', '[' + ', '.join(map(str, outB)) + ']'
open(F + 'CF.lean', 'w').write('import MixHoTM.V0Core\n\n' + opt % 0 + '/-! # FWSE.CF (k2bFold1, 2026-12-24): rows of the flat chart as a program: unknowns of chart Z, parameters t, g, lam, masses t^3, t^2 g w^2, g w^2, lam t^2 g w^2 with w = 1 + t^2 at the places i, j, k, l (escape surface S(i;j,k): g = 1) -/\n\nnamespace FWSE.CF\nopen MixHoTM.V0\n\nnoncomputable def body : List Ins := %s\n\nnoncomputable def outB : List Nat := %s\n\nend FWSE.CF\n' % (b, o))
subprocess.run([sys.executable, '-B', HERE + '/fwb1_cse_v1.py', F + 'CF.lean', '10', 'FWSE.CFJ', F + 'CFJ.lean', 'FWSE.CF'], check=True)
def killprog():   # S psi^2, T psi^2 and the three outputs; registers 0..9 unknowns, 10 psi, 11..13 = t, g, lam
    B = []
    def op(*t): B.append(t); return N + 2 + len(B)
    t, g, lam = 11, 12, 13; one = op('cst', 1, 0); t2 = op('mul', t, t); w = op('add', one, t2); w2 = op('mul', w, w); M2 = op('mul', g, w2); M = [op('mul', t2, t), op('mul', t2, M2), M2]; M.append(op('mul', lam, M[1])); mu = lambda i, r: op('mul', M[i], r)
    S = op('add', mu(0, op('add', op('add', M[1], M[2]), M[3])), op('add', mu(1, op('add', M[2], M[3])), mu(2, M[3])))
    a = op('add', mu(0, op('add', mu(1, 4), mu(2, 5))), mu(1, mu(2, 6))); q = op('add', op('add', mu(0, 7), mu(1, 8)), mu(2, 9)); T = op('add', op('mul', op('mul', 3, 3), a), mu(3, q))
    ps = op('mul', 10, 10); S, T = op('mul', S, ps), op('mul', T, ps); s = op('kmul', S, 128, 0); return B, [op('sub', S, T), op('add', s, op('kmul', T, 64, 112)), op('add', s, op('kmul', T, 64, -112))]
if __name__ == '__main__':
    kb, ko = killprog()
    simp = ('simp (config := { maxSteps := 400000000 }) only [%s, ceval, varsP, List.nil_append,\n    List.cons_append, Nat.reduceAdd, List.foldl_cons, List.foldl_nil, cstep, chartEnv, Nat.ofNat_pos, ↓reduceIte,\n    Nat.one_lt_ofNat, Nat.reduceLT, Nat.lt_add_one, lt_self_iff_false, tsub_self, Nat.reduceSub, rget, List.length_cons,\n'
            '    List.length_nil, zero_add, Nat.add_one_sub_one, List.getD_eq_getElem?_getD, getElem?_pos, List.getElem_cons_succ,\n    List.getElem_cons_zero, Option.getD_some, tsub_zero] at hR')
    out = lambda name: '    simp (config := { maxSteps := 400000000 }) only [%s, rget, List.length_cons, List.length_nil,\n      Nat.reduceAdd, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, zero_add, tsub_zero] <;>' % name
    L = ['import FWSE.ZKill', 'import FWSE.CF', 'import FWSE.CFJ', 'import FWSE.CFJ_ok', '', opt % 8000000 + '/-! # FWSE.CFK (k2bFold1, 2026-12-24): the flat chart: the traced rows are `rowZ` with the masses `Mf`, the traced kill, and the instance of `FWSE.Z.ChartZ` for EVERY data `C` (which body sits at which place) -/', '', 'namespace FWSE.CF', '', 'open MixHoTM.V0 MixHoTM.Sem PK2 PK2.RG UTRS0M FWSE.Z', '',
         'theorem m0 (p : ℕ → ℂ) : Mf p 0 = p 0 ^ 3 := rfl', 'theorem m1 (p : ℕ → ℂ) : Mf p 1 = p 0 ^ 2 * (p 1 * (1 + p 0 ^ 2) ^ 2) := rfl', 'theorem m2 (p : ℕ → ℂ) : Mf p 2 = p 1 * (1 + p 0 ^ 2) ^ 2 := rfl', 'theorem m3 (p : ℕ → ℂ) : Mf p 3 = p 2 * (p 0 ^ 2 * (p 1 * (1 + p 0 ^ 2) ^ 2)) := rfl', '',
         '/-- **the traced rows** -/', 'theorem row (x p : ℕ → ℂ) : ∀ i < 10, chartRow 10 body outB x p i = rowZ (Mf p) x i := by', '  intro i hi', '  unfold chartRow', '  generalize hR : body.foldl (cstep (chartEnv 10 x p)) (ceval (chartEnv 10 x p) (varsP (10 + 3))) = R', '  ' + simp % 'body', '  subst hR', '  interval_cases i <;>', out('outB'), '    simp only [cmk, rowZ, Ac, m0, m1, m2, m3] <;>', '    push_cast <;>', '    ring1', '',
         '/-- the program of the three outputs of the light kill -/', 'def nzB : List Ins := [%s]' % ', '.join(ins_lean(t) for t in kb), 'def nzO : List ℕ := [%s]' % ', '.join(map(str, ko)), '',
         'theorem krow (x p : ℕ → ℂ) : ∀ i < 3, chartRow 11 nzB nzO x p i = killF (Mf p) x i * x 10 ^ 2 := by', '  intro i hi', '  unfold chartRow', '  generalize hR : nzB.foldl (cstep (chartEnv 11 x p)) (ceval (chartEnv 11 x p) (varsP (11 + 3))) = R', '  ' + simp % 'nzB', '  subst hR', '  interval_cases i <;>', out('nzO'), '    simp only [cmk, killF, SZ, TZ, m0, m1, m2, m3] <;>', '    push_cast <;>', '    ring1', '',
         'theorem Mfun (C : CD) (p : ℕ → ℂ) : C.M p = Mf p := funext (C.M_eq p)', '',
         '/-- **the chart**, for every surface -/', 'theorem ch (C : CD) : ChartZ C body outB FWSE.CFJ.prog2 FWSE.CFJ.out2 FWSE.CFJ.mp nzB nzO where', '  ok := trivial', '  cse := FWSE.CFJ.cse', '  wf := by decide +kernel', '  out := by decide +kernel', '  row := fun x p i hi => by rw [Mfun]; exact row x p i hi', '  kwf := by decide +kernel', '  kout := by decide +kernel', '  kpr := PKL.progOK_of_b _ (by decide +kernel)', '  krow := fun x p i hi => by rw [Mfun]; exact krow x p i hi', '', 'end FWSE.CF', '', '#print axioms FWSE.CF.ch', '']
    open(F + 'CFK.lean', 'w').write('\n'.join(L)); vec = lambda v: '![' + ', '.join(map(str, v)) + ']'
    L = ['import FWSE.ZBase', '', opt % 400000 + '/-! # FWSE.CFS (k2bFold1, 2026-12-24): the data of the flat charts, `Sijk.C` for the surface `S(i;j,k)` with the fourth body `l` at place 3 -/', '']
    for i in range(4):
        for j in range(4):
            for k in range(j + 1, 4):
                if i in (j, k): continue
                pl = [i, j, k, WC.fourth(i, j, k)]; inv = [pl.index(q) for q in range(4)]; L += ['/-- the surface S(%d;%d,%d) -/' % (i, j, k), 'def FWSE.S%d%d%d.C : FWSE.Z.CD := ⟨⟨%s, %s, by decide, by decide⟩⟩' % (i, j, k, vec(pl), vec(inv))]
    open(F + 'CFS.lean', 'w').write('\n'.join(L) + '\n'); print('chart: body', len(body), 'kill', len(kb))
