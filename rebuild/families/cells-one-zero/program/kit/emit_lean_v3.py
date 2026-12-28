"""Lean text of a pair certificate; helpers for lists of numbers."""
import json
import os
import sys

sys.dont_write_bytecode = True
sys.set_int_max_str_digits(0)
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import pk2_mixtm5_twin_v1 as MT  # noqa: E402


def ins_lean(t):
    op = t[0]
    if op == 'var':
        return '.var %d' % t[1]
    if op == 'cst':
        return '.cst (%d) (%d)' % (t[1], t[2])
    if op in ('add', 'sub', 'mul'):
        return '.%s %d %d' % (op, t[1], t[2])
    if op == 'neg':
        return '.neg %d' % t[1]
    if op == 'kmul':
        return '.kmul %d (%d) (%d)' % (t[1], t[2], t[3])
    if op == 'pow':
        return '.pow %d %d' % (t[1], t[2])
    if op == 'cstD':
        return '.cstD (%d) (%d) %d' % (t[1], t[2], t[3])
    raise ValueError(t)


def pairs_lean(st):
    return '[' + ', '.join('(%d, %d)' % (int(p[0]), int(p[1])) for p in st) + ']'


def monos_lean(D):
    return '[' + ', '.join('(%d, %d, %d)' % m for m in MT.monos(D)) + ']'


HDR = ['set_option autoImplicit false', 'set_option maxRecDepth 1000000', 'set_option maxHeartbeats 0', '']
OPEN = 'open MixHoTM.V0 MixHoTM.Eval MixHoTM.ChkE MixTM5 MixTMS MixTMKitsW192 PK2'


def main():
    C = json.load(open(sys.argv[1]))
    assert C.get('engine') == 'mixtm5', 'not a mixtm5 certificate'
    mod = sys.argv[2]
    od = sys.argv[3]
    LR, LM = C['LR'], C['LM']
    assert 0 <= LM <= LR <= 12, 'MixTMKitsW192 has K0..K12'
    KR, KM = 'K%d' % LR, 'K%d' % LM
    nu = len(C['cen_st'])
    assert len(C['Y_st']) == nu and len(C['lam_st']) == nu and len(C['out']) == nu
    kpar = len(C['par_st']) + len(C['lam_st'])
    src = os.path.basename(sys.argv[1])
    L = []
    w = L.append
    w('import PK2.XGMixV1')
    w('import MixTMKitLok192V1')
    w('')
    L += HDR
    w('/-! # PK2.%s (generated from %s): data of one pair-tube certificate' % (mod, src))
    w('')
    w('MixTM5 engine: residual kit `MixTMKitsW192.%s` (outer degree 10), slope kit `%s` (outer degree 6), scale `2^-%d`; %d kept rows,'
      % (KR, KM, C['SDATA'], nu))
    w('%d parameter registers. -/' % kpar)
    w('')
    w('namespace PK2.%s' % mod)
    w('')
    w(OPEN)
    w('')
    w('def wd : ℕ := %d' % C['wd'])
    w('')
    w('noncomputable def ts6 : List (ℕ × ℕ × ℕ) := ' + monos_lean(6))
    w('')
    w('noncomputable def ts1 : List (ℕ × ℕ × ℕ) := ' + monos_lean(1))
    w('')
    w('noncomputable def prog : List Ins := [' + ', '.join(ins_lean(t) for t in C['prog']) + ']')
    w('')
    w('noncomputable def out : List ℕ := [' + ', '.join(str(o) for o in C['out']) + ']')
    w('')
    w('def regE : ℕ := %d' % C['regE'])
    w('')
    w('noncomputable def radN : List ℕ := [' + ', '.join(str(r) for r in C['radN']) + ']')
    w('')
    w('noncomputable def parSt : List (List (ℕ × ℕ)) := [' + ',\n  '.join(pairs_lean(st) for st in C['par_st']) + ']')
    w('')
    w('noncomputable def lamSt : List (List (ℕ × ℕ)) := [' + ',\n  '.join(pairs_lean(st) for st in C['lam_st']) + ']')
    w('')
    w('noncomputable def cenSt : List (List (ℕ × ℕ)) := [' + ',\n  '.join(pairs_lean(st) for st in C['cen_st']) + ']')
    w('')
    w('noncomputable def ySt : List (List (List (ℕ × ℕ))) := [' + ',\n  '.join(
        '[' + ', '.join(pairs_lean(ent) for ent in row) + ']' for row in C['Y_st']) + ']')
    w('')
    w('noncomputable def parR : List (XG CT) := parSt.map (gdataX %s wd ts6) ++ lamSt.map (gdataX %s wd ts1)' % (KR, KR))
    w('noncomputable def parM : List (XG CT) := parSt.map (gdataXM %s %s wd ts6) ++ lamSt.map (gdataXM %s %s wd ts1)' % (KR, KM, KR, KM))
    w('noncomputable def envR : List (XG CT) := parR ++ cenSt.map (gdataX %s wd ts6)' % KR)
    w('noncomputable def envM : List (XG CT) := parM ++ (List.range %d).map (fun l =>' % nu)
    w('  gwiden (imix %s %s_lok) (gdataXM %s %s wd ts6 (cenSt.getD l [])) (radN.getD l 0 + radN.getD (%d + l) 0))' % (KM, KM, KR, KM, nu))
    w('noncomputable def envE : List (XG CT) := parR ++ (List.range %d).map (fun l =>' % nu)
    w('  gwiden (imix %s %s_lok) (gdataX %s wd ts6 (cenSt.getD l [])) (radN.getD l 0 + radN.getD (%d + l) 0))' % (KR, KR, KR, nu))
    w('noncomputable def YR : List (List (XG CT)) := ySt.map (fun row => row.map (gdataX %s wd ts1))' % KR)
    w('noncomputable def YM : List (List (XG CT)) := ySt.map (fun row => row.map (gdataXM %s %s wd ts1))' % (KR, KM))
    w('')
    w('def insOKb : Ins → Bool')
    w('  | .pow _ m => decide (2 ≤ m)')
    w('  | _ => true')
    w('')
    w('theorem progOK_of_b (p : List Ins) (h : p.all insOKb = true) : ProgOK p := by')
    w('  intro ins hins')
    w('  have := List.all_eq_true.mp h ins hins')
    w('  cases ins <;> simp_all [insOKb, InsOK]')
    w('')
    w('end PK2.%s' % mod)
    IR, IM = '(imix %s %s_lok)' % (KR, KR), '(imix %s %s_lok)' % (KM, KM)
    checks = {
        'K': ('prog_ok', ['/-- the program side conditions -/',
                          'theorem prog_ok : ProgOK prog := progOK_of_b prog (by decide +kernel)',
                          '',
                          'theorem out_len : out.length = %d := by decide +kernel' % nu]),
        'R': ('check_row', ['/-- the Krawczyk row test (residual pass on kit %s, slope pass on kit %s) -/' % (KR, KM),
                            'theorem check_row : rowTestG %s.S %d' % (IR, nu),
                            '    (ANg %s 10 %d YR (resOuts (xopsG %s 10) envR prog out))' % (IR, nu, IR),
                            '    (BNg %s 6 %d YM (slopeOuts (xopsG %s 6) %d %d envM prog out)) radN = true := by' % (IM, nu, IM, kpar, nu),
                            '  decide +kernel']),
        'E': ('check_excl', ['/-- the boundary-circle exclusion on the dropped (Schur-modified, rotated) row over the box environment -/',
                             'theorem check_excl : exclTestG %s' % IR,
                             '    ((resOuts (xopsG %s 10) envE prog [regE]).getD 0 (gzero %s)) = true := by' % (IR, IR),
                             '  decide +kernel']),
    }
    paths = []
    for suf, (thm, body) in checks.items():
        CL = ['import PK2.%s' % mod, ''] + HDR + \
             ['/-! # PK2.%s%s (generated by program): kernel check of PK2.%s -/' % (mod, suf, mod), '',
              'namespace PK2.%s' % mod, '', OPEN, ''] + body + \
             ['', 'end PK2.%s' % mod, '', '#print axioms PK2.%s.%s' % (mod, thm)]
        if suf == 'K':
            CL.append('#print axioms PK2.%s.out_len' % mod)
        p = os.path.join(od, mod + suf + '.lean')
        open(p, 'x').write('\n'.join(CL) + '\n')
        paths.append(p)
    p = os.path.join(od, mod + '.lean')
    open(p, 'x').write('\n'.join(L) + '\n')
    paths.append(p)
    for p in paths:
        print('wrote', p, os.path.getsize(p))


if __name__ == '__main__':
    main()
