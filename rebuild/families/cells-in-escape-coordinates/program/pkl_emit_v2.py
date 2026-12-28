#!/usr/bin/env python3
"""pkl_emit_v2"""
import json, os, subprocess, sys
sys.set_int_max_str_digits(0)

HD = ['set_option autoImplicit false', 'set_option maxRecDepth 1000000', 'set_option maxHeartbeats 0', '']
T3 = 'List (Nat × Nat × Nat)'


def ins(t):
    op, a = t[0], t[1:]
    if op in ('cst', 'cstD'): return '.%s %s' % (op, ' '.join('(%d)' % x for x in a[:2]) + (' %d' % a[2] if len(a) > 2 else ''))
    if op == 'kmul': return '.kmul %d (%d) (%d)' % tuple(a)
    return '.%s %s' % (op, ' '.join('%d' % x for x in a))


def num(x): return 'nat_lit 0x%x' % x if x > 1 << 60 else str(x)
def pairs(st): return '[' + ', '.join('(%s, %s)' % (num(p[0]), num(p[1])) for p in st) + ']'


def write_new(p, s):
    if os.path.exists(p):
        if open(p).read() != s: raise SystemExit('EXISTS with other content: ' + p)
        return
    os.makedirs(os.path.dirname(p), exist_ok=True)
    with open(p, 'x') as f: f.write(s)


def cert_lean(C, i, pkg, chart):
    N, KR, KM = C['N'], 'K%d' % C['LR'], 'K%d' % C['LM']; DXR, DXM = C.get('DXR', 10), C.get('DXM', 6)
    L = ['namespace C%d' % i,
         'noncomputable def radN : List Nat := [%s]' % ', '.join(map(num, C['radN'])), 'noncomputable def rinN : List Nat := [%s]' % ', '.join(map(num, C['rinN'])),
         'noncomputable def pcs : List (List ((Nat × Nat × Nat) × Int)) := [%s]' % ', '.join('[' + ', '.join('((%d, %d, %d), (%d))' % (t[0], t[1], t[2], c) for t, c in cs) + ']' for cs in C['pcs']),
         'noncomputable def parSt : List (List (Nat × Nat)) := [%s]' % ', '.join(pairs(st) for st in C['par_st']), 'noncomputable def lamSt : List (List (Nat × Nat)) := [%s]' % ', '.join(pairs(st) for st in C['lam_st']),
         'noncomputable def cenSt : List (List (Nat × Nat)) := [%s]' % ',\n  '.join(pairs(st) for st in C['cen_st']),
         'noncomputable def ySt : List (List (List (Nat × Nat))) := [%s]' % ',\n  '.join('[' + ', '.join(pairs(e) for e in row) + ']' for row in C['Y_st']),
         'theorem ok : PKL.Fast.certOKF %s %s %d %d %d (monos %d) (monos %d) pcs parSt lamSt cenSt ySt radN rinN %d %s.body %s.outB %sJ.prog2 %sJ.out2 = true := by decide +kernel' % (KR, KM, DXR, DXM, C['wd'], C['DC'], C['DY'], N, chart, chart, chart, chart),
         'end C%d' % i, '']
    return L


def heavy_lean(C, i, q, chart):
    N, KR, KM = C['N'], 'K%d' % C['LR'], 'K%d' % C['LM']; d = '(monos %d) (monos %d)' % (C['DC'], C['DY']); b, o = chart + '.body', chart + '.outB'; c = '%s.C%d.' % (q, i)
    te = 'PK2.tenv1 %s %d %s %spcs %sparSt %slamSt %d u' % (KR, C['wd'], d, c, c, c, N); sy = 'progSys (%d + 3) %d (PK2.buildProg1 %d %s) (PK2.buildOut1 %d %s) (PK2.parV2 %s %d %s %spcs %sparSt %slamSt u)' % (N, N, N, b, N, o, KR, C['wd'], d, c, c, c)
    return ['/-- hypothesis `htube` of `NPAPK.exF_of_pk2G` -/', 'theorem htube%d : ∀ u : ℕ → ℝ, ∃ y : ℕ → ℂ,' % i,
            '    (∀ i < %d, PK2.chartRow %d %s %s (PK2.Xv1 %d (%s y)) (%s y) i = 0) ∧' % (N, N, b, o, N, te, te),
            '    (∀ a < 2 * %d, |zr (%s) y a - zr (%s) (PK2.cenV %s %d (monos %d) %scenSt u) a| ≤ (%srinN.getD a 0 : ℝ) / 2 ^ %s.S) :=' % (N, sy, sy, KR, C['wd'], C['DC'], c, c, KR),
            '  PKL.cert_htube %s_lok %s_lok rfl rfl %sH.hwf %sH.hout (PKL.Fast.certOK_of_F PKL.Fast.kitF_%s PKL.Fast.kitF_%s %sJ.cse %sok)' % (KR, KM, chart, chart, KR, KM, chart, c), '']


def main():
    od, pkg, chart, mod = sys.argv[1:5]; CS = [json.load(open(f)) for f in sys.argv[5:]]; C0 = CS[0]; N = C0['N']; ch = '%s.%s' % (pkg, chart); q = '%s.%s' % (pkg, mod)
    for f, C in zip(sys.argv[5:], CS):
        assert C.get('builder') == 'XGSingleV1.buildProg1' and C.get('params') == 'ppoly', f
        assert C['body'] == C0['body'] and C['outB'] == C0['outB'] and C['N'] == N, 'other chart: ' + f
        assert C.get('rinN') and len(C['rinN']) == 2 * N == len(C['radN']) and len(C['cen_st']) == N, f
    P = lambda n: os.path.join(od, *(pkg.split('.') + [n + '.lean']))
    write_new(P(chart), '\n'.join(['import MixHoTM.V0Core', ''] + HD + ['/-! # %s: chart body, light copy (pkl_emit_v2.py), rows file `%s` -/' % (ch, os.path.basename(C0['rows'])), '', 'namespace ' + ch, 'open MixHoTM.V0', '',
              'noncomputable def body : List Ins := [%s]' % ', '.join(ins(t) for t in C0['body']), '', 'noncomputable def outB : List Nat := [%s]' % ', '.join(map(str, C0['outB'])), '', 'end ' + ch]) + '\n')
    write_new(P(chart + 'H'), '\n'.join(['import PK2.XGRelocV1', 'import ' + ch, ''] + HD + ['namespace %sH' % ch, '', 'theorem hwf : PK2.wfB (%d + 3) %s.body = true := by decide +kernel' % (N, ch),
              'theorem hout : ∀ i < %d, %s.outB.getD i 0 < %d + 3 + %s.body.length := by decide +kernel' % (N, ch, N, ch), '', 'end %sH' % ch]) + '\n')
    if not os.path.exists(P(chart + 'J')):
        cs = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'cse_v1.py'); subprocess.run([sys.executable, '-I', cs, P(chart), str(N), ch + 'J', P(chart + 'J'), ch], check=True)
    L = ['import PKL.CertF', 'import ' + ch, 'import %sJ' % ch, ''] + HD + ['/-! # %s: light whole-box certificates (pkl_emit_v2.py)%s -/' % (q, ''.join('\n* C%d: %s' % (i, os.path.basename(f)) for i, f in enumerate(sys.argv[5:]))), '', 'namespace ' + q, 'open MixTM5 MixTMKitsW192', '']
    for i, C in enumerate(CS): L += cert_lean(C, i, pkg, ch)
    write_new(P(mod), '\n'.join(L + ['end ' + q]) + '\n')
    H = ['import PKL.CertFS', 'import MixTMKitLok192V1', 'import %sH' % ch, 'import %sJ_ok' % ch, 'import ' + q, '', 'set_option autoImplicit false', 'set_option linter.all false', '', 'namespace %sH' % q, 'open MixTM5 MixTMS MixTMKitsW192 MixHoTM.Sem MixHoTM.KG MixHoTM.Chk', '']
    for i, C in enumerate(CS): H += heavy_lean(C, i, q, ch)
    write_new(P(mod + 'H'), '\n'.join(H + ['end %sH' % q, '', '#print axioms %sH.htube0' % q]) + '\n')
    print(q, len(CS), 'certificates, N', N, 'body', len(C0['body']))


if __name__ == '__main__': main()
