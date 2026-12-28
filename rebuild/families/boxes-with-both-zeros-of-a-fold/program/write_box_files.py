"""write_box_files.py OUT MODULE .. : the files of the boxes with two zeros of the fold (both zeros of a fold of the zero set in one box of masses).
MODULE   PCCNFB.F2L.T<CHART>b<number>, PCCNFB.F2L.RCF12<CODE>b<number>   (the theorem row_ok: the equations, written with both zeros at once, pass the test of the certificate on this box)
         PCCNFBL.T<CHART>b<number>L     (the same data and the fast check that row_ok rests on)
A line "@FILE" instead of a module: one module a line. OUT = "-": nothing is written, one line a module: name TAB SHA-256.
Every box: its line in data/boxes/<chart>.boxes.jsonl (centre, half widths, an approximate zero), the equations of the chart in data/charts/. The polynomials are fitted in floating point, then everything is
decided with integers. data/forms.tsv says with the digits of which kind of processor a box was made; kit/digits.py gives them on every processor, see README.md."""
import json, os, re, sys, time
from fractions import Fraction as Q
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); sys.path.insert(0, ROOT + '/program/kit')
import numpy as np, pk2fast_v3 as K2
def pairs_lean(st):
    return '[' + ', '.join('(%d, %d)' % (int(p[0]), int(p[1])) for p in st) + ']'
KE = {}
KIND = {'amd512': 'a', 'intel512': 'b', 'avx2': 'd'}
FORMS = dict(l.rstrip('\n').split('\t')[:2] for l in open(ROOT + '/data/forms.tsv') if l.strip())
def kernel(rows, prm, form):
    K2.digits.FORM = form
    if (rows, prm, form) not in KE: KE[rows, prm, form] = K2.Kernel(rows, *prm)
    return KE[rows, prm, form]
BX = {}
FAM = {}
def where(mod):
    """(chart, box list, line in it) of the box mod"""
    g = re.fullmatch(r'T([A-Z0-9]+?)b([0-9]+)', mod)
    if g: return g.group(1), ROOT + '/data/boxes/' + g.group(1).lower() + '.boxes.jsonl', int(g.group(2))
    g = re.fullmatch(r'RCF12([A-Z][0-9]+)b([0-9]+)', mod); no = int(g.group(2))
    if not FAM: FAM.update((l.split('\t')[0], l.rstrip('\n').split('\t')[1:]) for l in open(ROOT + '/data/families.tsv') if l[:1] != '#')
    X, fs = FAM[g.group(1)]
    for q in fs.split(','):
        f = ROOT + '/data/boxes/' + q
        if f not in BX: BX[f] = [json.loads(l) for l in open(f)]
        if no < len(BX[f]): return X, f, no
        no -= len(BX[f])
    raise KeyError('no box list has this number')
def box(mod, SIGN):
    """line and certificate of the box mod = T<CHART>b<number>"""
    X, f, no = where(mod); rows = ROOT + '/data/charts/rows_fb2_' + (X if X[:3] == 'F12' else X.lower()) + '.py'
    if f not in BX: BX[f] = [json.loads(l) for l in open(f)]
    r0 = BX[f][no]; c = [r0['c'], r0['h'], [list(a) for a in r0['x']], None, r0['prm']]
    if SIGN:
        import importlib.util as U; s_ = U.spec_from_file_location('r', rows); M_ = U.module_from_spec(s_); s_.loader.exec_module(M_); J_ = M_.J; f_ = 1 if J_ < 4 else -1
        fl = [(-1 if k < 4 else 1) for k in range(10)] + [(f_ if k < 4 else -f_) for k in range(10) if k != J_] + [1]; c[2] = [[a * g, b * g] for (a, b), g in zip(c[2], fl)]
    p0 = [Q(a) for a in c[0]]; H = [Q(a) for a in c[1]]; D0 = [a * 2 ** 64 for a in p0]; D1 = [a * 2 ** 64 for a in H]; assert all(a.denominator == 1 for a in D0 + D1) and c[4] in ([6, 3, 8, 6], [8, 3, 10, 6])
    E8 = c[4][0] == 8; KR, RN, TS, KIT = ('K10', 'rowN8', 'ts8', 'RowKitN2') if E8 else ('K8', 'rowN', 'ts6', 'RowKitN1')
    r = kernel(rows, tuple(c[4]), KIND[FORMS[mod]]).cell([float(a) for a in p0], [float(a) for a in H], np.array([complex(*a) for a in c[2]]), certout=True)
    if r['rc'] != 0: raise RuntimeError('refused %s %s' % (r.get('why'), r.get('worst')))
    return c, r['cert'], X, no, f, D0, D1

def texts(mod, SIGN=0, NS='PCCNFB.F2L'):
    """(light text, heavy text) of the box module mod"""
    c, C, X, no, f, D0, D1 = box(mod, SIGN); chart = 'PCCNFB2' + X + 'V1'; E8 = c[4][0] == 8; KR, RN, TS, KIT = ('K10', 'rowN8', 'ts8', 'RowKitN2') if E8 else ('K8', 'rowN', 'ts6', 'RowKitN1')
    assert len(C['radN']) == 40 and len(C['rinN']) == 40 and len(C['cen_st']) == 20, 'cert shape'
    il = lambda v: '[' + ', '.join('(%d)' % a for a in v) + ']'; nl = ',\n  '; d0 = [int(a) for a in D0]; d1 = [int(a) for a in D1]
    pcs = '[[((0, 0, 0), (%d)), ((1, 0, 0), (%d))], [((0, 0, 0), (%d)), ((0, 1, 0), (%d))], [((0, 0, 0), (%d)), ((0, 0, 1), (%d))]]' % (d0[0], d1[0], d0[1], d1[1], d0[2], d1[2])
    cen = '[' + nl.join(pairs_lean(st) for st in C['cen_st']) + ']'; yst = '[' + nl.join('[' + ', '.join(pairs_lean(e) for e in row) + ']' for row in C['Y_st']) + ']'
    rad = '[' + ', '.join(str(a) for a in C['radN']) + ']'; rin = '[' + ', '.join(str(a) for a in C['rinN']) + ']'
    O = 'set_option autoImplicit false\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n'; L = f'PCCNFBL.{mod}L'; Lt = f'PCCNFBL.Lt{X}'; Cs = f'PCCNFBL.Cse{X}'
    args = f"{KR} K6 10 6 96 PCCNFBL.TsV1.{TS} PCCNFBL.TsV1.tsY pcs parSt lamSt cenSt ySt radN rinN 20"
    light = (f"""import PKLF.FastV3
import PCCNFBL.TsV1
import {Lt}
import {Cs}

{O}
/-! # {L} (fbn/py/emit_pkl_v1.py, {os.path.basename(f)} box {no}, sign {SIGN}): light fast row test of one box with both zeros, centre {' '.join(c[0])}, half widths {' '.join(c[1])} -/

namespace {L}
open MixTM5 MixTMKitsW192

noncomputable def radN : List Nat := {rad}
noncomputable def rinN : List Nat := {rin}
noncomputable def pcs : List (List ((Nat × Nat × Nat) × Int)) := {pcs}
noncomputable def parSt : List (List (Nat × Nat)) := [{', '.join(['[]'] * 20)}]
noncomputable def lamSt : List (List (Nat × Nat)) := []
noncomputable def cenSt : List (List (Nat × Nat)) := {cen}
noncomputable def ySt : List (List (List (Nat × Nat))) := {yst}
theorem ok : (PKL.sideL {KR} pcs parSt lamSt cenSt 20 {Lt}.body {Lt}.outB && PKL.Fast.rowRinF {args} {Cs}.prog2 {Cs}.out2) = true := by decide +kernel

end {L}
""")
    heavy = (f"""import PKLF.KitsV1
import PKL.CertV1
import {Cs}_ok
import {L}
import PCCNFB.{KIT}
import PK2.{chart}

{O}
/-! # {NS}.{mod} (fbn/py/emit_pkl_v1.py, {os.path.basename(f)} cell {no}): both zeros of the fold in one box, centre {' '.join(c[0])}, half widths {' '.join(c[1])}; row_ok from the light fast check {L}.ok -/

namespace {NS}.{mod}
open PCCNFB MixHoTM.V0 MixTM5 MixTMKitsW192

noncomputable def c : List ℤ := {il(d0)}
noncomputable def h : List ℤ := {il(d1)}
noncomputable def cenSt : List (List (ℕ × ℕ)) := {cen}
noncomputable def radN : List ℕ := {rad}
noncomputable def ySt : List (List (List (ℕ × ℕ))) := {yst}
theorem row_ok : {RN} 20 PK2.{chart}.body PK2.{chart}.outB c h cenSt radN ySt = true := by
  have hR := PKL.Fast.rowRinL_of_F 10 6 96 PCCNFBL.TsV1.{TS} PCCNFBL.TsV1.tsY {L}.pcs {L}.parSt {L}.lamSt {L}.cenSt {L}.ySt {L}.radN {L}.rinN 20
    PKL.Fast.kitF_{KR} PKL.Fast.kitF_K6 {Cs}.cse ((Bool.and_eq_true _ _).mp {L}.ok).2
  rw [PKL.rowRinL_eq {KR} K6 {KR}_lok K6_lok] at hR
  exact (PK2.rowRin_split hR).1
theorem cen_ok : cenSt.length = 20 := by decide +kernel

end {NS}.{mod}

#print axioms {NS}.{mod}.row_ok
""")
    return light, heavy

def one_step(mod, SIGN=0):
    """the same box in the older form: row_ok is decided in the file itself"""
    c, C, X, no, f, D0, D1 = box(mod, SIGN); chart = 'PCCNFB2' + X + 'V1'; il = lambda v: '[' + ', '.join('(%d)' % a for a in v) + ']'; nl = ',\n  '
    KIT, RN = (("RowKitN1", "rowN") if c[4][0] == 6 else ("RowKitN2", "rowN8"))
    return f"""import PCCNFB.{KIT}
import PK2.{chart}

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-! # PCCNFB.F2L.{mod} (fbn/py/emit_fb2_v1.py, {os.path.basename(f)} cell {no}): both zeros of the fold in one box, centre {' '.join(c[0])}, half widths {' '.join(c[1])} -/

namespace PCCNFB.F2L.{mod}
open PCCNFB MixTMKitsW192

noncomputable def c : List ℤ := {il(int(a) for a in D0)}
noncomputable def h : List ℤ := {il(int(a) for a in D1)}
noncomputable def cenSt : List (List (ℕ × ℕ)) := [{nl.join(pairs_lean(st) for st in C['cen_st'])}]
noncomputable def radN : List ℕ := [{', '.join(str(a) for a in C['radN'])}]
noncomputable def ySt : List (List (List (ℕ × ℕ))) := [{nl.join('[' + ', '.join(pairs_lean(e) for e in row) + ']' for row in C['Y_st'])}]
theorem row_ok : {RN} 20 PK2.{chart}.body PK2.{chart}.outB c h cenSt radN ySt = true := by decide +kernel
theorem cen_ok : cenSt.length = 20 := by decide +kernel

end PCCNFB.F2L.{mod}

#print axioms PCCNFB.F2L.{mod}.row_ok
"""

if __name__ == '__main__':
    import hashlib
    out, mods = sys.argv[1], []
    for a in sys.argv[2:]: mods += [l.split('\t')[0].strip() for l in open(a[1:]) if l.strip()] if a[:1] == '@' else [a]
    SG = {}
    if os.path.exists(ROOT + '/data/turned.tsv'): SG = dict((l.split('\t')[0], int(l.split('\t')[1])) for l in open(ROOT + '/data/turned.tsv') if l.strip())
    ONE = set(l.strip() for l in open(ROOT + '/data/one_step.list')) if os.path.exists(ROOT + '/data/one_step.list') else set()
    last = (None, None)
    for m in mods:
        li = m.startswith('PCCNFBL.'); b = m[8:-1] if li else m[len('PCCNFB.F2L.'):]
        try:
            if last[0] != b: last = (b, (None, one_step(b, SG.get(b, 0))) if b in ONE else texts(b, SG.get(b, 0)))
            t = last[1][0 if li else 1].encode()
        except Exception as e: print(m, 'NOT WRITTEN', type(e).__name__, str(e)[:100], sep='\t', flush=True); continue
        if out != '-':
            p = out + '/' + m.replace('.', '/') + '.lean'; q = p + '.part%d' % os.getpid(); os.makedirs(os.path.dirname(p), exist_ok=True)
            with open(q, 'wb') as g: g.write(t)
            os.replace(q, p)
        print(m, hashlib.sha256(t).hexdigest(), sep='\t', flush=True)
