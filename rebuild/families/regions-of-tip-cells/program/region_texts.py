#!/usr/bin/env python3
"""region_texts.py: writes the Lean texts of the region modules T9KFE.Tip<TYPE>W<BUNDLE>.

A bundle holds up to some ten cells of one chart (TYPE).  For every cell the text repeats the exact box of the cell in the chart parameters (n, s, g) and states
the region tube T, its certificate okc and the theorem facts.  The digits of the certificate itself stand in the light-cell module PK2.T9C<BUNDLE>H, which this
module imports; the text here depends on the boxes alone:
    lo2 = floor(lo * 2^64), hi2 = ceil(hi * 2^64), centre c = floor((lo2 + hi2) / 2), half width h = hi2 - c.

    python3 region_texts.py MODULE OUT          writes OUT/<path of MODULE>.lean
    python3 region_texts.py --list NAMES OUT    the same for every name in the file NAMES (one a line)
    python3 region_texts.py --all OUT [LANES]   every module of the table, on LANES processors (default 1)
    python3 region_texts.py --sums [LANES]      prints  module TAB SHA-256  for every module of the table, writes nothing
    python3 region_texts.py --names             prints the names of all modules of the table

The table: data/cells.tsv.zst (or cells.tsv).  A line that begins with M opens a module:  M TYPE BUNDLE FORM NUMBER-OF-CELLS ; the lines behind it are its
cells:  INDEX ID lo_n hi_n lo_s hi_s lo_g hi_g  (exact fractions; ID "=": centre and half width as whole numbers at 2^-64; chart P5H: one more field; charts
B7E and B7NU: see lift_text, second_text).  FORM is a line of data/forms.tsv (which head and which optional theorems the text has)."""
import hashlib, os, subprocess, sys
from fractions import Fraction as F
from math import ceil, floor

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
S = 64
OPEN = ('open MixHoTM.V0 MixHoTM.Sem MixHoTM.Eval MixHoTM.ChkE MixHoTM.KG MixHoTM.Chk MixHoTM.Kill MixTM5 MixTMS MixTMKitsW192 PK2 PK2.RG PK2.%s')
AGAIN = 'text written again from the numbers of the compiled file (c147lb2h1, 2026-12-25)'
# for the kinds that also name the masses of a cell: from which lower bound of the second chart parameter on a cell gets the theorem mt, and the bound as it is printed
BOUND = {'mm': (F(1, 8), '(1 / 8 : ℝ)'), 'm7r': (F(1, 2 ** 30), '(1 / 2 ^ 30 : ℝ)'), 'me': (F(1, 16), '(1 / 16 : ℝ)'), 'mel': (F(1, 16), '(1 / 2 ^ 40 : ℝ)')}


def centre(lo, hi):
    a, b = floor(F(lo) * 2 ** S), ceil(F(hi) * 2 ** S)
    c = (a + b) // 2
    return c, b - c


LIFT_HEAD = '''import T9KFE.TipB7W%(b)s
import T9KSR.TipKIB7W%(b)s
import T9KSR.TipKillIB7EV1

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-! # T9KFE.TipB7EW%(b)s (%(head)s): the %(k)d cells of `T9KFE.TipB7W%(b)s` ABOVE EVERY FLOOR `e`
(chart B7 with a free floor, `T9KFE.TipCellB7E`): per cell `T` (the cell's region tube), `okc`, **`facts e`** (`T9KFE.TipCB7E.tubeFacts`) and **`killI e`**
(`T9KSR.TipKPB7Q.killI_ofE` with the named checks `disc_test`, `disc_testND`, `chk` of `T9KSR.TipKIB7W%(b)s`): no new certificate, no new check.  Standard axioms only. -/
'''
LIFT_CELL = '''
namespace T9KFE.TipB7EW.%(n)s

open PK2 PK2.RG

/-- the region tube of the cell `T9KFE.TipB7W.%(n)s` -/
noncomputable abbrev T : PTube1 := T9KFE.TipB7W.%(n)s.T

theorem okc : OKC T T9KFE.TipB7W.%(n)s.c T9KFE.TipB7W.%(n)s.h := T9KFE.TipB7W.%(n)s.okc

theorem facts (e : ℝ) : GBC127A1.TP.TubeFacts (T9KFE.TipCB7E.tubeT T e) (T9KFE.TipCB7E.Mt T e) :=
  T9KFE.TipCB7E.tubeFacts T okc rfl rfl rfl

theorem killI (e : ℝ) : ∀ y ∈ T9KFE.TipCB7E.tubeT T e, NKTube.DC10.Z10 y.1 y.2 → MWBFK.TriHK y :=
  T9KSR.TipKPB7Q.killI_ofE okc rfl (by decide +kernel) T9KSR.TipKIB7W.%(n)s.cs T9KSR.TipKIB7W.%(n)s.csnd T9KSR.TipKIB7W.%(n)s.qn T9KSR.TipKIB7W.%(n)s.qC
    T9KSR.TipKIB7W.%(n)s.W T9KSR.TipKIB7W.%(n)s.T0 T9KSR.TipKIB7W.%(n)s.T1 T9KSR.TipKIB7W.%(n)s.T2
    T9KSR.TipKIB7W.%(n)s.disc_test T9KSR.TipKIB7W.%(n)s.disc_testND T9KSR.TipKIB7W.%(n)s.chk

end T9KFE.TipB7EW.%(n)s
'''
SECOND_HEAD = '''import T9KFE.TipB7NW%(b)s
import T9KFE.TipCellB7NUW

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-! # T9KFE.TipB7NUW%(b)s (%(head)s): the %(k)d cells of T9KFE.TipB7NW%(b)s over the second domain of chart B7N, `16 ≤ (m1 - 1)^2 m3` in place of `r ≥ 2^-30`.
Region tube, box and certificate are the old ones, by name.  Standard axioms only. -/

'''
SECOND_CELL = '''namespace T9KFE.TipB7NUW.%(n)s

noncomputable def T : PK2.RG.PTube1 := T9KFE.TipB7NW.%(n)s.T

def c : ℤ × ℤ × ℤ := (%(c)s)
def h : ℤ × ℤ × ℤ := (%(h)s)

theorem ok : T.OK := T9KFE.TipB7NW.%(n)s.ok

theorem okc : PK2.RG.OKC T c h := T9KFE.TipB7NW.%(n)s.okc

theorem facts : GBC127A1.TP.TubeFacts (T9KFE.TipCB7NU.tubeT T) (T9KFE.TipCB7NU.Mt T) :=
  T9KFE.TipCB7NU.tubeFacts T okc rfl rfl rfl

end T9KFE.TipB7NUW.%(n)s

'''


def lift_text(bundle, form, cells):
    """chart B7 above every floor e: the cells of a bundle of chart B7 once more, by name; a cell line holds its index alone"""
    n = [bundle + c[0] for c in cells]
    return (LIFT_HEAD % {'b': bundle, 'head': form['head'], 'k': len(n)} + ''.join(LIFT_CELL % {'n': x} for x in n)
            + '\n' + ''.join('#print axioms T9KFE.TipB7EW.%s.facts\n#print axioms T9KFE.TipB7EW.%s.killI\n' % (x, x) for x in n))


def second_text(bundle, form, cells):
    """chart B7N over its second domain: the cells of a bundle of chart B7N once more; a cell line holds index, three centres, three half widths"""
    n = [bundle + c[0] for c in cells]
    return (SECOND_HEAD % {'b': bundle, 'head': form['head'], 'k': len(n)}
            + ''.join(SECOND_CELL % {'n': x, 'c': ', '.join(c[1:4]), 'h': ', '.join(c[4:7])} for x, c in zip(n, cells))
            + ''.join('#print axioms T9KFE.TipB7NUW.%s.facts\n' % x for x in n))


def text(ty, bundle, form, cells):
    """form: dict with head (words in the brackets of the title), kind (mm, m7r, me, mel or -: which lower bound of BOUND; lift, second: the two short forms), par (1: the constant e of the domain is
    a parameter), mt (1: with mt), chart (the type whose equations are used, - = its own), hp (1: with the lemma of chart P5H)"""
    if form['kind'] == 'lift':
        return lift_text(bundle, form, cells)
    if form['kind'] == 'second':
        return second_text(bundle, form, cells)
    kind, par, mt, hp = form['kind'], form['par'] == '1', form['mt'] == '1', form['hp'] == '1'
    base = ty if form['chart'] == '-' else form['chart']   # some types are a second domain of the masses for the equations of another type
    chart = 'ChartT9Tip%sW' % base
    cellmod = ('T9KFE.TipCell%sE' if par else 'T9KFE.TipCell%sW') % ty
    cns = ('T9KFE.TipC%sE' if par else 'T9KFE.TipC%s') % ty
    L = ['import PK2.T9C%sH' % bundle, 'import %s' % cellmod] + (['import T9KFE.TipHpP5HV1'] if hp else []) + ['import T9KFE.SgdFreeV1'] + (['import T9KFE.McLoV1'] if mt else []) + [
        '', 'set_option autoImplicit false', 'set_option maxRecDepth 1000000', 'set_option maxHeartbeats 0', '',
        '/-! # T9KFE.Tip%sW%s (%s): %d cells of the tip chart (type %s) over their masses' % (ty, bundle, form['head'], len(cells), base), '',
        'Per cell: the region tube `T` of the light cell `PK2.T9C<cell>` (certificate widened to the exact box), its certificate `okc : OKC T c h` (digit check by',
        '`T9KFE.SgdFree.hsgd_free`, hbdwP13g\'s lemma), **`facts`**: `TubeFacts (T9KFE.TipC%s.tubeT T) (T9KFE.TipC%s.Mt T)`.  Standard axioms only. -/' % (ty, ty), '']
    names, withmt = [], []
    for idx, cid, ln, hn, ls, hs, lg, hg, *more in cells:
        nm = bundle + idx
        P = 'PK2.T9C' + nm
        ns = 'T9KFE.Tip%sW.%s' % (ty, nm)
        names.append(ns)
        if cid == '=':   # the line holds centre and half width of each parameter in place of the box
            c0, h0, c1, h1, c2, h2 = map(int, (ln, hn, ls, hs, lg, hg))
            note = '-- cell %s: %s; box = (c - h) / 2^64 to (c + h) / 2^64' % (nm, AGAIN)
        else:
            (c0, h0), (c1, h1), (c2, h2) = centre(ln, hn), centre(ls, hs), centre(lg, hg)
            note = '-- cell %s (%s): box n in [%s, %s], s in [%s, %s], g in [%s, %s]' % (nm, cid, ln, hn, ls, hs, lg, hg)
        L += [note, 'namespace ' + ns, '', OPEN % chart, '',
              'noncomputable def T : PTube1 where', '  K := K8', '  hK := K8_lok', '  wd := %s.wd' % P, '  tsP := %s.ts6' % P, '  tsL := %s.tsY' % P,
              '  pcs := %s.pcs' % P, '  parSt := %s.parSt' % P, '  lamSt := %s.lamSt' % P, '  cenSt := %s.cenSt' % P, '  radN := %s.radN' % P,
              '  N := NX', '  body := body', '  outB := outB', '  al := 0', '',
              'def c : ℤ × ℤ × ℤ := (%d, %d, %d)' % (c0, c1, c2), 'def h : ℤ × ℤ × ℤ := (%d, %d, %d)' % (h0, h1, h2), '',
              'theorem ok : T.OK where', '  shape := by decide +kernel', '  hpar := by decide +kernel', '  hk := %s.hk' % P, '  hwf := hwf',
              '  tube := fun q => by', '    obtain ⟨y, h1, h2, h3, h4⟩ := %s.tube q' % P, '    exact ⟨y, h1, h2, h3, h4⟩', '',
              'theorem okc : OKC T c h where', '  ok := ok', '  hpcs := by decide +kernel', '  hpos := by decide +kernel', '  hB := by decide +kernel',
              '  hcen1 := by decide +kernel', '  hsgd := T9KFE.SgdFree.hsgd_free T (by decide +kernel) (by decide +kernel)', '']
        if hp:           # chart P5H: one unknown has positive real part over the cell; the disc of the test is the last field of the line
            L += ['noncomputable def cH : List (ℤ × ℤ × ℕ × ℕ) := %s' % more[0], '',
                  'theorem disc_h : Q012T1.discTestS T.K T.hK T.wd T.tsP T.tsL T.pcs T.parSt T.lamSt T.cenSt T.radN T.N T9KFE.TipHpP5H.hBody T9KFE.TipHpP5H.hOut 10 1 cH = true := by decide +kernel', '',
                  '/-- the unknown h has positive real part over the cell -/',
                  'theorem hp : T9KFE.TipCP5H.HP T := T9KFE.TipHpP5H.hp_of okc rfl (by decide +kernel) cH disc_h (by decide +kernel)', '',
                  'theorem facts : GBC127A1.TP.TubeFacts (%s.tubeT T) (%s.Mt T) :=' % (cns, cns), '  %s.tubeFacts T okc hp rfl rfl rfl' % cns, '']
        elif par:
            L += ['theorem facts (e : ℝ) : GBC127A1.TP.TubeFacts (%s.tubeT T e) (%s.Mt T e) :=' % (cns, cns), '  %s.tubeFacts T okc rfl rfl rfl' % cns, '']
        else:
            L += ['theorem facts : GBC127A1.TP.TubeFacts (%s.tubeT T) (%s.Mt T) :=' % (cns, cns), '  %s.tubeFacts T okc rfl rfl rfl' % cns, '']
        if mt and par and c1 - h1 > 0:
            withmt.append(ns)
            B = '((((%d : ℤ) : ℝ) - ((%d : ℤ) : ℝ)) / 2 ^ (%d : ℕ))' % (c1, h1, S)
            L += ['/-- the lower bound of p1 over the cell (T9KFE.McLo.p1_lo) -/',
                  'theorem hlo : ∀ p ∈ T.Mcs, %s ≤ (p 1).re := fun p hp => T9KFE.McLo.p1_lo okc.hpcs okc.hpos.2.1.le hp' % B, '',
                  '/-- for 0 < e <= p1lo^36 the masses of the cell are all masses m >= 1 with chart parameters in the cell (%s.Mt_eq) -/' % cns,
                  'theorem mt (e : ℝ) (he : 0 < e) (hle : e ≤ %s ^ 36) : %s.Mt T e = {ρ | (1 ≤ ρ 0 ∧ 1 ≤ ρ 1 ∧ 1 ≤ ρ 2) ∧ %s.pt ρ ∈ T.Mcs} :=' % (B, cns, cns),
                  '  %s.Mt_eq T _ (by norm_num) he hle hlo' % cns, '']
        elif mt and not par and F(c1 - h1, 2 ** S) >= BOUND[kind][0]:
            withmt.append(ns)
            L += [('/-- p1 >= 1/8 over the cell (T9KFE.McLo.p1_lo) -/' if form.get('old') == '1' else '/-- the lower bound of p1 over the cell (T9KFE.McLo.p1_lo) -/'),
                  'theorem hlo : ∀ p ∈ T.Mcs, %s ≤ (p 1).re := fun p hp =>' % BOUND[kind][1],
                  '  le_trans (show %s ≤ (((%d : ℤ) : ℝ) - ((%d : ℤ) : ℝ)) / 2 ^ (%d : ℕ) by norm_num) (T9KFE.McLo.p1_lo okc.hpcs okc.hpos.2.1.le hp)' % (BOUND[kind][1], c1, h1, S), '',
                  '/-- the masses of the cell are all masses m >= 1 with chart parameters in the cell (T9KFE.TipC%s.Mt_eq) -/' % ty,
                  'theorem mt : T9KFE.TipC%s.Mt T = {ρ | (1 ≤ ρ 0 ∧ 1 ≤ ρ 1 ∧ 1 ≤ ρ 2) ∧ T9KFE.TipC%s.pt ρ ∈ T.Mcs} := T9KFE.TipC%s.Mt_eq T hlo' % (ty, ty, ty), '']
        L += ['end ' + ns, '']
    L += ['#print axioms %s.facts' % x for x in names] + ['#print axioms %s.mt' % x for x in withmt]
    return '\n'.join(L) + '\n'


def table_lines():
    p = os.path.join(HERE, 'data', 'cells.tsv')
    if os.path.exists(p):
        with open(p, encoding='utf-8') as f:
            yield from f
        return
    z = subprocess.Popen(['zstd', '-dcq', '--long=27', p + '.zst'], stdout=subprocess.PIPE, encoding='utf-8')
    yield from z.stdout
    if z.wait():
        sys.exit('the table could not be read')


def modules(want=None):
    """yields (module name, type, bundle, form, cells); want: set of names, None = all"""
    forms = {}
    with open(os.path.join(HERE, 'data', 'forms.tsv'), encoding='utf-8') as f:
        key = None
        for l in f:
            v = l.rstrip('\n').split('\t')
            if key is None:
                key = v
            else:
                forms[v[0]] = dict(zip(key, v))
    cur, left = None, 0
    for l in table_lines():
        v = l.rstrip('\n').split('\t')
        if left == 0:
            assert v[0] == 'M', 'table'
            name = 'T9KFE.Tip%sW%s' % (v[1], v[2])
            cur, left = ((name, v[1], v[2], forms[v[3]], []) if want is None or name in want else None), int(v[4])
        else:
            left -= 1
            if cur:
                cur[4].append(v)
            if left == 0 and cur:
                yield cur
    assert left == 0, 'table ends too early'


def sum_of(m):
    return m[0] + '\t' + hashlib.sha256(text(*m[1:]).encode()).hexdigest() + '\n'


def write(job):
    out, m = job
    p = os.path.join(out, m[0].replace('.', '/') + '.lean')
    os.makedirs(os.path.dirname(p), exist_ok=True)
    with open(p, 'w', encoding='utf-8') as f:
        f.write(text(*m[1:]))
    return 1


def over(f, jobs, lanes):
    """f over jobs, in order; with more than one lane in a pool of processes"""
    if lanes <= 1:
        yield from map(f, jobs)
        return
    import multiprocessing
    with multiprocessing.Pool(lanes) as pool:
        yield from pool.imap(f, jobs, chunksize=100)


def main(a):
    if a and a[0] == '--names' and len(a) == 1:
        sys.stdout.writelines(m[0] + '\n' for m in modules())
        return 0
    if a and a[0] == '--sums' and len(a) <= 2:
        sys.stdout.writelines(over(sum_of, modules(), int(a[1]) if len(a) == 2 else 1))
        return 0
    lanes = 1
    if a and a[0] == '--all' and len(a) in (2, 3):
        want, out, lanes = None, a[1], int(a[2]) if len(a) == 3 else 1
    elif a and a[0] == '--list' and len(a) == 3:
        want, out = {l.split()[0] for l in open(a[1]) if l.strip()}, a[2]
    elif len(a) == 2 and not a[0].startswith('-'):
        want, out = {a[0]}, a[1]
    else:
        sys.exit(__doc__)
    n = 0
    for k in over(write, ((out, m) for m in modules(want)), lanes):
        n += k
        if want is not None and n == len(want):
            break
    if want is not None and n < len(want):
        sys.exit('%d of %d names are not in the table' % (len(want) - n, len(want)))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
