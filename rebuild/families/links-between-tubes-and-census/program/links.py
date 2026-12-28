#!/usr/bin/env python3
"""links.py MODULE OUT          writes the Lean text of EKSL.Ev.<..> or TCL.<..> below OUT
links.py --needs MODULE      prints the module of the tubes whose text is read
links.py --list              prints the names of all files

Needs Python 3.8 or later and the program zstd.

A tube module (pairKit2 form) holds one or more tubes: a box of three real parameters, six complex functions on it (polynomials packed into large numbers), a radius for each.
The link module repeats, for every tube, the rectangles of the six functions in plain whole numbers and lets Lean's kernel check them, and states the few inequalities (a denominator does not vanish) that the census needs.
A tube on which one of these inequalities cannot be read off is left out of the link module.  All arithmetic here is exact (fractions).

The text of the tube module is read at OUT/<path>.lean, then in data/tubes/ (only the tubes of the samples lie there).
"""
import math
import os
import re
import subprocess
import sys
from fractions import Fraction as Fr

if hasattr(sys, 'set_int_max_str_digits'):
    sys.set_int_max_str_digits(0)
DATA = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'data')
G, SC = 1 << 64, 1 << 80                       # units of the tube and of the census box
OPEN = 'open MixHoTM.V0 MixHoTM.Sem MixHoTM.Eval MixHoTM.ChkE MixHoTM.KG MixHoTM.Chk MixHoTM.Kill MixTM5 MixTMS MixTMKitsW192 PK2'
CLASS = {'Mix1': ('mix1', 0), 'Mx2': ('mix2', 1), 'Mix2': ('mix2', 1), 'Mix3': ('mix3', 2)}
DEG6, DEG8 = [tuple((a, b, n - a - b) for n in range(d + 1) for a in range(n, -1, -1) for b in range(n - a, -1, -1)) for d in (6, 8)]
# lists of monomials whose check stands once in a library module
KNOWN = {('K8', 96, DEG6): ('EKSL.L.ts6dStd', 'EKSL.L.hmf_K8', 'EKSL.L.hw_K8_96'), ('K10', 96, DEG6): ('EKSL.L.ts6dStd', 'EKSL.L.hmf_K10', 'EKSL.L.hw_K10_96')}
SHARED = 'EKSL.Ev.TsLibR0V1'                   # used by edition 4 only
KNOWN8 = {(k, 96, DEG8): ('%s.ts8' % SHARED, '%s.hmf8%s' % (SHARED, k), '%s.hw8%s' % (SHARED, k)) for k in ('K12', 'K10')}
# the editions of the first program: they differ in the head line (it stands inside the compiled file, therefore it is kept word for word), in the tubes that they accept, in the shared list, and
# edition 0 writes def where the later ones write noncomputable def; 5 is edition 1 in a mode in which the tubes of the charts of data/charts.tsv stand alone, without the inequalities;
# 6 is edition 0 with an older form of the inequalities for the homogeneous charts; c is the second program, for the tubes beside a collapse: tubes of the same module in other charts are left out
EDITION = {'0': 'py/ek_gen_light_v1.py', '1': 'py/ek_gen_light_v1.py', '5': 'py/ek_gen_light_v1.py', '6': 'py/ek_gen_light_v1.py', '2': 'ek_gen_light_b2.py = py/ek_gen_light_v1.py + kind big2 of r0Census1', '3': 'ek_gen_light_b2.py = py/ek_gen_light_v1.py + kinds big2, bigx of r0Census1',
           '4': 'ek_gen_light_b4.py = py/ek_gen_light_v1.py + kinds big2, bigx and the shared list check of r0Census1'}


# ---- intervals and rectangles with exact ends

def add(i, j):
    return (i[0] + j[0], i[1] + j[1])


def sub(i, j):
    return (i[0] - j[1], i[1] - j[0])


def mul(i, j):
    p = (i[0] * j[0], i[0] * j[1], i[1] * j[0], i[1] * j[1])
    return (min(p), max(p))


def square(i):
    if i[0] >= 0:
        return (i[0] * i[0], i[1] * i[1])
    if i[1] <= 0:
        return (i[1] * i[1], i[0] * i[0])
    return (Fr(0), max(i[0] * i[0], i[1] * i[1]))


def neg(i):
    return (-i[1], -i[0])


def inverse(i):
    return tuple(Fr(0) if v == 0 else 1 / v for v in (i[1], i[0]))


def cadd(z, w):
    return (add(z[0], w[0]), add(z[1], w[1]))


def cmul(z, w):
    return (sub(mul(z[0], w[0]), mul(z[1], w[1])), add(mul(z[0], w[1]), mul(z[1], w[0])))


def nonzero(z):
    """the rectangle does not contain 0, seen from the smallest square of the distance"""
    return add(square(z[0]), square(z[1]))[0] > 0


def cinv(z):
    n = inverse(add(square(z[0]), square(z[1])))
    return (mul(z[0], n), neg(mul(z[1], n)))


ZERO, UNIT = (Fr(0), Fr(0)), (Fr(1), Fr(1))
ONE = (UNIT, ZERO)


def real(i):
    return (i, ZERO)


def plus_i(t):
    return (UNIT, t)


def minus_i(t):
    return (UNIT, neg(t))


def phase(k, a1, a2, u, t):
    if k == 0:
        return cadd(cmul(plus_i(t), a1), cmul(minus_i(t), cmul(real(u), a2)))
    if k == 1:
        return cadd(cmul(minus_i(t), a1), cmul(plus_i(t), cmul(real(u), a2)))
    return cmul(minus_i(t), cadd(a1, cmul(real(u), a2)))


def turn(k, t):
    return plus_i(t) if k == 2 else minus_i(t)


# ---- the tube module

def fields(wd, count, n):
    """packed whole numbers of wd bits, the lowest bit is the sign"""
    o = []
    for _ in range(count):
        v = n % (1 << wd)
        o.append(-(v // 2) if v % 2 else v // 2)
        n >>= wd
    return o


class Tube:
    pass


def tubes(text):
    """all tubes of the module with the numbers that a link needs, in their order"""
    text = re.sub(r'nat_lit 0x([0-9a-fA-F]+)', lambda q: str(int(q.group(1), 16)), text)
    parts, order = {}, []
    for m in re.finditer(r'^namespace PK2\.(\w+)$', text, re.M):
        if m.group(1) not in parts:
            parts[m.group(1)] = []
            order.append(m.group(1))
    for m in re.finditer(r'^namespace PK2\.(\w+)$(.*?)^end PK2\.\1$', text, re.M | re.S):
        parts[m.group(1)].append(m.group(2))
    for name in order:
        s = '\n'.join(parts[name])
        t = Tube()
        m = re.search(r'open PK2\.(Chart\w+)', s)
        t.name, t.source, t.chart = name, s, m.group(1) if m else '?'
        yield t


def numbers(t):
    s = t.source
    t.kit = re.search(r'genvR2 (K\d+) ', s).group(1)
    one = r'\(\(0, 0, 0\), \(([-0-9]+)\)\), \(\(%s\), \(([-0-9]+)\)\)'
    m = re.search(r'def pcs : List \(List \(\(ℕ × ℕ × ℕ\) × ℤ\)\) := \[\[' + r'\],\s*\['.join(one % e for e in ('1, 0, 0', '0, 1, 0', '0, 0, 1')) + r'\]\]', s)
    t.box = [int(x) for x in m.groups()]                                     # centre and half width of the three parameters
    assert re.search(r'def parSt : List \(List \(ℕ × ℕ\)\) := \[\[\], \[\], \[\], \[\], \[\], \[\]\]', s) and re.search(r'def lamSt : List \(List \(ℕ × ℕ\)\) := \[\]', s), t.name
    t.wd = int(re.search(r'def wd : ℕ := (\d+)', s).group(1))
    t.ts = tuple(tuple(int(v) for v in x) for x in re.findall(r'\((\d+), (\d+), (\d+)\)', re.search(r'def ts6 : List \(ℕ × ℕ × ℕ\) := \[(.*?)\]\n', s, re.S).group(1)))
    assert t.ts[0] == (0, 0, 0), t.name
    centres = re.search(r'def cenSt : List \(List \(ℕ × ℕ\)\) := \[(.*?)\]\n\n', s, re.S).group(1)
    centres = [[(int(x), int(y)) for x, y in re.findall(r'\((\d+), (\d+)\)', q)] for q in re.findall(r'\[((?:\(\d+, \d+\)(?:, )?)*)\]', centres)]
    radii = [int(v) for v in re.search(r'def rinN : List [^:]+:= \[([^\]]*)\]', s).group(1).replace('(', '').replace(')', '').split(',') if v.strip()]
    assert len(centres) == 6 and all(len(c) == 1 for c in centres) and len(radii) == 12, t.name
    t.cre, t.cim, t.bre, t.bim = [], [], [], []
    for l in range(6):
        re_, im_ = [fields(t.wd, len(t.ts), centres[l][0][q]) for q in (0, 1)]
        t.cre.append(re_[0])
        t.cim.append(im_[0])
        t.bre.append(sum(abs(v) for v in re_[1:]) + radii[l])
        t.bim.append(sum(abs(v) for v in im_[1:]) + radii[6 + l])
    t.R = [((Fr(t.cre[l] - t.bre[l], G), Fr(t.cre[l] + t.bre[l], G)), (Fr(t.cim[l] - t.bim[l], G), Fr(t.cim[l] + t.bim[l], G))) for l in range(6)]
    c0, h0, c1, h1, c2, h2 = t.box
    t.par = [(Fr(c - h, G), Fr(c + h, G)) for c, h in ((c0, h0), (c1, h1), (c2, h2))]


# ---- the text

def first_half(t, n, lists):
    """the part that is the same for all charts"""
    tsn, hmf, hw = lists
    k = t.kit
    ints = ' '.join('(%d)' % v for v in t.box)

    def row(v, form):
        return ', '.join(form % x for x in v)
    return ['', 'namespace %s' % n, '', OPEN, 'open PK2.%s PK2.%s' % (t.chart, t.name), '',
            'noncomputable def cRe : List ℤ := [%s]' % row(t.cre, '(%d)'), '', 'noncomputable def cIm : List ℤ := [%s]' % row(t.cim, '(%d)'), '',
            'noncomputable def bRe : List ℕ := [%s]' % row(t.bre, '%d'), '', 'noncomputable def bIm : List ℕ := [%s]' % row(t.bim, '%d'), '',
            'theorem hts : ts6 = (0, 0, 0) :: ts6.tail := rfl', '', 'theorem hlen : ∀ l < 6, (cenSt.getD l []).length = 1 := by decide +kernel', '',
            'theorem htsA : ts6 = %s := rfl' % tsn, '',
            'theorem hsgd : ∀ l < 6, sgdSt %s wd ((0, 0, 0) :: ts6.tail) (cenSt.getD l []) = true := by' % k,
            '  intro l _; rw [← hts, htsA]; exact EKSL.L.sgdSt_of %s wd _ _ %s %s' % (k, hmf, hw), '',
            'theorem hcRe : ∀ l < 6, fieldDig wd ((cenSt.getD l []).getD 0 (0, 0)).1 = cRe.getD l 0 := by decide +kernel', '',
            'theorem hcIm : ∀ l < 6, fieldDig wd ((cenSt.getD l []).getD 0 (0, 0)).2 = cIm.getD l 0 := by decide +kernel', '',
            'theorem hbRe : ∀ l < 6, l1L (decFields wd ts6.tail (((cenSt.getD l []).getD 0 (0, 0)).1 / 2 ^ wd)) + rinN.getD l 0 =', '    bRe.getD l 0 := by decide +kernel', '',
            'theorem hbIm : ∀ l < 6, l1L (decFields wd ts6.tail (((cenSt.getD l []).getD 0 (0, 0)).2 / 2 ^ wd)) + rinN.getD (6 + l) 0 =', '    bIm.getD l 0 := by decide +kernel', '',
            'noncomputable def R : ℕ → EKSL.L.CI := EKSL.L.Rof cRe cIm bRe bIm', '',
            'theorem htubeH : EKSL.L.TubeH %s wd ts6 tsY %s cenSt radN body outB := by' % (k, ints), '  intro q', '  obtain ⟨y, h1, h2, h3, -⟩ := tube q', '  exact ⟨y, h1, h2, h3⟩', '',
            'theorem hrectH : ∀ (q : ℕ → ℝ) (y : ℕ → ℂ), EKSL.L.inTube %s wd ts6 tsY %s cenSt radN body outB q y →' % (k, ints),
            '    EKSL.L.zeroRows %s wd ts6 tsY %s body outB q y → ∀ l < 6, (R l).mem (y l) :=' % (k, ints),
            '  fun q y hy hz => EKSL.L.rectCI_of %s %s_lok rfl wd ts6 tsY pcs parSt lamSt cenSt rinN body outB cRe cIm bRe bIm hts hlen' % (k, k),
            '    hsgd hcRe hcIm hbRe hbIm q y rfl (loc q y hy hz)', '']


def tube_term(t, what):
    c0, h0, c1, h1, c2, h2 = t.box
    return ['/-- **the tube in PK2 terms** (%s) -/' % what, 'noncomputable def td : EKSL.L.TubeD where', '  K := %s' % t.kit, '  hK := %s_lok' % t.kit, '  hS := rfl', '  wd := wd', '  ts6 := ts6',
            '  tsY := tsY', '  c0 := (%d)' % c0, '  h0 := (%d)' % h0, '  c1 := (%d)' % c1, '  h1 := (%d)' % h1, '  c2 := (%d)' % c2, '  h2 := (%d)' % h2, '  hh0 := by decide', '  hh1 := by decide',
            '  hh2 := by decide', '  cenSt := cenSt', '  radN := radN', '  body := body', '  outB := outB', '  R := R', '  htube := htubeH', '  hrect := hrectH', '']


def box_term(t, what):
    c0, h0, c1, h1, c2, h2 = t.box
    e = SC // G
    lo, hi = [(c - h) * e for c, h in ((c0, h0), (c1, h1), (c2, h2))], [(c + h) * e for c, h in ((c0, h0), (c1, h1), (c2, h2))]
    return ['/-- the census box (= the tube box%s, over `SC = 2^80`) -/' % what, 'noncomputable def bx : EKSL.L.BoxD td where', '  lo0 := (%d)' % lo[0], '  lo1 := (%d)' % lo[1], '  lo2 := (%d)' % lo[2],
            '  hi0 := (%d)' % hi[0], '  hi1 := (%d)' % hi[1], '  hi2 := (%d)' % hi[2], '  hB := by decide +kernel', '']


def monomial_lists(t, bundle, own, edition):
    key = (t.kit, t.wd, t.ts)
    if key in KNOWN:
        return KNOWN[key]
    if edition == '4' and key in KNOWN8:
        own.setdefault('shared', True)
        return KNOWN8[key]
    lists = own.setdefault('lists', {})
    k = lists.setdefault(key, len(lists))
    return tuple('%s.%s%d' % (bundle, x, k) for x in ('tsA', 'hmfA', 'hwA'))


def own_lists(bundle, own):
    o = []
    for (kit, wd, ts), k in sorted(own.get('lists', {}).items(), key=lambda x: x[1]):
        o += ['', 'noncomputable def tsA%d : List (ℕ × ℕ × ℕ) := [%s]' % (k, ', '.join('(%d, %d, %d)' % x for x in ts)), '',
              'theorem hmfA%d : tsA%d.all (fun t => decide (t ∈ MF %s)) = true := by decide +kernel' % (k, k, kit), '',
              'theorem hwA%d : tsA%d.length * 2 ^ %d < 2 ^ (%s.L.w - 11) := by decide +kernel' % (k, k, wd, kit)]
    return ['', 'namespace %s' % bundle, '', OPEN] + o + ['', 'end %s' % bundle] if o else []


def charts():
    """data/charts.tsv: charts whose name does not say their scaling: name, class, powers of 2 above, powers of 2 below ('-' = scaled in the parameters)"""
    p = os.path.join(DATA, 'charts.tsv')
    return {l.split('\t')[0]: l.rstrip('\n').split('\t')[1:] for l in open(p) if l.strip() and l[0] != '#'} if os.path.exists(p) else {}


def light(module, tubemod, text, edition):
    """links of tubes in the ordinary charts: plain, large lift, homogeneous, scaled"""
    own, body, table = {}, [], charts()
    for t in tubes(text):
        plain = re.fullmatch(r'ChartSP1R0Pl(Mix1|Mx2|Mix3)V1', t.chart)
        big = re.fullmatch(r'ChartSP1R0Big(Mix1|Mx2|Mix3)V1', t.chart)
        hom = re.fullmatch(r'ChartSP1R0H([12])([123])(12|13|23)(Mix1|Mx2|Mix3)V1', t.chart)
        named = re.fullmatch(r'ChartSX(Mix1|Mx2|Mix3)[A-Z](?:E(?:m?\d+p){5}m?\d+){1,2}V1', t.chart)          # one or two groups of six exponents
        extra = table.get(t.chart)
        if not (plain or big or hom or named or extra):
            continue                                                      # a chart without a link: left out, as the first program did
        numbers(t)
        r = t.R
        c0, h0, c1, h1, c2, h2 = t.box
        if plain or big or named:
            kind = 'plain' if plain else 'big' if big else 'scg'
            cls, k = CLASS[(plain or big or named).group(1)]
        elif hom:
            kind = 'hom'
            cls, k = CLASS[hom.group(4)]
        else:
            kind = 'scg' if extra[1] == '-' else 'scp'
            cls, k = CLASS[extra[0]]
        good = h0 > 0 and h1 > 0 and h2 > 0 and (kind == 'scg' or c0 - h0 > 0)
        more = []
        if kind == 'hom':
            a, w, n = int(hom.group(1)), int(hom.group(2)), int(hom.group(3))
            a1, a2 = (ONE, r[0]) if a == 1 else (r[0], ONE)
            w0, w1, w2 = {1: (ONE, r[1], r[2]), 2: (r[1], ONE, r[2]), 3: (r[1], r[2], ONE)}[w]
            u, c, tt = t.par
            ct = cmul(real(c), turn(k, tt))
            good = good and all(nonzero(x) for x in (a1, w0, cmul(ct, a1), cmul(a1, w0))) and c1 - h1 > 0
            if edition != '6':
                good = good and all(nonzero(x) for x in (a2, w1, w2, phase(k, a1, a2, u, tt), cmul(a2, w1), cmul(ct, cmul(a2, w1))))
            elif good:                                                    # the oldest form: the three numbers of the plain chart, computed from this one
                b = cmul(a2, cinv(a1))
                minus = ((Fr(-1), Fr(-1)), ZERO)
                good = all(nonzero(x) for x in (b, cmul(b, cmul(w1, cinv(w0))), cmul(minus, cmul(cmul(phase(k, a1, a2, u, tt), cinv(cmul(ct, a1))), cmul(w2, cinv(w0))))))
            one, ra = '(EKSL.L.CI.cst 1 0)', '(R 0)'
            i1, i2 = (one, ra) if a == 1 else (ra, one)
            j0, j1, j2 = {1: (one, '(R 1)', '(R 2)'), 2: ('(R 1)', one, '(R 2)'), 3: ('(R 1)', '(R 2)', one)}[w]
            cu, cc, ct_ = ['(EKSL.L.certQI (%d) (%d))' % x for x in ((c0, h0), (c1, h1), (c2, h2))]
            more = ['theorem hpA1 : 0 < (%s).nsq.lo := by decide +kernel' % i1, 'theorem hpW0 : 0 < (%s).nsq.lo := by decide +kernel' % j0,
                    'theorem hpC : 0 < (((EKSL.L.ciR %s).mul (EKSL.L.qCI %d %s)).mul %s).nsq.lo := by decide +kernel' % (cc, k, ct_, i1),
                    'theorem hpAW : 0 < (%s.mul %s).nsq.lo := by decide +kernel' % (i1, j0), 'theorem hC1 : (0 : ℤ) < (%d) - (%d) := by decide' % (c1, h1),
                    'theorem hpA2 : 0 < (%s).nsq.lo := by decide +kernel' % i2, 'theorem hpW1 : 0 < (%s).nsq.lo := by decide +kernel' % j1, 'theorem hpW2 : 0 < (%s).nsq.lo := by decide +kernel' % j2,
                    'theorem hpP : 0 < (EKSL.L.PhCI %d %s %s %s %s).nsq.lo := by decide +kernel' % (k, i1, i2, cu, ct_), 'theorem hpAW1 : 0 < (%s.mul %s).nsq.lo := by decide +kernel' % (i2, j1),
                    'theorem hpCq : 0 < (((EKSL.L.ciR %s).mul (EKSL.L.qCI %d %s)).mul (%s.mul %s)).nsq.lo := by decide +kernel' % (cc, k, ct_, i2, j1), '']
            if edition == '6':
                form = '(EKSL.L.ROh %d %d %s %s %s %s %s (R 3) (R 4) (R 5) %s %s %s)' % (k, n, i1, i2, j0, j1, j2, cu, cc, ct_)
                more = more[:5] + [''] + ['theorem hn%d : 0 < (%s %d).nsq.lo := by decide +kernel' % (j, form, j) for j in range(3)] + ['']
        else:
            if kind == 'big':
                q = [r[0], cmul(r[1], r[3]), r[2]]
                form = '(EKSL.L.Rx R)'
            elif kind == 'scp':
                up, down = [[int(v) for v in x.split(',')] for x in extra[1:3]]
                q = [cmul(r[j], real((Fr(2 ** up[j], 2 ** down[j]),) * 2)) for j in range(3)]
                form = '(EKSL.L.ROp [%s] [%s] R)' % (', '.join(map(str, up)), ', '.join(map(str, down)))
            else:
                q = r[:3]
                form = 'R'
            good = good and nonzero(q[0]) and nonzero(q[2])
            if good and not nonzero(q[1]):
                if kind == 'big' and edition in '234' and nonzero(r[1]) and nonzero(r[3]):
                    kind = 'big2'                                         # the product of two rectangles contains 0, each of them does not
                elif kind == 'big' and edition in '34' and nonzero(r[1]):
                    kind = 'bigx'
                else:
                    good = False
            second = ['theorem hn1 : 0 < (%s 1).nsq.lo := by decide +kernel' % form] if kind not in ('big2', 'bigx') else (
                ['theorem hq1 : 0 < (R 1).nsq.lo := by decide +kernel'] + (['theorem hq3 : 0 < (R 3).nsq.lo := by decide +kernel'] if kind == 'big2' else []))
            more = ['theorem hn0 : 0 < (%s 0).nsq.lo := by decide +kernel' % form] + second + ['theorem hn2 : 0 < (%s 2).nsq.lo := by decide +kernel' % form, '']
        bare = edition == '5' and bool(extra)                             # the tube alone, whether the inequalities hold or not
        if not (good or bare):
            continue
        n = '%s.%s' % (module, t.name)
        if bare:
            more = []
        shown = ['td'] if bare else ['td'] + (['bx'] if kind != 'scg' else []) + (['hpP', 'hpCq'] if kind == 'hom' and edition != '6' else ['hn0', 'hq1' if kind in ('big2', 'bigx') else 'hn1', 'hn2'])
        body += (first_half(t, n, monomial_lists(t, module, own, edition)) + tube_term(t, '%s chart, class %s' % (kind, cls)) + (box_term(t, '') if kind != 'scg' else []) + more
                 + ['end %s' % n, ''] + ['#print axioms %s.%s' % (n, x) for x in shown])
    top = ['import %s' % tubemod, 'import PK2L.AbsEncV1', 'import EKSL.L.BaseV1'] + (['import ' + SHARED] if own.get('shared') else []) + [
        '', 'set_option autoImplicit false', 'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0', '',
        '/-! # %s (ekChart1, generated by %s): LIGHT link module of the tubes of `%s`' % (module, EDITION[edition], tubemod),
        '(per tube `td : EKSL.L.TubeD`, `bx`, `hn0..hn2`; census forms by EKSL.GlueV1, terms in the manifest). Standard axioms only. -/']
    lines = top + own_lists(module, own) + body
    if edition in '06':
        lines = [re.sub(r'^noncomputable (def (?:cRe|cIm|bRe|bIm|R|bx|tsA\d+) )', r'\1', x) for x in lines]
    return '\n'.join(lines) + '\n'


def collapse(module, tubemod, text):
    """links of tubes in the charts beside a collapse"""
    own, body = {}, []
    for t in tubes(text):
        m = re.fullmatch(r'ChartR0Coll(Mix1|Mix2|Mix3)V1', t.chart)
        if not m:
            continue
        numbers(t)
        cls, k = CLASS[m.group(1)]
        c0, h0, c1, h1, c2, h2 = t.box
        u, _, tt = t.par

        def one_plus(z):
            return cadd(ONE, cmul(real(tt), z))
        if not (h0 > 0 and h1 > 0 and h2 > 0 and u[0] > 0 and nonzero(t.R[0]) and nonzero(one_plus(t.R[1])) and nonzero(one_plus(t.R[2]))):
            continue
        ua = cmul(real(inverse(u)), t.R[0])
        p = cadd(plus_i(tt), cmul(ua, minus_i(tt))) if k == 0 else cadd(minus_i(tt), cmul(ua, plus_i(tt))) if k == 1 else cmul(cadd(ONE, ua), minus_i(tt))
        if not nonzero(p):
            continue
        n = '%s.%s' % (module, t.name)
        qt, qu = '(EKSL.L.certQI (%d) (%d))' % (c2, h2), '(EKSL.L.certQI (%d) (%d))' % (c0, h0)
        body += (first_half(t, n, monomial_lists(t, module, own, '1')) + tube_term(t, 'collapse chart, class %s' % cls) + box_term(t, ' (u, C, t) = parR')
                 + ['theorem hA : 0 < (R 0).nsq.lo := by decide +kernel', 'theorem hE : 0 < (EKSL.L.onePlusTZ %s (R 1)).nsq.lo := by decide +kernel' % qt,
                    'theorem hF : 0 < (EKSL.L.onePlusTZ %s (R 2)).nsq.lo := by decide +kernel' % qt, 'theorem hu0 : 0 < %s.lo := by decide +kernel' % qu,
                    'theorem hP : 0 < (EKSL.L.ppCI %d %s.inv %s (R 0)).nsq.lo := by decide +kernel' % (k, qu, qt), '', 'end %s' % n, ''] + ['#print axioms %s.%s' % (n, x) for x in ('td', 'bx', 'hP')])
    top = ['import %s' % tubemod, 'import PK2L.AbsEncV1', 'import EKSL.L.BaseV1', 'import EKSL.L.CollIvV1', '', 'set_option autoImplicit false', 'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0', '',
           '/-! # %s (ekChart1, generated by py/ek_gen_coll_v1.py): light link facts of the collapse tubes of %s.' % (module, tubemod),
           'Census forms by EKSL.TubeCollV1 with EKSL.CE.<chart>.collOK; terms in the manifest. Standard axioms only. -/']
    return '\n'.join(top + own_lists(module, own) + body) + '\n'


# ---- names

def tube_module(m):
    """the module whose tubes the link module m speaks of"""
    for a, b in ((r'TCL\.(.+)', r'TCP.\1'), (r'EKSL\.Ev\.COLL\.(C\d.+)', r'R0Coll.\1'), (r'EKSL\.Ev\.COLL\.(.+)', r'\1'), (r'EKSL\.Ev\.PWS\.(.+)', r'PK2.\1'), (r'EKSL\.Ev\.([CNc]\d\w*\..+)', r'SMT.\1'), (r'EKSL\.Ev\.(R0O\w*\..+)', r'\1'),
                 (r'EKSL\.Ev\.(?:X\.|J\.|B\d+\.)?(R0T\w+)', r'PK2.\1')):
        q = re.fullmatch(a, m)
        if q:
            return q.expand(b)
    sys.exit('not a module of this folder: ' + m)


def make(module, text, edition='1'):
    t = tube_module(module)
    return collapse(module, t, text) if edition == 'c' else light(module, t, text, edition)


def unpack(name):
    return subprocess.run(['zstd', '-dcq', '--', os.path.join(DATA, name)], check=True, stdout=subprocess.PIPE).stdout.decode()


def main():
    if len(sys.argv) < 2:
        sys.exit(__doc__)
    what = sys.argv[1]
    if what == '--list':
        for l in unpack('names.tsv.zst').splitlines():
            print(l.split('\t')[0])
        return
    if what == '--needs':
        print(tube_module(sys.argv[2]))
        return
    out = sys.argv[2]
    edition = next((l.split('\t')[1] for l in unpack('names.tsv.zst').splitlines() if l.split('\t')[0] == what), None)
    if edition is None:
        sys.exit('not a module of this folder: ' + what)
    t = tube_module(what)
    path = next((p for p in (os.path.join(r, t.replace('.', '/') + '.lean') for r in (out, os.path.join(DATA, 'tubes'))) if os.path.exists(p)), None)
    if path is None:
        sys.exit('needs the text of the tube module %s at %s; the folder of its package writes it' % (t, os.path.join(out, t.replace('.', '/') + '.lean')))
    with open(path, encoding='utf-8') as f:
        s = make(what, f.read(), edition)
    p = os.path.join(out, what.replace('.', '/') + '.lean')
    os.makedirs(os.path.dirname(p), exist_ok=True)
    with open(p, 'w', encoding='utf-8') as f:
        f.write(s)


if __name__ == '__main__':
    main()
