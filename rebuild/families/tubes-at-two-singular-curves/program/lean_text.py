"""The Lean text of one box: curve tube, root tubes, one tube with its exclusion for every class, separation, and the piece."""
import math
from fractions import Fraction

import engine as E
from exclusion import weighted_test

ONE = E.ONE
FAC = {t: [0, 0, 0, 1, 1] for t in ('w0', 'w1', 'w2', 'w3', 'w4', 'w5')}
FAC.update({t: [0, 0, 2, 4, 1] for t in ('w4cp', 'w4cm')})
# order in which the coefficients are packed: by degree, then by the power of z_3, then of z_2
ORDER = [E.MONOMIALS.index((k - b - c, b, c)) for k in range(E.DEGREE + 1) for c in range(k + 1) for b in range(k - c + 1)]


def pack(numbers):
    """one whole number for a list of coefficients: common power of two (8 bits), width (8), length (10), then sign and size of each"""
    v = [numbers[j] for j in ORDER]
    while v and not v[-1]:
        v.pop()
    e = min([255] + [(x & -x).bit_length() - 1 for x in v if x]) if v else 0
    g = [abs(x) >> e for x in v]
    w = max([x.bit_length() for x in g] + [0]) + 1
    f = 0
    for x, a in zip(reversed(v), reversed(g)):
        f = f << w | a << 1 | (x < 0)
    return e | w << 8 | len(v) << 16 | f << 26


def ints(numbers):
    return '[' + ', '.join('(%d)' % x if x < 0 else '%d' % x for x in map(int, numbers)) + ']'


def powers(exponents):
    return '[' + ', '.join(str(1 << (60 + int(e))) for e in exponents) + ']'


def tube_term(t):
    n = len(t.centre)
    c, y = (', '.join('%d, %d' % tuple(pack(v) for v in E.coefficients(m)) for m in L) for L in (t.centre, t.inverse))
    return '⟨(PTM.Pack.pairs 184 D3PTM.N3B.POS6 %d [%s]), %s, (PTM.Pack.rows 184 D3PTM.N3B.POS6 %d %d [%s])⟩' % (n, c, ints(t.radii), n, n, y)


def scale(v):
    return max(-60, min(60, -int(math.floor(math.log2(max(abs(v), 1e-300))))))


def at_centre(m):
    re, im = E.coefficients(m)
    return complex(re[0], im[0]) / ONE


class Second:
    """names of the library for the second singular curve"""
    letter = 'w'

    def __init__(self, box):
        self.box, self.chart, self.number = box, box.chart, box.curve.CHARTS.index(box.chart)

    def n5_p(self, c):
        """N5 and P at the centre, for the scales of the test T2"""
        box, vn, escape = self.box, c.type, c.type in self.box.curve.ESCAPE
        s, g, ac = (float(v) for v in box.numbers[::2])
        big_a = at_centre(box.curve_tube.centre[0]).real + g * g * {'Tp': ac, 'Tm': ac, 'Ap': 1.0, 'Am': -1.0}[self.chart]
        a, w = (at_centre(m) for m in (box.escape_tube if escape else box.root_tube).centre)
        x, _, c12, c13, c23 = (at_centre(m) * 2.0 ** e for m, e in zip(c.tube.centre, c.cexp))
        m1, m2, m3 = s * s, (1 - s * s) * (1 + s * s * big_a) / 2, (1 - s * s) * (1 - s * s * big_a) / 2
        ww = w * (2 + g * g * w)
        u3 = 1 + g * g * ww
        u2 = (1j * (1 + g * g * w) + m1 * a if escape else a) ** 2
        e12, e13, e23 = {'w0': (3, 2, 0), 'w1': (0, 2, 3), 'w2': (4, 0, 4), 'w3': (4, 0, 4), 'w4': (9, 8, 0), 'w5': (0, 8, 9), 'w4cp': (9, 8, 0), 'w4cm': (9, 8, 0)}[vn]
        s6 = s ** 6 if escape else 1.0
        if escape:
            c23 = m1 * c23 + (0.5 if vn == 'w4cp' else -0.5) * x
        n5 = -(c12 ** 3 * u3 ** 2 * g ** e12 * s6 * (u2 - 1) * (m1 * u2 + m2) + m3 * u2 * u3 * (c13 ** 3 * g ** e13 * s6 * ww + g ** e23 * c23 ** 3 * (u2 - u3)))
        a1 = {'w4': g ** 9 - x ** 3, 'w4cp': g ** 9 * s6 - x ** 3, 'w4cm': g ** 9 * s6 - x ** 3}.get(vn, 1 - x ** 3)
        return n5, u2 * u3 * u3 * a1


def bounds(c, sigma):
    """rounded bounds for the weighted test, coarse first"""
    ks, low, high, k = c.data
    for slack in (12, 16, 20):
        lo, hi = [], []
        for e, a, b in zip(ks, low, high):
            q = Fraction(1) / Fraction(2) ** e
            a, b = int(a * q), int(b * q) + 1
            lo.append(a - (a >> slack) - 64)
            hi.append(b + (b >> slack) + 64)
        fine = lo[:5]
        lo = [x - (x >> 30) - 4 for x in fine]
        if min(lo) >= 1 and weighted_test([Fraction(x, ONE) for x in lo], [Fraction(x, ONE) for x in hi], sigma, k):
            return lo, hi, fine
    raise ArithmeticError('no slack in class %d' % c.number)


def exclusion(lib, c, form):
    """scales and the test for a class (for form 4 a list of three tests, of which one must hold)"""
    if c.kill == 'T2':
        n5, p = lib.n5_p(c)
        return 'B', 'atomsB', [ONE, 1 << (60 + scale(n5)), 1 << (60 + scale(p))]
    scales = [1 << (60 + c.kre), ONE, ONE]
    if c.kill == 'T3re':
        return 'A', '(Fam.t3re.atoms 0)', scales
    name = {'T3m': 't3m', 'Khigh20': 'kh20', 'Khigh10': 'kh10', 'KD8x': 'kd8p' if c.eps > 0 else 'kd8m'}[c.kill]
    slacks = (12, 30, 6) if form >= 4 else (4,) if form == 2 and c.kill == 'T3m' and abs(c.ratio) < 5 else (12,)
    tests = ['(Fam.%s.atoms %d)' % (name, c.data - (c.data >> q) - 1) for q in slacks]
    return 'A', tests if form >= 4 else tests[0], scales


def text(box):
    """box: see boxes.py"""
    lib, name, form, k = Second(box), box.name, box.form, box.curve.CHARTS.index(box.chart)
    classes, esc = box.classes, box.curve.ESCAPE
    head = box.head
    H = [c for c in classes if c.kill == 'H']
    L = ['import CS2L.TubeTyV1', 'import PTMPack_v1', 'import D3PTMN3BRec_v1']
    L += ['import CSL2.C2E%sV1' % v for v in sorted({c.type for c in classes})]
    L += sorted({('import KLiftMK1b.C2H.H%sV1' if c.data[3] == 4 else 'import CSL2.C2H%sV1') % c.type for c in H})
    L += ['import CSL2.C2SepV1', '', 'set_option autoImplicit false', 'set_option maxHeartbeats 0', 'set_option maxRecDepth 200000', '']
    L += ['/-!'] + head + ['-/', '', 'namespace %s' % name, '']
    L += ['open PTM PT P2REC1.RC P2REC1.CC CS2L.C CS2L.K2 CS2L.Cv CS2L.T NPCORE1.P2P CSL2.X CSL2.C2X CSL2.C2S CSL2.N3 P2REC1.N3D', '']
    L += ['def bx : List Int := %s' % ints([v * ONE for v in box.numbers])]
    L += ['/-- the curve tube -/', 'noncomputable def cu : CRec := %s' % tube_term(box.curve_tube)]
    L += ['theorem hcu : chkC bx %s cu = true := by decide +kernel' % powers(box.curve_rows)]
    L += ['/-- the main root tube -/', 'noncomputable def urM : CRec := %s' % tube_term(box.root_tube)]
    L += ['theorem hur : chkU %d bx cu %s urM = true := by decide +kernel' % (k, powers(box.root_rows)), 'theorem ctx : Ctx %d bx cu urM := ctx_of hcu hur' % k, '']
    if any(c.type in esc for c in classes):
        L += ['/-- the root tube of the escape type -/', 'noncomputable def urE : CRec := %s' % tube_term(box.escape_tube)]
        L += ['theorem hue : chkE %d bx cu urM %s urE = true := by decide +kernel' % (k, powers(box.escape_rows)), 'theorem ctxE : CtxE %d bx cu urM urE := ctxE_of hue' % k, '']
    for c in classes:
        n, v, e = c.number, c.type, c.type in esc
        r = 'urE' if e else 'urM'
        cs = powers(c.cexp)
        L += ['/-- class %d, type %s -/' % (n, v), 'noncomputable def cr_%d : CRec := %s' % (n, tube_term(c.tube))]
        L += ['theorem h_%d : chk_%s %d bx cu %s %s %s cr_%d = true := by decide +kernel' % (n, v, k, r, powers([a - f for a, f in zip(c.rexp, FAC[v])]), cs, n)]
        L += ['theorem t_%d (KP : (ℕ → ℝ) → (ℕ → ℂ) → Prop) : C2Tube0 %d bx (memU2 urM bx) (tube2 %s bx (kind_%s KP cA cT %d) cr_%d %s) :=' % (n, k, r, v, k, n, cs)]
        L += ['  tube_%s KP ctx %sh_%d' % (v, 'ctxE ' if e else '', n), '']
    L += ['/-! ## Exclusion -/', '']
    if form >= 4:
        L += ['theorem or3_ok {a b c : Bool} {P : Prop} (h : (a || b || c) = true) (f : a = true → P) (g : b = true → P) (k : c = true → P) : P := by', '  cases a <;> cases b <;> cases c <;> simp_all', '']
    L += ['theorem hkh : kh2OK bx = true := by decide +kernel', '']
    for c in classes:
        n, v, e = c.number, c.type, c.type in esc
        r, cs = ('urE' if e else 'urM'), powers(c.cexp)
        tube = ['noncomputable def T_%d : PTube := tube2 %s bx (kind_%s KPz cA cT %d) cr_%d %s' % (n, r, v, k, n, cs), 'theorem ok_%d : C2TubeOK %d bx (memU2 urM bx) T_%d :=' % (n, k, n)]
        if c.kill == 'H':
            lo, hi, fine = bounds(c, box.sigma)
            four = c.data[3] == 4
            q = ('KLiftMK1b.C2H.%sH' if four else 'CSL2.C2E.%sH') % v
            L += ['theorem hq_%d : %s bx %s %s = true := by decide +kernel' % (n, 'holdQ4' if four else 'holdQ', lo, hi)]
            L += ['theorem hk_%d : kOK2 %s.kH %s.oH (modsC bx %d cu urM) %s [] cr_%d (atomsH %s %s %s) = true := by decide +kernel' % (n, q, q, k, cs, n, lo, hi, fine)]
            L += tube + ['  %s.okH ctx h_%d hq_%d hk_%d' % (q, n, n, n), '']
            continue
        kind, test, scales = exclusion(lib, c, form)
        q = 'CSL2.C2E.%s' % v
        ask = 'kOK2 %s.k%s %s.o%s (modsC bx %d cu %s) %s %s cr_%d' % (q, kind, q, kind, k, r, cs, ints(scales), n)
        use = '%s.ok%s ctx %sh_%d%s' % (q, kind, 'ctxE ' if e else '', n, ' hkh' if kind == 'A' else '')
        if isinstance(test, str):
            L += ['theorem hk_%d : %s %s = true := by decide +kernel' % (n, ask, test)] + tube + ['  %s hk_%d' % (use, n), '']
        else:
            L += ['theorem hk_%d : (%s) = true := by decide +kernel' % (n, ' || '.join('%s %s' % (ask, t) for t in test))] + tube
            L += ['  or3_ok hk_%d (fun h => %s h) (fun h => %s h) (fun h => %s h)' % (n, use, use, use), '']
    L += separation(box, k)
    L += ['end %s' % name, '', '', '#print axioms %s.piece' % name]
    return '\n'.join(L) + '\n'


def separation(box, k):
    classes, esc = box.classes, box.curve.ESCAPE
    kind = {c.number: c.type for c in classes}
    asked = {c.number: set() for c in classes}

    def place(t, j):
        return ((0, 1, 3, 2, 4) if t in esc else (1, 0, 3, 2, 4))[j]

    def term(a, b, w):
        j, m = w
        if m == -1:
            return '.same %d' % place(kind[a], j)
        r = 1 if kind[a] in esc or kind[b] in esc else 0
        for x in (a, b):
            asked[x].add((place(kind[x], j), m, r))
        return '.w %d %d %d' % (j, m, r)

    rows = []
    for i, a in enumerate(classes):
        row = []
        for b in classes[i + 1:]:
            t, u = (term(a.number, b.number, w) for w in box.apart[a.number, b.number])
            row.append('⟨%s, %s⟩' % (t, u) if t != u else '.both (%s)' % t)
        rows.append('[' + ', '.join(row) + ']')
    L = ['/-! ## Separation -/', '']
    for c in classes:
        n, v, e = c.number, c.type, 'true' if c.type in esc else 'false'
        w = v.replace('w', 'v')
        L += ['noncomputable def n3_%d : TubeEntry × Bool := mkTubeEntry bx (prC %s cr_%d) (prS %s %s) .%s [%s]' % (n, e, n, e, powers(c.cexp), w, ', '.join('(%d, %d, %d)' % x for x in sorted(asked[n])))]
        L += ['theorem hn3_%d : n3_%d.2 = true := by decide +kernel' % (n, n), 'theorem he_%d : TubeEntry2 bx %d T_%d n3_%d.1 := tubeEntry2_of (v := .%s) (kindZ_%s KPz %d) rfl hn3_%d' % (n, k, n, n, w, v, k, n)]
    L += ['', 'noncomputable def ts : List (PTube × TubeEntry) :=', '  [' + ', '.join('(T_%d, n3_%d.1)' % (c.number, c.number) for c in classes) + ']']
    L += ['def wr : List (List PairWit) :=', '  [' + ',\n   '.join(rows) + ']', 'theorem hup : upperOK2 (ts.map Prod.snd) wr = true := by decide +kernel']
    L += ['theorem hts : ∀ p ∈ ts, C2TubeOK %d bx (memU2 urM bx) p.1 ∧ TubeEntry2 bx %d p.1 p.2 :=' % (k, k)]
    L += ['  ' + ' <| '.join('all_cons ⟨ok_%d, he_%d⟩' % (c.number, c.number) for c in classes) + ' <| all_nil', '', '/-- **the piece of the chart box** -/']
    return L + ['noncomputable def piece : RGK1.D3G.PieceC (D3ASM1.Core.LeadCoreSU 1) := pieceOf2 ctx ts wr hts hup (by decide +kernel)', '']
