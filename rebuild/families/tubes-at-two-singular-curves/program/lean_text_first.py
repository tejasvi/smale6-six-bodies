"""The Lean text of one box at the first singular curve: the curve, root tubes, one tube for every class, exclusion, separation, and the piece."""
import math

import engine as E
from lean_text import ONE, at_centre, bounds, exclusion, ints, powers, scale, tube_term


class First:
    """names of the library for the first singular curve"""

    def __init__(self, box):
        self.box, self.chart = box, box.chart

    def n5_p(self, c):
        """N5 and P at the centre, for the scales of the test T2"""
        box, vn, escape = self.box, c.type, c.type in self.box.curve.ESCAPE
        s, g, ga = (float(v) for v in box.numbers[::2])
        big_a = box.line[0][0] / ONE + {'Tp': g * g * ga, 'Tm': g * g * ga, 'Ap': g * g, 'Am': -g * g}[self.chart]
        w, u = (at_centre(m) for m in (box.escape_tube if escape else box.root_tube).centre)
        x, _, c12, c13, c23 = (at_centre(m) * 2.0 ** e for m, e in zip(c.tube.centre, c.cexp))
        m1, m2, m3 = s * s, (1 - s * s) * (1 + s * s * big_a) / 2, (1 - s * s) * (1 - s * s * big_a) / 2
        ww = w * (g * g * w - 2)
        u2 = 1 + g * g * ww
        if escape:
            u3 = (m1 * u - 1j * (g * g * w - 1)) ** 2
            c23 = m1 * c23 + (0.5 if vn == 'v4cp' else -0.5) * x
            n5 = -(c12 ** 3 * u3 ** 2 * g ** 8 * s ** 6 * ww * (m1 * u2 + m2) + m3 * u2 * u3 * (g ** 9 * s ** 6 * c13 ** 3 * (u3 - 1) + c23 ** 3 * (u2 - u3)))
            return n5, u2 * u3 * u3 * (g ** 9 * s ** 6 - x ** 3)
        u3 = u * u
        e12, e13, e23 = {'v0': (2, 3, 0), 'v1': (2, 0, 3), 'v2': (0, 4, 4), 'v3': (0, 4, 4), 'v4': (8, 9, 0), 'v5': (8, 0, 9)}[vn]
        n5 = -(c12 ** 3 * u3 ** 2 * g ** e12 * ww * (m1 * u2 + m2) + m3 * u2 * u3 * (g ** e13 * c13 ** 3 * (u3 - 1) + g ** e23 * c23 ** 3 * (u2 - u3)))
        a1 = {'v0': 1 - x ** 3, 'v1': 1 - x ** 3, 'v2': -x * (3 * (1 + g * g * x) + (g * g * x) ** 2), 'v3': 1 - (-1 + g * g * x) ** 3, 'v4': g ** 9 - x ** 3, 'v5': 1 - g ** 9 * x ** 3}[vn]
        return n5, u2 * u3 * u3 * a1


def _lower(m, radius):
    """half of a certified lower bound of |X| on the tube"""
    re, im = E.coefficients(m)
    t = math.isqrt(re[0] ** 2 + im[0] ** 2) - sum(abs(v) for v in re[1:]) - sum(abs(v) for v in im[1:]) - radius
    assert t > 0
    return t // 2


def text(box):
    """box: see boxes.py"""
    lib, name, form, ch, k = First(box), box.name, box.form, box.chart, box.curve.CHARTS.index(box.chart)
    esc = list(box.curve.ESCAPE)
    own, far = [c for c in box.classes if c.type not in esc], [c for c in box.classes if c.type in esc]
    classes = own + far
    H = [c for c in classes if c.kill == 'H']
    L = ['import CSL1.Kind%sV1' % ch, 'import CSL2.KindTC%sV1' % ch, 'import CSLM.%s2' % ch, 'import PTMPack_v1', 'import D3PTMN3BRec_v1']
    L += ['import CSL2.Ex%s%sV1' % (ch, v) for v in sorted({c.type for c in classes})] + sorted({'import CSL2.ExH%s%sV1' % (ch, c.type) for c in H}) + ['import CSL2.SepV1', '']
    L += ['set_option autoImplicit false', 'set_option maxHeartbeats 0', 'set_option maxRecDepth 200000', '']
    L += ['/-!'] + box.head + ['classes here: %d of the types v0 .. v5, %d of the escape types; exclusion and separation below (%s)' % (len(own), len(far), box.writer), '-/', '', 'namespace %s' % name, '']
    L += ['open PTM PT NPCORE1.P2P P2REC1.RC P2REC1.CC CSL1.C CSL1.AP CSL1.P CSL1.T CSL2.T CSL2.X CSL2.N3 P2REC1.N3D', '']
    L += ['def bx : List Int := %s' % ints([v * ONE for v in box.numbers])] + ['theorem hbx%d : 0 < bx.getD %d 0 := by decide' % (i, i) for i in (1, 3, 5)]
    L += ['', '/-- digits and radius of the pin A* -/', 'def dg : List Int := %s' % ints(box.line[0]), 'def ae : Nat := %d' % box.line[1]]
    L += ['theorem hat : aTest bx dg ae = true := by decide +kernel', 'theorem hmo : aModOK dg = true := by decide +kernel']
    L += ['noncomputable def am : CM := aMod dg ae', 'theorem hA : AInBox bx am := fun _ hR hs => inA_box hat hmo hbx3 hbx5 hR hs']
    L += ['theorem h8 : ∀ R : ℕ → ℝ, p2InBox bx R → R 0 ≤ 1 / 8 := fun _ hR => s_le_of_aTest hat hR', '']
    S = 'NPCORE1.CSS.%s' % ch
    a, b = (1 << (60 + e) for e in box.root_rows)
    L += ['/-- the root tube -/', 'noncomputable def urM : URec := %s' % tube_term(box.root_tube)]
    L += ['theorem hU_ok : uOKCA CSLM.%s.fF_U CSLM.%s.fJ_U %s.U.UO CSL1.J.%s.U.JO bx am %d %d urM = true := by decide +kernel' % (ch, ch, S, ch, a, b)]
    L += ['theorem hM : UCertA CSL1.I.%s.uMain bx am urM := CSLM.%s.uc hU_ok (by decide) (by decide)' % (ch, ch), 'def hUuniq := hUuniqC hM %d hbx1 hbx3 hbx5 hA h8 CSL1.R.%s.hrow' % (k, ch), '']
    for c in own:
        n, v = c.number, c.type
        shifted = v in box.curve.SHIFT
        L += ['/-- class %d, type %s -/' % (n, v), 'noncomputable def rS_%d : List Int := %s' % (n, powers(c.rexp)), 'noncomputable def cS_%d : List Int := %s' % (n, powers(c.cexp))]
        L += ['noncomputable def cr_%d : CRec := %s' % (n, tube_term(c.tube))]
        L += ['theorem hc_%d : (cOKCA CSLM.%s.fF_%s CSLM.%s.fJ_%s CSL2.SB.%s.%s.clsO CSL2.JB.%s.%s.JO bx am urM rS_%d cS_%d cr_%d ||' % (n, ch, v, ch, v, ch, v, ch, v, n, n, n)]
        L += ['    cOKCA CSLK.%s.%s.fF CSLK.%s.%s.fJ NPCORE1.CSS.%s.%s.clsO CSL1.J.%s.%s.JO bx am urM rS_%d cS_%d cr_%d) = true := by decide +kernel' % (ch, v, ch, v, ch, v, ch, v, n, n, n)]
        L += ['theorem hC_%d : CCertA CSL1.I.%s.cls_%s bx am urM cS_%d cr_%d :=' % (n, ch, v, n, n), '  CSLM.%s.cc2_%s hM.mkok hc_%d (by intro k hk; interval_cases k <;> decide +kernel)' % (ch, v, n)]
        if shifted:
            L += ['theorem hx_%d : xgOK bx cS_%d cr_%d = true := by decide +kernel' % (n, n, n)]
        L += ['theorem h0_%d (KP : (ℕ → ℝ) → (ℕ → ℂ) → Prop) :' % n, '    CTube0 %d bx (memUC urM bx) (cTube urM bx (NPCORE1.CSG.%s.kindV_%s KP) cr_%d cS_%d) :=' % (k, ch, v, n, n)]
        L += ['  CSL1.K.%s.tube0_%s KP hM hC_%d hbx1 hbx3 hbx5 hA h8 (by intro j hj; interval_cases j <;> decide +kernel)%s' % (ch, v, n, ' hx_%d' % n if shifted else ''), '']
    if far:
        a, b = (1 << (60 + e) for e in box.escape_rows)
        L += ['/-- the root tube in (w, V) -/', 'noncomputable def urV : URec := %s' % tube_term(box.escape_tube)]
        L += ['theorem hV_ok : uOKCA CSLM.%s.fF_UV CSLM.%s.fJ_UV CSL2.S.%s.UV.UO CSL2.J.%s.UV.JO bx am %d %d urV = true := by decide +kernel' % (ch, ch, ch, ch, a, b)]
        L += ['theorem hV : UCertA CSL2.IC.%s.uV bx am urV := CSLM.%s.ucV hV_ok (by decide) (by decide)' % (ch, ch), 'theorem hinc : incE bx urM urV = true := by decide +kernel', '']
    for c in far:
        n, v, i = c.number, c.type, esc.index(c.type)
        L += ['/-- class %d, type %s -/' % (n, v), 'noncomputable def rS_%d : List Int := %s' % (n, powers(c.rexp)), 'noncomputable def cS_%d : List Int := %s' % (n, powers(c.cexp))]
        L += ['noncomputable def cr_%d : CRec := %s' % (n, tube_term(c.tube))]
        L += ['theorem hc_%d : cOKCA CSLM.%s.fF_%s CSLM.%s.fJ_%s CSL2.SC.%s.v%d.clsO CSL2.J.%s.v%d.JO bx am urV rS_%d cS_%d cr_%d = true := by decide +kernel' % (n, ch, v, ch, v, ch, i, ch, i, n, n, n)]
        L += ['theorem hC_%d : CCertA CSL2.IC.%s.cls_%s bx am urV cS_%d cr_%d :=' % (n, ch, v, n, n), '  CSLM.%s.cc_%s hV.mkok hc_%d (by intro k hk; interval_cases k <;> decide +kernel)' % (ch, v, n)]
        L += ['theorem hx_%d : xyE bx cS_%d cr_%d %d = true := by decide +kernel' % (n, n, n, _lower(c.tube.centre[0], c.tube.radii[0]))]
        L += ['theorem h0_%d (KP : (ℕ → ℝ) → (ℕ → ℂ) → Prop) :' % n, '    CTube0 %d bx (memUC urM bx) (cTube urV bx (CSL2.G.%s.kindE_v%d KP) cr_%d cS_%d) :=' % (k, ch, i, n, n)]
        L += ['  CSL2.KTC.%s.tube0_%s KP hM hV hC_%d hinc hbx1 hbx3 hbx5 hA h8 (by intro j hj; interval_cases j <;> decide +kernel) hx_%d' % (ch, v, n, n), '']
    L += ['/-! ## Exclusion -/', '']
    if form >= 4:
        L += ['theorem or3_ok {a b c : Bool} {P : Prop} (h : (a || b || c) = true) (f : a = true → P) (g : b = true → P) (k : c = true → P) : P := by', '  cases a <;> cases b <;> cases c <;> simp_all', '']
    L += ['theorem hkh : khOK bx = true := by decide +kernel', '']
    for c in classes:
        n, v = c.number, c.type
        far_ = v in esc
        tail = '%s.ok%s (h0_%d KPz) %s.mkok hC_%d.len hC_%d.mkok hbx1 hbx3 hbx5 hA (by intro j hj; interval_cases j <;> decide +kernel)%s'
        if c.kill == 'H':
            lo, hi, fine = bounds(c, box.sigma)
            q, K = 'CSL2.E.%s.%sH' % (ch, v), 'NPCORE1.CSG.%s.kindV_%s' % (ch, v)
            L += ['def lo_%d : List ℕ := %s' % (n, lo), 'def hi_%d : List ℕ := %s' % (n, hi), 'theorem hq_%d : holdQ bx lo_%d hi_%d = true := by decide +kernel' % (n, n, n)]
            L += ['theorem hk_%d : kOKA %s.kH %s.oH bx am urM rS_%d cS_%d [] cr_%d (atomsH lo_%d hi_%d %s) = true := by decide +kernel' % (n, q, q, n, n, n, n, n, fine)]
            L += ['noncomputable def T_%d : PTube := cTube urM bx (%s KPz) cr_%d cS_%d' % (n, K, n, n), 'theorem ok_%d : CTubeOK %d bx (memUC urM bx) T_%d :=' % (n, k, n)]
            L += ['  ' + tail % (q, 'H', n, 'hM', n, n, '') + ' hq_%d hk_%d' % (n, n), '']
            continue
        kind, test, scales = exclusion(lib, c, form if form >= 4 else 1)
        r, hU = ('urV', 'hV') if far_ else ('urM', 'hM')
        K = 'CSL2.G.%s.kindE_v%d' % (ch, esc.index(v)) if far_ else 'NPCORE1.CSG.%s.kindV_%s' % (ch, v)
        q = 'CSL2.E.%s.%s' % (ch, v)
        ask = 'kOKA %s.k%s %s.o%s bx am %s rS_%d cS_%d kS_%d cr_%d' % (q, kind, q, kind, r, n, n, n, n)
        use = tail % (q, kind, n, hU, n, n, ' hkh' if kind == 'A' else '')
        L += ['noncomputable def kS_%d : List Int := %s' % (n, ints(scales))]
        L += ['theorem hk_%d : %s = true := by decide +kernel' % (n, '%s %s' % (ask, test) if isinstance(test, str) else '(' + ' || '.join('%s %s' % (ask, t) for t in test) + ')')]
        L += ['noncomputable def T_%d : PTube := cTube %s bx (%s KPz) cr_%d cS_%d' % (n, r, K, n, n), 'theorem ok_%d : CTubeOK %d bx (memUC urM bx) T_%d :=' % (n, k, n)]
        L += ['  %s hk_%d' % (use, n) if isinstance(test, str) else '  or3_ok hk_%d (fun h => %s h) (fun h => %s h) (fun h => %s h)' % (n, use, use, use), '']
    L += separation(box, classes, k)
    return '\n'.join(L + ['end %s' % name, '', '', '#print axioms %s.piece' % name]) + '\n'


def separation(box, classes, k):
    esc = box.curve.ESCAPE
    kind = {c.number: c.type for c in classes}
    asked = {c.number: set() for c in classes}

    def term(a, b, w):
        j, m = w
        if m == -1:
            return '.same %d' % j
        r = 1 if kind[a] in esc or kind[b] in esc else 0
        for x in (a, b):
            asked[x].add((j, m, r))
        return '.w %d %d %d' % (j, m, r)

    rows = []
    for i, a in enumerate(classes):
        row = []
        for b in classes[i + 1:]:
            p = (a.number, b.number) if a.number < b.number else (b.number, a.number)
            t, u = (term(a.number, b.number, w) for w in box.apart[p])
            row.append('⟨%s, %s⟩' % (t, u) if t != u else '.both (%s)' % t)
        rows.append('[' + ', '.join(row) + ']')
    L = ['/-! ## Separation -/', '']
    for c in classes:
        L.append('noncomputable def n3_%d : TubeEntry × Bool := mkTubeEntry bx cr_%d cS_%d .%s [%s]' % (c.number, c.number, c.number, c.type, ', '.join('(%d, %d, %d)' % x for x in sorted(asked[c.number]))))
    for c in classes:
        n, v = c.number, c.type
        z = 'kindZOf_%s KPz %d _ _ _' % (v, k) if v in esc else 'kindZOf_%s KPz %d _ _ _ _ (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩)' % (v, k)
        L += ['theorem hn3_%d : n3_%d.2 = true := by decide +kernel' % (n, n), 'theorem he_%d : TubeEntryC bx %d T_%d n3_%d.1 := tubeEntryC_of (%s) hn3_%d' % (n, k, n, n, z, n)]
    L += ['', 'noncomputable def ts : List (PTube × TubeEntry) :=', '  [' + ', '.join('(T_%d, n3_%d.1)' % (c.number, c.number) for c in classes) + ']', 'def wr : List (List PairWit) :=', '  [' + ',\n   '.join(rows) + ']']
    L += ['theorem hup : checkUpper (ts.map Prod.snd) wr = true := by decide +kernel', 'theorem hts : ∀ p ∈ ts, CTubeOK %d bx (memUC urM bx) p.1 ∧ TubeEntryC bx %d p.1 p.2 :=' % (k, k)]
    L += ['  ' + ' <| '.join('all_cons ⟨ok_%d, he_%d⟩' % (c.number, c.number) for c in classes) + ' <| all_nil', '', '/-- **the piece of the chart box** -/']
    return L + ['noncomputable def piece : RGK1.D3G.PieceC (D3ASM1.Core.LeadCoreSU 1) :=', '  pieceOf %d bx (memUC urM bx) hUuniq ts wr hts hup (by decide +kernel)' % k, '']
