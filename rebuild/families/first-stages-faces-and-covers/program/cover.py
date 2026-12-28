"""The covers of a parent rectangle by the rectangles of its records, as Lean text.

A parent is a tight record over a rectangle of two masses; it was cut into four quarters 00, 01, 10, 11, and some quarters again into smaller parts, and each part got a record of its own.
four(..): the four quarters cover the parent.  refined(..): quarters and smaller parts; the proof of the cover is a tree of cuts that Lean checks.
Every record stands twice in the library, here with its coefficients in full and once in packed form; the text also shows that both are the same."""
import re

import first_stage as S

KORD = ((0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2))


def li(c):
    return '(%d)' % c if c < 0 else '%d' % c


def _same(o, d, name, sub, twin, short):
    """the record written out as definition `name`, and the theorems that it is the packed one"""
    A = o.append
    t = S.record_def(d)
    o.append(t[0].replace('def dP :', 'def %s :' % name))
    o.extend(t[1:])
    A('')
    for nm, fld, k in (('pc0', 'pc', 0), ('pc1', 'pc', 1), ('h0', 'h', 0), ('h1', 'h', 1)):
        A('theorem %s_%s : %s.%s %d = (%s).%s %d := by decide +kernel' % (nm, sub, name, fld, k, twin, fld, k))
    for nm, fld in (('hR', 'rR'), ('hI', 'rI')):
        A('theorem %s_%s : ∀ j < 6, %s.%s j = (%s).%s j := by' % (nm, sub, name, fld, twin, fld))
        A('  intro j hj')
        A('  interval_cases j <;> decide +kernel')
    for a in range(12):
        co = {(i, j): c for i, j, c in d.P[a]}
        A('theorem hDk%d_%s : (%s).P %d = [%s] := by decide +kernel' % (a, sub, twin, a, ', '.join('(%d, %d, %s)' % (i, j, li(co[(i, j)])) for i, j in KORD)))
        A('theorem hL%d_%s : %s.P %d = [%s] := rfl' % (a, sub, name, a, ', '.join('(%d, %d, %s)' % (i, j, li(c)) for i, j, c in d.P[a])))
        A('theorem hP%d_%s (q : Nat → ℝ) : RG.Eng.Peval (%s.P %d) q = RG.Eng.Peval ((%s).P %d) q := by' % (a, sub, name, a, twin, a))
        A('  rw [hL%d_%s, hDk%d_%s]' % (a, sub, a, sub))
        A('  simp only [RG.Eng.Peval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]')
        A('  ring')
    A('theorem hP_%s : ∀ j < 12, ∀ q, RG.Eng.Peval (%s.P j) q = RG.Eng.Peval ((%s).P j) q := by' % (sub, name, twin))
    A('  intro j hj q')
    A('  interval_cases j')
    A('  exacts [%s]' % ', '.join('hP%d_%s q' % (a, sub) for a in range(12)))
    A('theorem tight_iff_%s (c : RG.Eng.Cert) : RG.Eng.TightOK c %s ↔ RG.Eng.TightOK c (%s) :=' % (sub, name, twin))
    A('  MonoProd1.KCPBridge.TightOK_iff_of c _ _ pc0_%s pc1_%s h0_%s h1_%s hP_%s hR_%s hI_%s' % ((sub,) * 7))
    if short:
        A('theorem prect_eq_%s : %s.prect = (%s).prect :=' % (sub, name, twin))
        A('  MonoProd1.KCPBridge.prect_eq_of _ _ pc0_%s pc1_%s h0_%s h1_%s' % ((sub,) * 4))


class Part:
    """one record of the cover: id (00 .. 11, or 01s4q23), module of its first stage, module and number of the packed form, module and line of the link to the parent, the record itself"""

    def __init__(s, id, module, kmod, ki, lmod, lline, record, replaced=False):
        s.id, s.module, s.kmod, s.ki, s.lmod, s.lline, s.d, s.replaced = id, module, kmod, ki, lmod, lline, record, replaced
        s.name = 'd' + id
        s.twin = '%s.Dk %s' % (kmod, ki)

    def box(s):
        (a, b), (h, k) = s.d.pc, s.d.h
        return (a - h, a + h, b - k, b + k)


def four(mod, edition, source, line, ck, parts):
    LM, LL = parts[0].lmod, parts[0].lline
    o = []
    A = o.append
    A('import MonoProd1.KCPBridgeV1')
    for k in sorted({p.kmod for p in parts}):
        A('import %s' % k)
    A('import %s' % LM)
    o += ['', 'set_option autoImplicit false', 'set_option maxRecDepth 100000', 'set_option maxHeartbeats 4000000', '']
    A('/-! # %s (monoProd1, py/kcp_cover_gen_%s.py): record cover + TightOK of huge parent %s line %s on monoProd1\'s section' % (mod, edition, source, line))
    A('records, for rmainTile1h1\'s RMT1.HugeLeafV1. `cK` = the strip list\'s cert term = kcheckP1\'s `%s.tl%s` cert;' % (LM, LL))
    A('each `d<ij>` is the section\'s `dP` text verbatim (`<section>.G<g>.dP = d<ij>` by `rfl`):')
    for p in parts:
        A('S%s = %s (packed twin %s).' % (p.id, p.module, p.twin))
    A('Standard axioms only. -/')
    o += ['', 'namespace %s' % mod, '', 'noncomputable abbrev cK : RG.Eng.Cert := %s' % ck, '']
    for p in parts:
        _same(o, p.d, p.name, p.id, p.twin, True)
        A('')
    A('noncomputable def D : List RG.Eng.PCert := [%s]' % ', '.join(p.name for p in parts))
    A('')
    A('/-- **the record cover on monoProd1\'s section records** -/')
    A('theorem hcov : ∀ r2 r3 : ℝ, cK.prect.memR r2 r3 → ∃ d ∈ D, d.prect.memR r2 r3 := by')
    A('  intro r2 r3 h')
    A('  obtain ⟨k, hk, hm, -⟩ := %s.tl%s r2 r3 h' % (LM, LL))
    A('  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk')
    A('  rcases hk with rfl | rfl | rfl | rfl <;>')
    A('  first')
    for p in parts:
        A('  | exact ⟨%s, by simp [D], by rw [prect_eq_%s]; exact hm⟩' % (p.name, p.id))
    A('')
    A('/-- **TightOK of the parent cert on every section record** -/')
    _tight(o, mod, parts)
    return '\n'.join(o) + '\n'


def _tight(o, mod, parts):
    A = o.append
    A('theorem htight : ∀ d ∈ D, RG.Eng.TightOK cK d := by')
    A('  intro d hd')
    A('  simp only [D, List.mem_cons, List.mem_nil_iff, or_false] at hd')
    A('  rcases hd with %s' % ' | '.join(['rfl'] * len(parts)))
    for p in parts:
        A('  · exact (tight_iff_%s cK).mpr (%s.tlAll%s _ (List.mem_map.mpr ⟨%s, by simp, rfl⟩))' % (p.id, p.lmod, p.lline, p.ki))
    o += ['', 'end %s' % mod, '', '#print axioms %s.hcov' % mod, '#print axioms %s.htight' % mod]


def _tree(R, rects):
    """cuts of the rectangle R such that every piece lies in one of the rectangles"""
    for k, q in enumerate(rects):
        if q[0] <= R[0] and R[1] <= q[1] and q[2] <= R[2] and R[3] <= q[3]:
            return 'RG.Eng.CTree.leaf %d' % k
    for i, nm in ((0, 'sx'), (2, 'sy')):
        cut = sorted({x for q in rects for x in (q[i], q[i + 1]) if R[i] < x < R[i + 1]})
        if cut:
            x = cut[len(cut) // 2]
            a, b = list(R), list(R)
            a[i + 1] = b[i] = x
            L = _tree(a, rects)
            if L is not None:
                M = _tree(b, rects)
                if M is not None:
                    return 'RG.Eng.CTree.%s (%d) (%s) (%s)' % (nm, x, L, M)
    return None


def refined(mod, edition, kind, whose, family, line, ck, base, R, parts):
    """parts: the four quarters first, then the smaller parts; a quarter with replaced = True is not itself in the cover; R: the rectangle of the parent; base: module and line of the link of the four quarters"""
    quads, small = parts[:4], parts[4:]
    items = []
    for q in quads:
        items += [p for p in small if p.id.startswith(q.id + 's')] if q.replaced else [q]
    small = [p for q in quads if q.replaced for p in small if p.id.startswith(q.id + 's')]
    imports = ['MonoProd1.KCPBridgeV1']
    for p in quads + small:
        for m in (p.kmod, p.lmod):
            if m not in imports:
                imports.append(m)
    rects = [p.box() for p in items]
    tree = _tree(R, rects)
    if tree is None:
        raise SystemExit('the parts do not cover: ' + mod)
    o = ['import %s' % m for m in imports]
    A = o.append
    o += ['', 'set_option autoImplicit false', 'set_option maxHeartbeats 0', 'set_option maxRecDepth 100000', '']
    A('/-! # %s (GENERATED by monoProd1 py/%s.py): %s cover and TightOK for %s parent %s.' % (mod, edition, kind, family, line))
    for p in items:
        A('S%s = %s (packed twin %s).' % (p.id, p.module, p.twin))
    for q in quads:
        if q.replaced:
            A('PARENT S%s = %s (packed twin %s; replaced in D, def d%s + htight_p%s provided).' % (q.id, q.module, q.twin, q.id, q.id))
    o += ['-/', '', 'namespace %s' % mod, '', 'noncomputable abbrev cK : RG.Eng.Cert := %s' % ck, '']
    for p in quads + small:
        short = len(p.id) == 2
        _same(o, p.d, p.name, p.id, p.twin, short)
        if short:
            A('theorem htight_p%s : RG.Eng.TightOK cK %s :=' % (p.id, p.name))
            A('  (tight_iff_%s cK).mpr (%s.tlAll%s _ (List.mem_map.mpr ⟨%s, by simp, rfl⟩))' % (p.id, p.lmod, p.lline, p.ki))
        A('')
    A('noncomputable def Dquad : List RG.Eng.PCert := [d00, d01, d10, d11]')
    A('')
    A('/-- **the 4-quadrant parent cover on cK.prect (for SubSecV1 1-unit boundary splits)** -/')
    A('theorem hcov_quad : ∀ r2 r3 : ℝ, cK.prect.memR r2 r3 → ∃ d ∈ Dquad, d.prect.memR r2 r3 := by')
    A('  intro r2 r3 h')
    A('  obtain ⟨k, hk, hm, -⟩ := %s.tl%s r2 r3 h' % tuple(base))
    A('  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk')
    A('  rcases hk with rfl | rfl | rfl | rfl <;>')
    A('  first')
    for q in quads:
        A('  | exact ⟨%s, by simp [Dquad], by rw [prect_eq_%s]; exact hm⟩' % (q.name, q.id))
    A('')
    A('noncomputable def D : List RG.Eng.PCert := [%s]' % ', '.join(p.name for p in items))
    A('')
    A('def cRect : RG.Eng.IRect := ⟨%d, %d, %d, %d⟩' % tuple(R))
    A('def dRects : List RG.Eng.IRect := [%s]' % ', '.join('⟨%d, %d, %d, %d⟩' % b for b in rects))
    A('def covTree : RG.Eng.CTree := %s' % tree)
    A('')
    A('theorem hcRect : cK.prect = cRect := by')
    A('  have h0 : cK.pc 0 = %d := by decide +kernel' % ((R[0] + R[1]) // 2))
    A('  have h1 : cK.pc 1 = %d := by decide +kernel' % ((R[2] + R[3]) // 2))
    A('  have h2 : cK.h 0 = %d := by decide +kernel' % ((R[1] - R[0]) // 2))
    A('  have h3 : cK.h 1 = %d := by decide +kernel' % ((R[3] - R[2]) // 2))
    A('  simp only [RG.Eng.Cert.prect, cRect, h0, h1, h2, h3]')
    A('  rfl')
    A('')
    A('theorem hdRects : D.map RG.Eng.PCert.prect = dRects := by')
    A('  simp only [D, dRects, List.map_cons, List.map_nil, RG.Eng.PCert.prect, %s]' % ', '.join(p.name for p in items))
    A('  rfl')
    A('')
    A('theorem hcovB : RG.Eng.CTree.check dRects cRect covTree = true := by decide +kernel')
    A('')
    A('/-- **the record cover on monoProd1\'s %s + kept quadrant records** -/' % whose)
    A('theorem hcov : ∀ r2 r3 : ℝ, cK.prect.memR r2 r3 → ∃ d ∈ D, d.prect.memR r2 r3 := by')
    A('  intro r2 r3 h')
    A('  rw [hcRect] at h')
    A('  obtain ⟨S, hS, hm⟩ := RG.Eng.CTree.check_sound dRects covTree cRect hcovB r2 r3 h')
    A('  rw [← hdRects, List.mem_map] at hS')
    A('  obtain ⟨d, hd, rfl⟩ := hS')
    A('  exact ⟨d, hd, hm⟩')
    A('')
    A('/-- **TightOK of the parent cert on every section record in D** -/')
    _tight(o, mod, items)
    return '\n'.join(o) + '\n'
