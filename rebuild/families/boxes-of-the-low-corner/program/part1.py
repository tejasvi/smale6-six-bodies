"""Part 1: the Lean files of the boxes in the chart (s, alpha, eta), masses (s^3, alpha s^3, eta alpha s^3), and of the files above them.
  class_text   PieceB1.D1.B<number>_<class>   the certificate of one box for one choice of the two cube roots of unity
  chunk_text   PieceB1.P1C<k>                 the count on 8 boxes, out of their 40 certificates
  above        PieceB1.P1S<..>, P1DefsV1, P1TopV1: the tree that covers the whole region with the boxes
The head comment of every file names the first maker and the first program. Lean stores it, so it stays word for word."""
from fractions import Fraction as Fr
import old_chart as g1
import records as cm
import part1_cert as cert

CL = [('11', '1', '1', 'cOne', 'cOne', 'hAB_11M', False), ('1w', '1', 'om', 'cOne', 'cOm', 'hAB_1wM', False),
      ('w1', 'om', '1', 'cOm', 'cOne', 'hAB_w1M', False), ('ww', 'om', 'om', 'cOm', 'cOm', 'hAB_wwM', False),
      ('ww2', 'om', 'om ^ 2', 'cOm', 'cOm2', 'hAB_ww2M', True)]
HEAD_CLASS = '(pieceB1 pb_emit13_v1 via ep1Tube1 ep1_g1emit_v1 text)'
A11, A13, E9, E34, SMAX = Fr(11, 32), Fr(13, 32), Fr(9, 16), Fr(3, 4), Fr(21, 64)


def rl(x):
    x = Fr(x)
    return '(%d : ℝ)' % x.numerator if x.denominator == 1 else '((%d : ℝ) / %d)' % (x.numerator, x.denominator)


def space(idx, cn):
    return 'EP1G1.PieceB.D1.B%05d_%s' % (idx, cn)


def class_text(idx, cn, box):
    pR, hR, pH, hH = g1.boxes_exact(*box)
    info, out, bnd = cert.build13(cn, pR, hR, pH, hH)
    if not (info['ok'] and all(cert.seps_exact(box, bnd)[1])):
        raise RuntimeError('no certificate for box %d class %s: %s' % (idx, cn, info['msg']))
    mod = space(idx, cn)
    _, _, la, lb, _ = cm.CLASSES[cn]
    L = ['import EP1G1.CertMix1111DefsV1', '', 'set_option autoImplicit false', 'set_option maxRecDepth 100000', '',
         '/-! # %s %s: 1+1+1+1 class census certificate, class %s (scale 2^80). Box s in [%s, %s], alpha in [%s, %s], '
         'eta in [%s, %s]; R box (s, alpha, eps) pc = %s, h = %s; H / E box (c, alpha, eta) pc = %s, h = %s. -/' %
         ((mod, HEAD_CLASS, cn) + tuple(box) + (pR[:3], hR[:3], pH[:3], hH[:3])), '', 'namespace %s' % mod, '',
         'open RegMhR1.Mix EP1G1.Mix1111 P1CN.B4 P1CN.B4.Cert HA1.GK', '']
    for nm, v in (('pcR', pR), ('hR', hR), ('pcH', pH), ('hH', hH), ('pcE', pH), ('hE', hH)):
        L.append('noncomputable def %s : List Int := %s' % (nm, cm.lean_li(v)))
    L += ['noncomputable def %s : Int := %d' % (nm, bnd[nm]) for nm in ('bR', 'KH', 'bH', 'KE')] + ['']
    for kind in ('R', 'H', 'E'):
        L += ['noncomputable def recs%s : List Rec := [' % kind, ',\n'.join(cm.lean_rec(D) for D, _ in out[kind]), '  ]', '']
    L.append('theorem ok : certOKMix1111 %s %s pcR hR recsR pcH hH recsH pcE hE recsE bR KH bH KE = true := by decide +kernel' % (la, lb))
    L += ['theorem all%s : allGM recs%s = true := by decide +kernel' % (k, k) for k in 'RHE']
    L += ['', 'end %s' % mod, ''] + ['#print axioms %s.%s' % (mod, t) for t in ('ok', 'allR', 'allH', 'allE')]
    return '\n'.join(L) + '\n'


def box_theorem(idx, box):
    s0, s1, a0, a1, e0, e1 = box
    xs, _ = cert.seps_exact(box, {'KH': 0, 'KE': 0, 'bR': 0, 'bH': 0})
    T = ['theorem box_%05d (s al et : ℝ) (hs1 : %s ≤ s) (hs2 : s ≤ %s) (ha1 : %s ≤ al) (ha2 : al ≤ %s) (he1 : %s ≤ et)' %
         (idx, rl(s0), rl(s1), rl(a0), rl(a1), rl(e0)),
         '    (he2 : et ≤ %s) (hs0 : 0 < s) (ha0 : 0 < al) (he0 : 0 < et) :' % rl(e1),
         '    CensusAllM (ofR ![s ^ 3, al * s ^ 3, et * al * s ^ 3]) :=',
         '  censusAllM_of_five ![s ^ 3, al * s ^ 3, et * al * s ^ 3]']
    for (cn, aa, bb, A, B, hab, sing) in CL:
        M = space(idx, cn)
        hlen = 'Or.inr ⟨by decide, rfl, rfl⟩' if sing else 'Or.inl (by decide)'

        def g(lst):
            return '(by simp only [%s.%s] <;> norm_num [SC])' % (M, lst)

        def eq(l1, l2):
            return '(by simp only [%s.%s, %s.%s] <;> rfl)' % (M, l1, M, l2)

        def r3(lst):
            return '(by simp only [%s.%s] <;> rfl)' % (M, lst)
        T.append('    (classCensusAll1111_box %s (%s) %s %s %s %s.pcR %s.hR %s.pcH %s.hH %s.pcE %s.hE %s.recsR %s.recsH %s.recsE' %
                 ((aa, bb, A, B, hab) + (M,) * 9))
        T.append('      %s.bR %s.KH %s.bH %s.KE %s.ok %s.allR %s.allH %s.allE (%s)' % ((M,) * 8 + (hlen,)))
        T.append('      %s %s %s %s %s %s' % (r3('pcR'), r3('hR'), r3('pcH'), r3('hH'), r3('pcE'), r3('hE')))
        T.append('      %s %s %s %s %s %s %d %d %d %d %d %d' % (rl(s0), rl(s1), rl(a0), rl(a1), rl(e0), rl(e1),
                 xs[0].numerator, xs[0].denominator, xs[1].numerator, xs[1].denominator, xs[2].numerator, xs[2].denominator))
        T.append('      %s %s %s %s %s %s' % (g('pcR'), g('hR'), g('pcR'), g('hR'), g('pcR'), g('hR')))
        T.append('      %s %s %s %s %s %s' % (g('pcH'), g('hH'), eq('pcH', 'pcR'), eq('hH', 'hR'), g('pcH'), g('hH')))
        T.append('      %s %s %s %s %s %s' % (eq('pcE', 'pcH'), eq('hE', 'hH'), eq('pcE', 'pcH'), eq('hE', 'hH'), eq('pcE', 'pcH'), eq('hE', 'hH')))
        T.append('      (by norm_num) (by norm_num) (by simp only [%s.KH, %s.bR]; decide)' % (M, M))
        T.append('      (by norm_num) (by norm_num) (by simp only [%s.KE, %s.bR]; decide)' % (M, M))
        T.append('      (by norm_num) (by norm_num) (by simp only [%s.KE, %s.bH]; decide)' % (M, M))
        T.append('      (by simp only [%s.bR]; decide) (by simp only [%s.bH]; decide)' % (M, M))
        T.append('      s al et hs1 hs2 ha1 ha2 he1 he2 hs0 ha0 he0 (by norm_num) (by norm_num) (by norm_num))')
    return T + ['']


def chunk_text(k, boxes):
    mod = 'EP1G1.PieceB.P1C%04d' % k
    ids = [i for i in range(8 * k + 1, 8 * k + 9) if i in boxes]
    T = ['import EP1G1.CensusBox1111V1'] + ['import PieceB1.D1.B%05d_%s' % (i, c[0]) for i in ids for c in CL]
    T += ['', 'set_option autoImplicit false', 'set_option maxHeartbeats 8000000', '',
          '/-! # %s (pieceB1 pb_emit13_v1): piece-(b) part-1 old-chart census boxes (1+3 certificates, empty E family), chunk %d. -/' % (mod, k), '',
          'namespace %s' % mod, '', 'open RegMhR1.Mix RegMhR1.Mix211 EP1G1.Mix1111 P1CN.B4 P1CN.B4.Cert HA1.GK L8B.F1.Iv', '']
    for i in ids:
        T += box_theorem(i, boxes[i])
    T += ['end %s' % mod, ''] + ['#print axioms %s.box_%05d' % (mod, i) for i in ids]
    return '\n'.join(T) + '\n'


# ---- the tree above the boxes: a node is halved along its relatively widest side; a node inside W1env, one beyond the last mass ratio and the holes need no box


def halves(b):
    s0, s1, a0, a1, e0, e1 = b
    rel = [(s1 - s0) / Fr(3, 16), (a1 - a0) / Fr(1, 8), (e1 - e0) / Fr(1, 8)]
    ax = max(range(3), key=lambda i: rel[i])
    lo, hi, mid = list(b), list(b), (b[2 * ax] + b[2 * ax + 1]) / 2
    lo[2 * ax + 1] = hi[2 * ax] = mid
    return ax, mid, tuple(lo), tuple(hi)


def eta_parts(e0, e1):
    cuts = sorted(set([e0, e1] + [x for x in (E9, E34) if e0 < x < e1]))
    return list(zip(cuts, cuts[1:]))


def part_kind(a0, a1, u0, u1):
    wmin, wmax = 1 - a1 * (1 + u1), 1 - a0 * (1 + u0)
    if wmin >= -A11 and wmax <= A11:
        return 'A'
    return 'B' if u0 >= E9 and u1 <= E34 and wmin >= -A11 and wmax <= A13 else ''


def inside_w1env(b):
    return all(part_kind(b[2], b[3], u0, u1) for (u0, u1) in eta_parts(b[4], b[5]))


def w1_part_lines(a0, a1, u0, u1, pad):
    L = [pad + 'have hp := mul_le_mul (show %s ≤ et by linarith) (show %s ≤ al by linarith) (by norm_num) (by linarith)' % (rl(u0), rl(a0)),
         pad + 'have hq := mul_le_mul (show et ≤ %s by linarith) (show al ≤ %s by linarith) (by linarith) (by norm_num)' % (rl(u1), rl(a1))]
    if part_kind(a0, a1, u0, u1) == 'A':
        return L + [pad + 'exact hW (Or.inl (abs_le.2 ⟨by linarith, by linarith⟩))']
    return L + [pad + 'have h9 := mul_le_mul_of_nonneg_right (show (9 : ℝ) / 16 ≤ et by linarith) ha0.le',
                pad + 'have h34 := mul_le_mul_of_nonneg_right (show et ≤ (3 : ℝ) / 4 by linarith) ha0.le',
                pad + 'rcases le_or_gt (1 - al - et * al) (11 / 32) with hw | hw',
                pad + '· exact hW (Or.inl (abs_le.2 ⟨by linarith, hw⟩))',
                pad + '· exact hW (Or.inr ⟨hw.le, by linarith, by linarith, by linarith⟩)']


def under(L, pad, subs):
    """the two cases of a split as bullets below the line L"""
    for S in subs:
        L.append(pad + '· ' + S[0][len(pad) + 2:])
        L += S[1:]
    return L


def w1_refute(b, pad, cnt):
    def rec(ps, pad):
        if len(ps) == 1:
            return w1_part_lines(b[2], b[3], ps[0][0], ps[0][1], pad)
        cnt[0] += 1
        h = 'hx%d' % cnt[0]
        return under([pad + 'rcases le_or_gt et %s with %s | %s' % (rl(ps[0][1]), h, h)], pad, [rec(sub, pad + '  ') for sub in ([ps[0]], ps[1:])])
    return [pad + 'exfalso'] + rec(eta_parts(b[4], b[5]), pad)


def far_refute(b, pad):
    s0, a0, e0 = b[0], b[2], b[4]
    return [pad + 'exfalso',
            pad + 'have hp := mul_le_mul (show %s ≤ et by linarith) (show %s ≤ al by linarith) (by norm_num) (by linarith)' % (rl(e0), rl(a0)),
            pad + 'have hs3 := pow_le_pow_left₀ (show (0 : ℝ) ≤ %s by norm_num) (show %s ≤ s by linarith) 3' % (rl(s0), rl(s0)),
            pad + 'have h3 := mul_le_mul hp hs3 (by norm_num) (mul_nonneg he0.le ha0.le)', pad + 'norm_num at h3', pad + 'linarith']


def above(boxes, holes):
    """the files P1DefsV1, P1S<..> and P1TopV1 as a dict name -> text"""
    number = {b: i for i, b in boxes.items()}
    holes = set(holes)
    F, stats, used = {}, {'box': 0, 'w1': 0, 'drop': 0, 'hole': 0}, set()

    def node(b, pad, chunks, cnt, hs):
        if inside_w1env(b):
            stats['w1'] += 1
            return w1_refute(b, pad, cnt)
        if b[4] * b[2] * b[0] ** 3 > Fr(1, 362):
            stats['drop'] += 1
            return far_refute(b, pad)
        if b in number:
            i = number[b]
            used.add(i)
            chunks.add((i - 1) // 8)
            stats['box'] += 1
            return [pad + 'exact EP1G1.PieceB.P1C%04d.box_%05d s al et (by linarith) (by linarith) (by linarith) (by linarith) '
                    '(by linarith) (by linarith) hs0 ha0 he0' % ((i - 1) // 8, i)]
        if b in holes:
            hs.add(1)
            stats['hole'] += 1
            return [pad + 'exact LIGHTC1.census_ww2_hole s al et hs0 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)']
        ax, mid, lo, hi = halves(b)
        cnt[0] += 1
        h = 'h%d' % cnt[0]
        L = [pad + 'rcases le_or_gt %s %s with %s | %s' % (['s', 'al', 'et'][ax], rl(mid), h, h)]
        return under(L, pad, [node(sub, pad + '  ', chunks, cnt, hs) for sub in (lo, hi)])
    F['PieceB1.P1DefsV1'] = '\n'.join(['import Mathlib.Data.Real.Basic', '', 'set_option autoImplicit false', '',
        '/-! # PieceB1.P1DefsV1 (pieceB1, 2026-12-22): W1env in the old chart: `FarPoleE1.CovII.w1Env p K ε` with',
        '`p K = 1 - al - et al`, `ε = et al` (so `1 - ε - p K = al`), `al = ρ0/ρ1`, `et = 1/ρ0`. -/', '', 'namespace EP1G1.PieceB', '',
        '/-- W1env in the old chart -/', 'def W1C (al et : ℝ) : Prop :=', '  |1 - al - et * al| ≤ 11 / 32 ∨',
        '    (11 / 32 ≤ 1 - al - et * al ∧ 1 - al - et * al ≤ 13 / 32 ∧ 9 * al ≤ 16 * (et * al) ∧ 4 * (et * al) ≤ 3 * al)', '', 'end EP1G1.PieceB']) + '\n'
    slices = []
    for i in range(2):
        s0, s1 = SMAX * i / 2, SMAX * (i + 1) / 2
        for j in range(16):
            a0, a1 = Fr(j, 16), Fr(j + 1, 16)
            for g in range(4):
                ks = [4 + 3 * g + t for t in range(3)]
                e0, e1 = Fr(ks[0], 16), Fr(ks[-1] + 1, 16)
                chunks, hs, cnt = set(), set(), [1]
                cells = [(s0, s1, a0, a1, Fr(k, 16), Fr(k + 1, 16)) for k in ks]
                pad = '  '
                body = under([pad + 'rcases le_or_gt et %s with hc1 | hc1' % rl(Fr(ks[1], 16))], pad, [node(cells[0], pad + '  ', chunks, cnt, hs)])
                body.append(pad + '· rcases le_or_gt et %s with hc2 | hc2' % rl(Fr(ks[2], 16)))
                for c in (cells[1], cells[2]):
                    S = node(c, pad + '    ', chunks, cnt, hs)
                    body.append(pad + '  · ' + S[0][len(pad) + 4:])
                    body += S[1:]
                name = 'P1S%d%02d%d' % (i, j, g)
                mod = 'EP1G1.PieceB.%s' % name
                T = ['import PieceB1.P1DefsV1'] + ['import PieceB1.P1C%04d' % k for k in sorted(chunks)] + (['import LIGHTC1.SpotsV2'] if hs else [])
                if not chunks and not hs:
                    T += ['import P1CN.B4.Cert', 'import RegMhR1.CertMixLightV1']
                T += ['', 'set_option autoImplicit false', 'set_option maxHeartbeats 16000000', 'set_option maxRecDepth 100000', '',
                      '/-! # PieceB1.%s (pieceB1 pb_top13_v1): part-1 slice s in [%s, %s], alpha in [%s, %s], eta in [%s, %s]. -/' %
                      (name, s0, s1, a0, a1, e0, e1), '', 'namespace %s' % mod, '', 'open RegMhR1.Mix P1CN.B4 EP1G1.PieceB', '',
                      'theorem slice (s al et : ℝ) (hs0 : 0 < s) (hsl : %s ≤ s) (hsh : s ≤ %s) (hal : %s ≤ al) (hah : al ≤ %s)' % (rl(s0), rl(s1), rl(a0), rl(a1)),
                      '    (hel : %s ≤ et) (heh : et ≤ %s) (ha0 : 0 < al) (h362 : et * al * s ^ 3 ≤ 1 / 362) (hW : ¬ W1C al et) :' % (rl(e0), rl(e1)),
                      '    CensusAllM (ofR ![s ^ 3, al * s ^ 3, et * al * s ^ 3]) := by', '  have he0 : 0 < et := by linarith']
                F['PieceB1.' + name] = '\n'.join(T + body + ['', 'end %s' % mod, '', '#print axioms %s.slice' % mod]) + '\n'
                slices.append(name)
    assert used == set(boxes), 'the tree does not meet every box'
    T = ['import PieceB1.%s' % n for n in slices]
    T += ['', 'set_option autoImplicit false', 'set_option maxHeartbeats 16000000', 'set_option maxRecDepth 100000', '',
          '/-! # PieceB1.P1TopV1 (pieceB1 pb_top13_v1): the full leading census on piece-(b) PART 1 (outside W1env), old chart',
          '`s = c^(1/3)`, `al = ρ0/ρ1`, `et = 1/ρ0`, masses heavy-first `(s³, al s³, et al s³)` (= `revR ρ`): %d box certificates' % stats['box'],
          '(1+3 certificates, 5 classes each), %d W1env refutations, %d ρ2 < 362 refutations, %d WW2-hole leaves (LIGHTC1). -/' % (stats['w1'], stats['drop'], stats['hole']),
          '', 'namespace EP1G1.PieceB.P1Top', '', 'open RegMhR1.Mix P1CN.B4 EP1G1.PieceB', '',
          'theorem chart (s al et : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 21 / 64) (ha0 : 0 < al) (ha1 : al ≤ 1) (he1 : 1 / 4 ≤ et)',
          '    (he2 : et ≤ 1) (h362 : et * al * s ^ 3 ≤ 1 / 362) (hW : ¬ W1C al et) :', '    CensusAllM (ofR ![s ^ 3, al * s ^ 3, et * al * s ^ 3]) := by']
    cnt = [0]

    def halve(var, tag, lo, hi, at, leaf, pad):
        if hi - lo == 1:
            return leaf(lo, pad)
        m = (lo + hi) // 2
        cnt[0] += 1
        h = '%s%d' % (tag, cnt[0])
        return under([pad + 'rcases le_or_gt %s %s with %s | %s' % (var, rl(at(m)), h, h)], pad, [halve(var, tag, a, b, at, leaf, pad + '  ') for (a, b) in ((lo, m), (m, hi))])
    T.append('  rcases le_or_gt s %s with ts | ts' % rl(SMAX / 2))
    for i in range(2):
        def last(j, g, pad):
            return [pad + 'exact EP1G1.PieceB.P1S%d%02d%d.slice s al et hs0 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) ha0 h362 hW' % (i, j, g)]
        S = halve('al', 'ta', 0, 16, lambda m: Fr(m, 16), lambda j, pad: halve('et', 'te', 0, 4, lambda m: Fr(4 + 3 * m, 16), lambda g, p2: last(j, g, p2), pad), '    ')
        T.append('  · ' + S[0][4:])
        T += S[1:]
    F['PieceB1.P1TopV1'] = '\n'.join(T + ['', 'end EP1G1.PieceB.P1Top', '', '#print axioms EP1G1.PieceB.P1Top.chart']) + '\n'
    return F
