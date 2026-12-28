"""Part 2: the Lean files of the boxes in the chart (q, w, p): masses (c, alpha c, eps c) with c = (q w^2)^3, alpha = 1 - (w^3 + p^3)/2, eps = (p^3 - w^3)/2.
Three sets of boxes: main (PieceB1.D2, P2..), corner (D2C, P2C..) and edge (D2L, P2L..).
  class_text   PieceB1.D2.W<number>_<class>   the certificate of one box: six families of zeros, each zero with its own ball
  above        chunks of 8 boxes (P2C..), slices (P2S.., P2SB..) and the last file (P2T_<class>) of one class, out of its tree in data/
The sets were written one after the other, so they differ in small things; SETS says how. The head comment of a file names the first maker and
the first program. Lean stores it, so it stays word for word."""
import re
from fractions import Fraction as F
import mpmath as mp
import families_first as ff
import families_second as fs
import w_chart as wc

cm, SC = wc.cm, wc.SC
CL = ff.CL
CAP = dict(ff.MC)                      # a common bound for each class, used for the corner only
NOCAP = {k: 10 ** 9 for k in CAP}      # everywhere else every box has its own bound Mn
CORNER_W = (F(-41, 64), F(-39, 64), F(5, 8), F(21, 32))
ROOTS = {'main': [(F(i, 8), F(i + 1, 8), F(j - 3, 4), F(j - 2, 4), F(5 + k, 8), F(6 + k, 8)) for i in range(2) for j in range(6) for k in range(3)],
         'corner': [(F(i, 8), F(i + 1, 8)) + CORNER_W for i in range(2)],
         'edge': [q + CORNER_W for q in ((F(1, 4), F(3, 8)), (F(3, 8), F(1, 2)), (F(1, 2), F(19, 32)))]}
FOLDER = {'main': 'D2', 'corner': 'D2C', 'edge': 'D2L'}
PREFIX = {'main': 'P2', 'corner': 'P2C', 'edge': 'P2L'}


def way(st, cn):
    """how a set was written. lib: which of the two programs finds the zeros; caps: common bounds; divisors: tried for the lower bound of the last family;
    leaf: how a box is called in the tree ('all', 'one' or 'term'); hole: the second hole is a hypothesis, large subtrees become files of their own"""
    if st == 'corner':
        return dict(lib=ff, caps=True, divisors=('4',), leaf='all', hole=False)
    if st == 'edge':
        return dict(lib=ff, caps=False, divisors=('1.15', '1.3', '1.6', '2', '4') if cn == '1w' else ('4',), leaf='all', hole=False)
    return dict(lib=fs if cn == 'w1' else ff, caps=False, divisors=('1.15', '1.3', '1.6', '2', '4'), leaf='one' if cn == '11' else 'term', hole=cn == 'w1')


def rl(x):
    x = F(x)
    return '(%d : ℝ)' % x.numerator if x.denominator == 1 else '((%d : ℝ) / %d)' % (x.numerator, x.denominator)


def nd(x):
    x = F(x)
    return '%d %d' % (x.numerator, x.denominator)


def space(st, idx, cn):
    return 'EP1G1.PieceB.%s.W%05d_%s' % (FOLDER[st], idx, cn)


# ---- the certificate of one box


def last_family(cn, rng, divisors):
    """the three zeros of the family with the opposite sign, and the largest lower bound that all three balls pass"""
    A_ce, B_ce, A, B, _ = ff.coefs(cn)
    pc, h = wc.fam_box(rng)
    env = wc.envp_of(pc)
    qc, wcc, ac = env[0], env[1], env[2]
    sig = -1
    epc = sig * (wcc ** 3 - 1 + ac)
    eqs, sols = wc.FRs(sig, A_ce, B_ce), []
    for j in range(3):
        Y1 = mp.expjpi(mp.mpf(2) * j / 3)
        u = [Y1 ** 2, Y1, -(1 + ac + sig * (B - A) * epc) / 2, sig * (A + ac * (1 - B) - sig * A * epc) / 2]
        for t in range(1, 17):
            e2 = dict(env)
            e2[0] = qc * t / 16
            u = wc.newtonCE(eqs, e2, u)
        sols.append(u)
    qp, w, al, W, ep, q2, k, Y0, Y1c, E2, E3, Y2, Y3 = wc.rp_parts(sig)
    sgn = [wc.sub(wc.nsqe(wc.sub(wc.mul(wc.TWO, Y1c), wc.mul(k, E))), wc.nsqe(wc.mul(k, E))) for E in (E2, E3)]
    m0 = min(abs(u[0]) for u in sols) ** 2
    for d in divisors:
        bR = int(mp.nint(SC * m0 / mp.mpf(d)))
        info = {'ok': True, 'msg': []}
        r = wc.family_records('Rm', eqs, wc.gRs(sig), pc, h, sols, [cm.lbCE(bR)] + sgn, info)
        if info['ok'] and r is not None and len(r) == 3:
            return pc, h, bR, r
    raise RuntimeError('last family: %s' % info['msg'])


def certificate(st, cn, b):
    wy = way(st, cn)
    lib = wy['lib']
    lib.MC = CAP if wy['caps'] else NOCAP
    ok, d = lib.build3v(cn, b)
    if not ok:
        raise RuntimeError('no certificate: %s' % d.get('msg'))
    q0, q1, w0, w1, p0, p1 = b
    if wy['caps']:
        Mn, d['Mn'] = CAP[cn], None
    else:
        t = F(d['KHm']) * d['ahi'] ** 4 / SC
        Mn = d['Mn'] = max(1, -((-t.numerator) // t.denominator))
    d['pcRm'], d['hRm'], d['bRm'], d['rRm'] = last_family(cn, [(q0, q1), (w0, w1), (d['alo'], d['ahi'])], wy['divisors'])
    if not (lib.ck(64 * SC, d['ehi'] * q1 ** 2 * d['wa'] ** 3, d['bRm']) and lib.ck(Mn * SC, q1 ** 2, d['bRm']) and d['bRm'] >= 0):
        raise RuntimeError('the last family is not separated')
    return d


def signs_lean(signs, pos):
    names = {'P13': 'hSgP13', 'M13': 'hSgM13', 'P12': 'hSgP12', 'M12': 'hSgM12', '23': 'hSg23'}
    return ['%s %s' % (names[s], 'true' if pos else 'false') for s in signs]


def class_text(st, idx, cn, b):
    """the file of one box and class, and the line that the files above need of it"""
    _, aa, bb, lA, lB, hab, sing = next(c for c in CL if c[0] == cn)
    d = certificate(st, cn, b)
    mod, fams = space(st, idx, cn), ['P', 'Rp', 'Hp', 'Hm', 'E', 'Rm']
    L = ['import EP1G1.MixRegIIBoxV3', '', 'set_option autoImplicit false', 'set_option maxRecDepth 100000', '',
         '/-! # PieceB1.%s.W%05d_%s (pieceB1 pb_wemit_v1): piece-(b) part-2 class certificate, class %s, master box q [%s, %s], w [%s, %s], p [%s, %s]. -/' %
         ((FOLDER[st], idx, cn, cn) + tuple(b)), '', 'namespace %s' % mod, '',
         'open HA1.GK L8B.F1.Iv P1CN.B4 P1CN.B4.Cert RegMhR1.Mix EP1G1.Mix1111 EP1G1.WChart EP1G1.ChartFam EP1G1.MixRegI', '']
    for nm in fams:
        L += ['noncomputable def pc%s : List Int := %s' % (nm, cm.lean_li(d['pc' + nm])), 'noncomputable def h%s : List Int := %s' % (nm, cm.lean_li(d['h' + nm]))]
    L += ['noncomputable def %s : Int := %d' % (k, d[k]) for k in ['bP', 'bRp', 'KHp', 'bHp', 'KE', 'KHm', 'bHm', 'bRm']] + ['']
    for nm in fams:
        L += ['noncomputable def recs%s : List Rec := [' % nm, ',\n'.join(cm.lean_rec(D) for D, _, _ in d['r' + nm]), '  ]', '']
    exH = ''.join(', ' + x for x in signs_lean(d['signs'], True))
    exE = ''.join(', ' + {'M13': 'eSgM13', 'P12': 'eSgP12', 'P23': 'eSgP23'}[k] for k in d['esigns'])
    ab = '%s %s' % (lA, lB)
    for nm, sys_, kill, ex in (('P', 'FR ' + ab, 'gRCE', 'lbCE bP, rpSg'), ('Rp', 'FRs true ' + ab, '(gRs true)', 'lbCE bRp, rSg12, rSg13 true'),
                               ('Hp', 'FHs true ' + ab, '(gHs true)', 'hUb KHp, hLb bHp' + exH), ('Hm', 'FHs false ' + ab, '(gHs false)', 'hUb KHm, hLb bHm, hSg23 false, hSgM12 false, hSgM13 false'),
                               ('E', 'FE ' + ab, 'gECE', 'ubCE KE' + exE), ('Rm', 'FRs false ' + ab, '(gRs false)', 'lbCE bRm, rSg12, rSg13 false')):
        L += ['theorem ok%s : recs%s.all (recOKG (%s) %s [%s] pc%s h%s) = true := by decide +kernel' % (nm, nm, sys_, kill, ex, nm, nm),
              'theorem pr%s : pairsOKG (%s) pc%s h%s recs%s = true := by decide +kernel' % (nm, sys_, nm, nm, nm),
              'theorem g%s : allGM recs%s = true := by decide +kernel' % (nm, nm)]
    L += ['', 'end %s' % mod, '', '#print axioms %s.okP' % mod, '#print axioms %s.okRm' % mod]
    c = d['choice']
    line = [d['mode'], ','.join(d['signs']) or '-', str(d['x6']) if d['x6'] is not None else '-', ','.join(d['esigns']) or '-', c['EH'], c['ERp'], c['EM'], '-' if d['Mn'] is None else str(d['Mn'])]
    return '\n'.join(L) + '\n', line


# ---- the files above the boxes


def mode_proof(meta, M):
    if meta['mode'] == 'S13':
        return '(Or.inl (by simp))'
    if meta['mode'] == 'S12':
        return '(Or.inr (Or.inl (by simp)))'
    return '(Or.inr (Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num, by simp only [%s.KHp, SC]; decide⟩))' % M


def exE_lean(meta):
    return '[%s]' % ', '.join({'M13': 'eSgM13', 'P12': 'eSgP12', 'P23': 'eSgP23'}[k] for k in meta['esigns'])


def pf_EH(meta, M):
    c = meta['choice']['EH']
    if c == 'x0':
        return '(Or.inl (by simp only [%s.KE, %s.bHp]; decide))' % (M, M)
    if c == 'P13':
        return '(Or.inr (Or.inl ⟨by simp, by simp⟩))'
    if c == 'M12':
        return '(Or.inr (Or.inr (Or.inl ⟨by simp, by simp⟩)))'
    return '(Or.inr (Or.inr (Or.inr ⟨by simp, by simp⟩)))'


def pf_ERp(meta, M):
    c = meta['choice']['ERp']
    if c == 'x0':
        return '(Or.inl (by simp only [%s.KE, %s.bRp]; decide))' % (M, M)
    if c == 'P12':
        return '(Or.inr (Or.inl (by simp)))'
    return '(Or.inr (Or.inr (by simp)))'


def pf_EM(meta, M):
    if meta['choice']['EM'] == 'x0':
        return '(Or.inl (by simp only [%s.KE, %s.bHm]; decide))' % (M, M)
    return '(Or.inr (by simp))'


def box_lemma(st, idx, b, cn, aa, bb, lA, lB, hab, sing, meta):
    q0, q1, w0, w1, p0, p1 = b
    wa = max(abs(w0), abs(w1))
    alo, ahi = 1 - (w1 ** 3 + p1 ** 3) / 2, 1 - (w0 ** 3 + p0 ** 3) / 2
    ehi = (p1 ** 3 - w0 ** 3) / 2
    epl = max(F(0), (p0 ** 3 - w1 ** 3) / 2)
    qpU = min(q1, q1 * wa ** 2 / p0 ** 2)
    wm = w0 if w0 >= 0 else (-w1 if w1 <= 0 else F(0))
    sL = q0 * wm ** 2
    qpL = q0 * wm ** 2 / p1 ** 2
    hwm = '(Or.inr (Or.inl (by norm_num)))' if w0 >= 0 else ('(Or.inr (Or.inr (by norm_num)))' if w1 <= 0 else '(Or.inl (by norm_num))')
    shi = q1 * wa ** 2
    X = [q1 ** 2 * wa * ahi, ehi * shi ** 2, q1 ** 2 * ahi, ehi * q1 ** 2 * wa ** 3, ehi * wa ** 3 / alo, ehi * p1 ** 3 / alo]
    x12 = ehi * q1 ** 2 * wa ** 3
    xQ = q1 ** 2
    x6 = F(meta['x6']) if meta['x6'] else F(0)
    M = space(st, idx, cn)
    hepl = '(Or.inl (by norm_num))' if epl <= 0 else '(Or.inr (by norm_num))'
    hqpU = '(Or.inl (by norm_num))' if qpU < q1 else '(Or.inr (by norm_num))'
    exH = '[%s]' % ', '.join(signs_lean(meta['signs'], True))
    exM = '[hSg23 false, hSgM12 false, hSgM13 false]'
    hlen = 'Or.inr ⟨by decide, rfl, rfl⟩' if sing else 'Or.inl (by decide)'

    def ob(nm):
        return '(by unfold OB; simp only [%s.pc%s, %s.h%s] <;> norm_num [SC])' % (M, nm, M, nm)

    def s3(nm):
        return '⟨(by simp only [%s.pc%s] <;> rfl), (by simp only [%s.h%s] <;> rfl)⟩' % (M, nm, M, nm)
    mc_ = CAP[cn] if meta['Mn'] is None else meta['Mn']
    return ['theorem box_%05d_%s (q w p : ℝ) (hq : 0 < q) (hq0 : %s ≤ q) (hq1 : q ≤ %s) (hw0 : %s ≤ w) (hw1 : w ≤ %s) (hwne : w ≠ 0)' %
            (idx, cn, rl(q0), rl(q1), rl(w0), rl(w1)),
            '    (hp0 : %s ≤ p) (hp1 : p ≤ %s) (hwp : |w| ≤ p) (hal : 0 < 1 - (w ^ 3 + p ^ 3) / 2) (hep : 0 < (p ^ 3 - w ^ 3) / 2) :' % (rl(p0), rl(p1)),
            '    ClassCensusAllM (ofR ![(q * w ^ 2) ^ 3, (1 - (w ^ 3 + p ^ 3) / 2) * (q * w ^ 2) ^ 3, (p ^ 3 - w ^ 3) / 2 * (q * w ^ 2) ^ 3]) (%s) (%s) :=' % (aa, bb),
            '  classCensusAll_wboxB (%s) (%s) %s %s %s' % (aa, bb, lA, lB, hab),
            '    %s.pcP %s.hP %s.recsP %s.bP %s.pcRp %s.hRp %s.recsRp %s.bRp %s.pcHm %s.hHm %s.recsHm %s.KHm %s.bHm %s' % ((M,) * 13 + (exM,)),
            '    %s.pcHp %s.hHp %s.recsHp %s.KHp %s.bHp %s %s.pcE %s.hE %s.recsE %s.KE %s' % ((M,) * 5 + (exH,) + (M,) * 4 + (exE_lean(meta),)),
            '    %s.pcRm %s.hRm %s.recsRm %s.bRm' % ((M,) * 4),
            '    %s.okP %s.prP %s.gP %s.okRp %s.prRp %s.gRp %s.okHm %s.prHm %s.gHm %s.okHp %s.prHp %s.gHp %s.okE %s.prE %s.gE' % ((M,) * 15),
            '    %s.okRm %s.prRm %s.gRm' % ((M,) * 3),
            '    (by simp) (by simp) (by simp) (by simp) %s %s %s %s %s %s' % (s3('P'), s3('Rp'), s3('Hm'), s3('Hp'), s3('E'), s3('Rm')),
            '    %s %s %s %s %s %s %s %s %s %s %s %s %s %s %s' % (rl(q0), rl(q1), rl(w0), rl(w1), rl(p0), rl(p1), rl(wa), rl(alo), rl(ahi), rl(ehi), rl(epl), rl(qpU), rl(wm), rl(sL), rl(qpL)),
            '    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) %s (by norm_num) %s' % (hepl, hqpU),
            '    %s (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)' % hwm,
            '    %s %s %s %s %s %s %s %s %s %s %s %s %s %s %s %s %s %s' % (ob('P'), ob('P'), ob('P'), ob('Rp'), ob('Rp'), ob('Rp'), ob('Hm'), ob('Hm'), ob('Hm'),
                                                                     ob('Hp'), ob('Hp'), ob('Hp'), ob('E'), ob('E'), ob('E'), ob('Rm'), ob('Rm'), ob('Rm')),
            '    %s %s %s %s %s %s %s %s %d 1 %s %s' % (nd(X[0]), nd(X[1]), nd(X[2]), nd(X[3]), nd(X[4]), nd(X[5]),
                                                     nd(x6) if meta['mode'] == 'X0' else '0 1', nd(ahi), mc_, nd(x12), nd(xQ)),
            '    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)',
            '    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)',
            '    (by simp only [%s.KHp, %s.bP]; decide) (by simp only [%s.KE, %s.bP]; decide)' % (M, M, M, M),
            '    (by simp only [%s.KHp, %s.bRp]; decide) %s' % (M, M, pf_ERp(meta, M)),
            '    %s %s' % (pf_EM(meta, M), pf_EH(meta, M)),
            '    %s' % mode_proof(meta, M),
            '    (by norm_num) (by norm_num) (by norm_num) (by simp only [%s.KHm, SC]; decide) (by simp only [%s.KHm]; decide)' % (M, M),
            '    (by simp only [%s.bP]; decide) (by simp only [%s.bRp]; decide) (by simp only [%s.bHm]; decide) (by simp only [%s.bHp]; decide)' % (M, M, M, M),
            '    (by simp only [%s.KE, SC]; decide)' % M,
            '    (by norm_num) (by norm_num) (by simp only [%s.bRm, SC]; decide)' % M,
            '    (by norm_num) (by norm_num) (by simp only [%s.bRm, SC]; decide) (by simp only [%s.bRm]; decide)' % (M, M),
            '    (%s)' % hlen,
            '    q w p hq hq0 hq1 hw0 hw1 hwne hp0 hp1 hwp hal hep', '']


def drop_lines(why, b, pad):
    q0, q1, w0, w1, p0, p1 = b
    epl = max(F(0), (p0 ** 3 - w1 ** 3) / 2)
    cub = [pad + 'have hc1 := EP1G1.WChart.cube_le p %s (by linarith)' % rl(p1),
           pad + 'have hc0 := EP1G1.WChart.cube_le %s p (by linarith)' % rl(p0),
           pad + 'have hd1 := EP1G1.WChart.cube_le w %s (by linarith)' % rl(w1),
           pad + 'have hd0 := EP1G1.WChart.cube_le %s w (by linarith)' % rl(w0), pad + 'norm_num at hc1 hc0 hd1 hd0']
    L = [pad + 'exfalso']
    if why in ('eta>1', 'qempty'):
        return L + [pad + 'linarith']
    if why == 'eta<1/4':
        return L + cub + [pad + 'linarith']
    if why == 'al>1':
        return L + cub + [pad + 'have hw := abs_le.1 hwp', pad + 'have he := EP1G1.WChart.cube_le (-p) w hw.1',
                          pad + 'have he2 : (-p) ^ 3 = -(p ^ 3) := by ring', pad + 'linarith']
    if why == 'w>p':
        return L + [pad + 'have hw := abs_le.1 hwp', pad + 'linarith']
    if why in ('W>13/32', 'ear'):
        return L + cub + [pad + 'rcases henv with h2 | ⟨h2, h3, h4, h5⟩', pad + '· have h6 := (abs_le.1 h2).2; linarith', pad + '· linarith']
    if why == 'W<-11/32':
        return L + cub + [pad + 'rcases henv with h2 | ⟨h2, h3, h4, h5⟩', pad + '· have h6 := (abs_le.1 h2).1; linarith', pad + '· linarith']
    if why == 'hole2':
        return L + cub + [pad + 'apply hnh2', pad + 'unfold EP1G1.PieceB.HoleC2', pad + 'exact ⟨by linarith, by linarith, by linarith, by linarith⟩']
    if why == 'hole':
        return L + cub + [pad + 'exact hnh ⟨by linarith, by linarith, by linarith, by linarith⟩']
    if why == 'lowstrip':
        wmin = w0 if w0 >= 0 else -w1
        assert wmin > 0
        if w0 >= 0:
            hw2 = [pad + 'have hw2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ %s) (show %s ≤ w by linarith) 2' % (rl(wmin), rl(wmin))]
        else:
            hw2 = [pad + 'have hw2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ %s) (show %s ≤ -w by linarith) 2' % (rl(wmin), rl(wmin)),
                   pad + 'rw [neg_sq] at hw2']
        return L + cub + hw2 + [
            pad + 'have h1 : %s * %s ^ 2 ≤ q * w ^ 2 := mul_le_mul (by linarith) hw2 (by norm_num) (by linarith)' % (rl(q0), rl(wmin)),
            pad + 'have h2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ %s * %s ^ 2) h1 3' % (rl(q0), rl(wmin)),
            pad + 'have h4 : %s ≤ (p ^ 3 - w ^ 3) / 2 := by linarith' % rl(epl),
            pad + 'have h5 := mul_le_mul h2 h4 (by norm_num) (pow_nonneg (mul_nonneg (by linarith) (sq_nonneg w)) 3)',
            pad + 'have h6 : (1 : ℝ) / 362 < (%s * %s ^ 2) ^ 3 * %s := by norm_num' % (rl(q0), rl(wmin), rl(epl)),
            pad + 'linarith']
    raise ValueError(why)


CHART_HYPS = ('(q w p : ℝ) (hq : 0 < q) (hqU : q ≤ 1 / 4) (hwL : -3 / 4 ≤ w) (hwU : w ≤ 3 / 4) (hwne : w ≠ 0) (hpL : 5 / 8 ≤ p) (hpU : p ≤ 1) '
              '(hwp : |w| ≤ p) (hal : 0 < 1 - (w ^ 3 + p ^ 3) / 2) (hep : 0 < (p ^ 3 - w ^ 3) / 2) (h52 : 2 ≤ 5 * p ^ 3 - 3 * w ^ 3) '
              '(henv : |w ^ 3| ≤ 11 / 32 ∨ (11 / 32 ≤ w ^ 3 ∧ w ^ 3 ≤ 13 / 32 ∧ 9 * (1 - (w ^ 3 + p ^ 3) / 2) ≤ 16 * ((p ^ 3 - w ^ 3) / 2) ∧ '
              '4 * ((p ^ 3 - w ^ 3) / 2) ≤ 3 * (1 - (w ^ 3 + p ^ 3) / 2))) '
              '(hnh : ¬ (3 / 8 ≤ 1 - (w ^ 3 + p ^ 3) / 2 ∧ 1 - (w ^ 3 + p ^ 3) / 2 ≤ 7 / 16 ∧ 39 * (1 - (w ^ 3 + p ^ 3) / 2) ≤ 64 * ((p ^ 3 - w ^ 3) / 2) ∧ '
              '32 * ((p ^ 3 - w ^ 3) / 2) ≤ 21 * (1 - (w ^ 3 + p ^ 3) / 2))) (hls : (q * w ^ 2) ^ 3 * ((p ^ 3 - w ^ 3) / 2) ≤ 1 / 362)')
CONCL = 'ClassCensusAllM (ofR ![(q * w ^ 2) ^ 3, (1 - (w ^ 3 + p ^ 3) / 2) * (q * w ^ 2) ^ 3, (p ^ 3 - w ^ 3) / 2 * (q * w ^ 2) ^ 3]) (%s) (%s)'
HNH2 = ' (hnh2 : ¬ EP1G1.PieceB.HoleC2 (1 - (w ^ 3 + p ^ 3) / 2) ((p ^ 3 - w ^ 3) / 2))'
IN_CORNER = [('(hwL : -3 / 4 ≤ w) (hwU : w ≤ 3 / 4)', '(hwL : -41 / 64 ≤ w) (hwU : w ≤ -39 / 64)'), ('(hpL : 5 / 8 ≤ p) (hpU : p ≤ 1)', '(hpL : 5 / 8 ≤ p) (hpU : p ≤ 21 / 32)')]


def hypotheses(st, hole):
    h, a = CHART_HYPS, 'q w p hq hqU hwL hwU hwne hpL hpU hwp hal hep h52 henv hnh hls'
    for x, y in ([] if st == 'main' else IN_CORNER) + ([('(hq : 0 < q) (hqU : q ≤ 1 / 4)', '(hq : 0 < q) (hqL : 1 / 4 ≤ q) (hqU : q ≤ 19 / 32)')] if st == 'edge' else []):
        assert x in h
        h = h.replace(x, y)
    if st == 'edge':
        a = a.replace('hq hqU', 'hq hqL hqU')
    return h + (HNH2 if hole else ''), a + (' hnh2' if hole else '')


def read_tree(lines):
    """path -> (number, box, reason or None, result line of the certificate or None)"""
    leaf = {}
    for l in lines:
        if l.startswith('#'):
            continue
        r = l.rstrip('\n').split('\t')
        m = None
        if r[8] == '-':
            m = {'mode': r[9], 'signs': [] if r[10] == '-' else r[10].split(','), 'x6': '' if r[11] == '-' else r[11], 'esigns': [] if r[12] == '-' else r[12].split(','),
                 'choice': {'EH': r[13], 'ERp': r[14], 'EM': r[15]}, 'Mn': None if r[16] == '-' else int(r[16])}
        leaf[r[0]] = (int(r[1]), tuple(F(x) for x in r[2:8]), None if r[8] == '-' else r[8], m)
    return leaf


OPEN = 'open P1CN.B4 RegMhR1.Mix EP1G1.Gen EP1G1.MixRegI EP1G1.PieceB'
OPTIONS = ['', 'set_option autoImplicit false', 'set_option maxHeartbeats 16000000']
SMALL, FULL = 400, 1200                # a subtree with at most SMALL leaves below a larger one becomes a lemma of its own; at most FULL leaves a file


def above(st, cn, leaf):
    """all files of one set and class above the certificates, as a dict name -> text"""
    _, aa, bb, lA, lB, hab, sing = next(c for c in CL if c[0] == cn)
    wy, TP, roots, var, out = way(st, cn), PREFIX[st], ROOTS[st], ['q', 'w', 'p'], {}
    hyps, args = hypotheses(st, wy['hole'])
    concl = '    ' + (CONCL % (aa, bb)) + ' := by'
    axis = {}
    for path in leaf:
        m = re.match(r'g[0-9]+', path)
        for l in range(len(path) - m.end()):
            pre = path[:m.end() + l]
            assert pre not in leaf and axis.setdefault(pre, path[m.end() + l].lower()) == path[m.end() + l].lower(), path
    boxes = sorted((v[0], v[1], v[3]) for v in leaf.values() if v[2] is None)
    chunk_of = {}
    for k in range(0, len(boxes), 8):
        ch, k = boxes[k:k + 8], k // 8
        mod = '%sC%03d_%s' % (TP, k, cn)
        T = ['import PieceB1.WBoxBV2'] + ['import PieceB1.%s.W%05d_%s' % (FOLDER[st], i, cn) for i, _, _ in ch] + OPTIONS
        T += ['', 'namespace EP1G1.PieceB.%s' % mod, '', 'open HA1.GK L8B.F1.Iv P1CN.B4 P1CN.B4.Cert RegMhR1.Mix EP1G1.Gen EP1G1.Mix1111 EP1G1.WChart EP1G1.MixRegI EP1G1.PieceB', '']
        for i, b, m in ch:
            chunk_of[i] = k
            T += box_lemma(st, i, b, cn, aa, bb, lA, lB, hab, sing, m)
        T += ['end EP1G1.PieceB.%s' % mod, ''] + ['#print axioms EP1G1.PieceB.%s.box_%05d_%s' % (mod, i, cn) for i, _, _ in ch]
        out['PieceB1.' + mod] = '\n'.join(T) + '\n'
    sizes, subs, fresh, nodes = {}, [], [False], [0]

    def size(path):
        if path in leaf:
            return 1
        if path not in sizes:
            sizes[path] = size(path + axis[path].upper()) + size(path + axis[path])
        return sizes[path]

    def bounds(box):
        return ' '.join('(hb%d : %s ≤ %s) (hb%d : %s ≤ %s)' % (2 * t, rl(box[2 * t]), var[t], 2 * t + 1, var[t], rl(box[2 * t + 1])) for t in range(3))

    def call_lemma(path, box, pad, bnd):
        if not subs or fresh[0] or subs[-1][0] + size(path) > FULL:
            subs.append([0, set(), []])
            fresh[0] = False
        sm, no = subs[-1], len(subs) - 1
        sm[0] += size(path)
        nodes[0] += 1
        body = node(path, box, '  ', sm[1], [0], None, (), size(path))
        sm[2] += ['theorem node_%d %s %s :' % (nodes[0], hyps, bounds(box)), concl] + body + ['']
        return [pad + 'exact EP1G1.PieceB.%sSB%03d_%s.node_%d %s %s' % (TP, no, cn, nodes[0], args, ' '.join(x for p in bnd for x in p))]

    def node(path, box, pad, used, cnt, bnd=None, onpath=(), parent=0):
        form = wy['leaf']
        bnd = bnd or [('hb0', 'hb1'), ('hb2', 'hb3'), ('hb4', 'hb5')]
        if wy['hole'] and path not in leaf and parent > SMALL >= size(path):
            return call_lemma(path, box, pad, bnd)
        if path in leaf:
            i, b, why, _ = leaf[path]
            assert tuple(box) == b, path
            pf = [{'all': '(by linarith)', 'one': '(by linarith only [%s])' % x, 'term': x}[form] for p in bnd for x in p]
            if why is None:
                used.add(chunk_of[i])
                return [pad + 'exact EP1G1.PieceB.%sC%03d_%s.box_%05d_%s q w p hq %s %s %s %s hwne %s %s hwp hal hep' % ((TP, chunk_of[i], cn, i, cn) + tuple(pf))]
            L = []
            if form != 'all':
                pf = [x.strip('()') if form == 'one' else x for x in pf]
                for t in range(3):
                    L += [pad + 'have hB%d : %s ≤ %s := %s' % (2 * t, rl(b[2 * t]), var[t], pf[2 * t]), pad + 'have hB%d : %s ≤ %s := %s' % (2 * t + 1, var[t], rl(b[2 * t + 1]), pf[2 * t + 1])]
                if onpath:
                    L.append(pad + 'clear %s' % ' '.join(onpath))
            return L + drop_lines(why, b, pad)
        k = 'qwp'.index(axis[path])
        mid = (box[2 * k] + box[2 * k + 1]) / 2
        cnt[0] += 1
        h = 'hs%d' % cnt[0]
        L = [pad + 'rcases le_or_gt %s %s with %s | %s' % (var[k], rl(mid), h, h)]
        for up in (0, 1):
            b2, bn2 = list(box), list(bnd)
            b2[2 * k + 1 - up] = mid
            bn2[k] = ('(le_of_lt %s)' % h if form == 'term' else h, bnd[k][1]) if up else (bnd[k][0], h)
            S = node(path + ('qwp' if up else 'QWP')[k], tuple(b2), pad + '  ', used, cnt, bn2, onpath + (h,), size(path))
            L.append(pad + '· ' + S[0][len(pad) + 2:])
            L += S[1:]
        return L

    top = ['import PieceB1.HoleC2V1'] if wy['hole'] else []
    slices, cell_in = sorted({(r[0], r[2]) for r in roots}), {}
    for g, key in enumerate(slices):
        used, cells, first, fresh[0] = set(), [], len(subs), True
        mod = '%sS%02d_%s' % (TP, g, cn)
        for i, r in enumerate(roots):
            if (r[0], r[2]) == key:
                cell_in[i] = mod
                cells += ['theorem cell_%d %s %s :' % (i, hyps, bounds(r)), concl] + node('g%d' % i, r, '  ', used, [0]) + ['']
        T = ['import PieceB1.WBoxBV2'] + top + ['import PieceB1.%sSB%03d_%s' % (TP, n, cn) for n in range(first, len(subs))] + ['import PieceB1.%sC%03d_%s' % (TP, c, cn) for c in sorted(used)]
        T += OPTIONS + ['set_option maxRecDepth 100000', '', 'namespace EP1G1.PieceB.%s' % mod, '', OPEN, ''] + cells + ['end EP1G1.PieceB.%s' % mod, '']
        out['PieceB1.' + mod] = '\n'.join(T) + '\n'
    for n, (_, used, body) in enumerate(subs):
        mod = '%sSB%03d_%s' % (TP, n, cn)
        T = ['import PieceB1.WBoxBV2'] + top + ['import PieceB1.%sC%03d_%s' % (TP, c, cn) for c in sorted(used)]
        T += OPTIONS + ['set_option maxRecDepth 100000', '', 'namespace EP1G1.PieceB.%s' % mod, '', OPEN, ''] + body + ['end EP1G1.PieceB.%s' % mod, '']
        out['PieceB1.' + mod] = '\n'.join(T) + '\n'
    mod, cnt = '%sT_%s' % (TP, cn), [0]

    def find(t, sofar, pad):
        if t == 3:
            i = roots.index(tuple(sofar))
            return [pad + 'exact EP1G1.PieceB.%s.cell_%d %s (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)' % (cell_in[i], i, args)]

        def rec(vs, pad):
            if len(vs) == 2:
                return find(t + 1, sofar + vs, pad)
            m = len(vs) // 2
            cnt[0] += 1
            h = 'hd%d' % cnt[0]
            L = [pad + 'rcases le_or_gt %s %s with %s | %s' % (var[t], rl(vs[m]), h, h)]
            for sub in (vs[:m + 1], vs[m:]):
                S = rec(sub, pad + '  ')
                L.append(pad + '· ' + S[0][len(pad) + 2:])
                L += S[1:]
            return L
        return rec(sorted({r[2 * t] for r in roots} | {r[2 * t + 1] for r in roots}), pad)
    T = top + ['import PieceB1.%sS%02d_%s' % (TP, g, cn) for g in range(len(slices))] + OPTIONS + ['set_option maxRecDepth 100000', '',
         '/-! # PieceB1.P2T_%s (pieceB1 pb_wemit_v1): piece-(b) part-2 chart census, class %s (%d master boxes). -/' % (cn, cn, len(boxes)), '',
         'namespace EP1G1.PieceB.%s' % mod, '', OPEN, '', 'theorem chart %s :' % hyps, concl] + find(0, [], '  ')
    out['PieceB1.' + mod] = '\n'.join(T + ['', 'end EP1G1.PieceB.%s' % mod, '', '#print axioms EP1G1.PieceB.%s.chart' % mod]) + '\n'
    return out
