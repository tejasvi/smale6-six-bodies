"""texts.py : the two Lean files of a block of at most 60 certificates.
E1FLD.D<block> : the seven unknowns of every certificate as polynomials with rounded, packed coefficients, and the check of these digits
E1FLJ.T<block> : the tubes around these polynomials"""
SIGN = {'A': '.A', 'B': '.B', 'Cp': '(.C true)', 'Cm': '(.C false)', 'D2p': '(.D2 true)', 'D2m': '(.D2 false)', 'D1p': '(.D1 true)', 'D1m': '(.D1 false)'}
OPTIONS = ['set_option autoImplicit false', 'set_option linter.unusedVariables false', 'set_option maxHeartbeats 0', 'set_option maxRecDepth 1000000', '']
def whole(v): return str(v) if v >= 0 else '(%d)' % v
def head(s, writer): return [''] + OPTIONS + ['/-! %s (written by %s) -/' % (s, writer), '']
def cell(block): return block.rsplit('_', 1)[0]
def tube_file(block, writer, certs, get):
    """certs: list of (module, number);  get(module, number): the certificate as read by digits.certificates"""
    dn, nm = 'E1FLD.D' + block, 'E1FLJ.T' + block
    L = ['import E1FLT.DigEqV1', 'import MixTMKitLok192V1', 'import ' + dn] + head('# %s: tubes of certificates of the cell %s of the light chart, with digits and rows, from the checks of %s' % (nm, cell(block), dn), writer)
    L += ['namespace ' + nm, 'open E1FLC MixTM5 MixTMS MixTMKitsW192 KGC', '', 'noncomputable section', '']
    for m, c in certs:
        q = get(m, c); k, pc, h, K = q['kind'], q['pc'], q['h'], q['kits']; s, a = '%s_%s' % (m, c), 'GCPL.%s.%s' % (m, c)
        L += ['def pd_%s : KGS.PD := ⟨%s, unpY %s.P_%s⟩' % (s, ', '.join(whole(v) for w in zip(pc, h) for v in w), dn, s),
              'theorem tb_%s : LCJ.TubeT GCPC.prog%s GCPC.out%s %s_pc %s_h %s_B (TubZ %s pd_%s) :=' % (s, k, k, a, a, a, SIGN[k], s),
              '  E1FLT.tubeT_ofL %s_lok %s_lok (KC := %s) (KY := %s) rfl rfl rfl low9 %s rfl rfl %s (by norm_num) (by norm_num) (by norm_num) %s_rR %s_rI rfl rfl %s_nw.1 %s_nw.2 %s_B %s_ok %s.P_%s rfl %s.d_%s' % (tuple(K) + (SIGN[k], ' '.join(whole(v) for v in list(pc) + list(h))) + (a,) * 6 + (dn, s, dn, s))]
    return '\n'.join(L + ['', 'end', '', 'end ' + nm, ''] + ['#print axioms %s.tb_%s_%s' % (nm, m, c) for m, c in certs] + [''])
def digit_file(block, writer, certs, get, digits):
    """digits(module, number): seven triples (packed real part, packed imaginary part, radius)"""
    dn = 'E1FLD.D' + block
    L = ['import LTD.DigL'] + ['import ' + m for m in sorted({'GCPL.' + m for m, _ in certs})] + head('# %s: digits of certificates of the cell %s of the light chart and their check against the tubes (LTD.digL = KGC.digF); the digits are those of the kill modules E1FLK' % (dn, cell(block)), writer)
    L += ['namespace ' + dn, 'open MixTM5 MixTMC6 MixTMS MixTMKitsW192', '', 'noncomputable section', '']
    for m, c in certs:
        K = get(m, c)['kits']; s, a = '%s_%s' % (m, c), 'GCPL.%s.%s' % (m, c)
        L += ['def P_%s : List (ℕ × ℕ × ℕ) := [%s]' % (s, ', '.join('(0x%x, 0x%x, %d)' % y for y in digits(m, c))),
              'theorem d_%s : LTD.digL %s %s %s_nw.1 %s_rR %s_rI P_%s = true := by decide +kernel' % (s, K[0], K[2], a, a, a, s)]
    return '\n'.join(L + ['', 'end', '', 'end ' + dn, ''] + ['#print axioms %s.d_%s_%s' % (dn, m, c) for m, c in certs] + [''])
