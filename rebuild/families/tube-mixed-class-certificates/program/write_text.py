"""write_text.py MODULE OUT : writes the Lean text of one certificate EP1G1.WD.*, EP1G1.MixD.*, EP1G1.MRI.*, EP1G1.MRII3.* or EP1G1.MRII4.* to OUT/<its path>.lean.
The boxes stand in data/boxes.tsv.zst (family, number, classes, six rational bounds). For one box and one class of phases the roots of the families are found by Newton steps at
60 digits, every root gets one record with exact integers (scale 2^80), and the text states the tests that the kernel evaluates. All arithmetic is that of mpmath and of whole
numbers, so the same text comes out on every machine."""
import os, subprocess, sys
from fractions import Fraction as Fr
import mpmath as mp
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import chart_w as wc
cm, g1, SC = wc.cm, wc.g1, wc.SC
mp.mp.dps = 60
CL = [('11', '1', '1', 'cOne', 'cOne', 'hAB_11M', False), ('1w', '1', 'om', 'cOne', 'cOm', 'hAB_1wM', False),
      ('w1', 'om', '1', 'cOm', 'cOne', 'hAB_w1M', False), ('ww', 'om', 'om', 'cOm', 'cOm', 'hAB_wwM', False),
      ('ww2', 'om', 'om ^ 2', 'cOm', 'cOm2', 'hAB_ww2M', True)]
FAMS = [('P', 'R+'), ('Rm', 'Rm'), ('Rp', 'Rp'), ('Hm', 'Hm'), ('Hp', 'Hp'), ('E', 'E')]


def text_s(mod, cn, box, pR, hR, pH, hH, out, bnd):
    _, _, la, lb, _ = cm.CLASSES[cn]
    s0, s1, a0, a1, e0, e1 = box
    L = ['import EP1G1.CertMix1111DefsV1', '', 'set_option autoImplicit false', 'set_option maxRecDepth 100000', '',
         '/-! # %s (ep1Tube1 ep1_g1emit_v1): 1+1+1+1 class census certificate, class %s (scale 2^80). Box s in [%s, %s], alpha in [%s, %s], '
         'eta in [%s, %s]; R box (s, alpha, eps) pc = %s, h = %s; H / E box (c, alpha, eta) pc = %s, h = %s. -/' %
         (mod, cn, s0, s1, a0, a1, e0, e1, pR[:3], hR[:3], pH[:3], hH[:3]), '', 'namespace %s' % mod, '',
         'open RegMhR1.Mix EP1G1.Mix1111 P1CN.B4 P1CN.B4.Cert HA1.GK', '',
         'noncomputable def pcR : List Int := %s' % cm.lean_li(pR), 'noncomputable def hR : List Int := %s' % cm.lean_li(hR),
         'noncomputable def pcH : List Int := %s' % cm.lean_li(pH), 'noncomputable def hH : List Int := %s' % cm.lean_li(hH),
         'noncomputable def pcE : List Int := %s' % cm.lean_li(pH), 'noncomputable def hE : List Int := %s' % cm.lean_li(hH),
         'noncomputable def bR : Int := %d' % bnd['bR'], 'noncomputable def KH : Int := %d' % bnd['KH'],
         'noncomputable def bH : Int := %d' % bnd['bH'], 'noncomputable def KE : Int := %d' % bnd['KE'], '']
    for kind in ('R', 'H', 'E'):
        L += ['noncomputable def recs%s : List Rec := [' % kind, ',\n'.join(cm.lean_rec(D) for D, _ in out[kind]), '  ]', '']
    L += ['theorem ok : certOKMix1111 %s %s pcR hR recsR pcH hH recsH pcE hE recsE bR KH bH KE = true := by decide +kernel' % (la, lb),
          'theorem allR : allGM recsR = true := by decide +kernel', 'theorem allH : allGM recsH = true := by decide +kernel',
          'theorem allE : allGM recsE = true := by decide +kernel', '', 'end %s' % mod, '',
          '#print axioms %s.ok' % mod, '#print axioms %s.allR' % mod, '#print axioms %s.allH' % mod, '#print axioms %s.allE' % mod]
    return '\n'.join(L) + '\n'


def lean_checks(lA, lB, bnd):
    return {'P': ('(FR %s %s)' % (lA, lB), 'gRCE', '[lbCE bP, rpSg]'),
            'Rm': ('(FRs false %s %s)' % (lA, lB), '(gRs false)', '[lbCE bRm, rSg12, rSg13 false]'),
            'Rp': ('(FRs true %s %s)' % (lA, lB), '(gRs true)', '[lbCE bRp, rSg12, rSg13 true]'),
            'Hm': ('(FHs false %s %s)' % (lA, lB), '(gHs false)', '[hUb KHm, hLb bHm, hSg23 false]'),
            'Hp': ('(FHs true %s %s)' % (lA, lB), '(gHs true)', '[hUb KHp, hLb bHp, hSg23 true]'),
            'E': ('(FE %s %s)' % (lA, lB), 'gECE', '[ubCE KE]')}


def text_w(mod, cn, box, info, res):
    _, _, lA, lB, _ = cm.CLASSES[cn]
    L = ['import EP1G1.ChartFamV1', 'import EP1G1.WChartDefsV1', '', 'set_option autoImplicit false', 'set_option maxRecDepth 100000', '',
         '/-! # %s (ep1Tube1 ep1_wemit_v1): W-chart class census certificate, class %s, master box q [%s, %s], w [%s, %s], p [%s, %s]. -/' %
         ((mod, cn) + tuple(box)), '', 'namespace %s' % mod, '',
         'open HA1.GK L8B.F1.Iv P1CN.B4 P1CN.B4.Cert RegMhR1.Mix EP1G1.Mix1111 EP1G1.WChart EP1G1.ChartFam', '']
    bx = info['lean']['boxes']
    bd = info['lean']['bounds']
    for nm, key in FAMS:
        pc, h = bx[key]
        L += ['noncomputable def pc%s : List Int := %s' % (nm, cm.lean_li(pc)), 'noncomputable def h%s : List Int := %s' % (nm, cm.lean_li(h))]
    for k in ('bP', 'bRm', 'bRp', 'KHm', 'bHm', 'KHp', 'bHp', 'KE'):
        L.append('noncomputable def %s : Int := %d' % (k, bd[k]))
    L.append('')
    for nm, key in FAMS:
        recs = res[key][0]
        L += ['noncomputable def recs%s : List Rec := [' % nm, ',\n'.join(cm.lean_rec(D) for D, _, _ in recs), '  ]', '']
    chk = lean_checks(lA, lB, bd)
    for nm, key in FAMS:
        F, g, ex = chk[nm]
        L.append('theorem ok%s : recs%s.all (recOKG %s %s %s pc%s h%s) = true := by decide +kernel' % (nm, nm, F, g, ex, nm, nm))
        L.append('theorem pr%s : pairsOKG %s pc%s h%s recs%s = true := by decide +kernel' % (nm, F, nm, nm, nm))
        L.append('theorem g%s : allGM recs%s = true := by decide +kernel' % (nm, nm))
    L += ['', 'end %s' % mod, '']
    for nm, _ in FAMS:
        L.append('#print axioms %s.ok%s' % (mod, nm))
    return '\n'.join(L) + '\n'


def hSg13p_ce():
    qp, W, al, ep, s1, Tc, G0c, G1c, G2c, Z0, Z1, Z2, Z3, q6 = wc.hp_parts(1)
    aZ1 = wc.mul(al, Z1)
    return wc.sub(wc.nsqe(wc.add(aZ1, Z3)), wc.nsqe(wc.sub(aZ1, Z3)))


HSG13P = hSg13p_ce()


def build_one(cn, b):
    q0, q1, p0, p1, a0, a1 = b
    A_ce, B_ce, lA, lB, singular = cm.CLASSES[cn]
    s3 = mp.mpf(cm.S3C) / SC; A, B, dA, dB = cm.coef(cn, s3)
    epl = max(Fr(0), p0 ** 3 - 1 + a0)
    ehi = p1 ** 3 - 1 + a1
    if ehi <= 0: return False, {'msg': ['ehi<=0']}
    s1 = min(Fr(11, 64), q1 * p1 ** 2)
    et_lo, et_hi = epl / a1, ehi / a0
    pcP, hP = wc.fam_box([(Fr(0), s1), (a0, a1), (epl, ehi)])
    pcRp, hRp = wc.fam_box([(q0, q1), (p0, p1), (a0, a1)])
    pcHp, hHp = wc.fam_box([(q0, q1), (p0 ** 3, p1 ** 3), (a0, a1)])
    pcE, hE = wc.fam_box([(Fr(0), s1 ** 3), (a0, a1), (et_lo, et_hi)])
    info = {'ok': True, 'msg': []}
    # A6 (6)
    envP = wc.envp_of(pcP); F = g1.FR(A_ce, B_ce); solsP = []
    for s3_ in (1, -1):
        Wp_ = 1 + envP[1] + s3_ * envP[2]
        for j in range(3):
            uu = g1.cbrt_c(Wp_, j); solsP.append(wc.newtonCE(F, envP, [uu*uu, uu, uu, s3_*uu]))
    bP = int(mp.nint(SC * min(abs(X[0]) for X in solsP) ** 2 / 4))
    sgnP = wc.sub(wc.nsqe(wc.add(wc.yv(1), wc.yv(2))), wc.nsqe(wc.sub(wc.yv(1), wc.yv(2))))
    rP = wc.family_records('A6', F, g1.gRCE, pcP, hP, solsP, [cm.lbCE(bP), sgnP], info)
    if not info['ok']: return False, info
    # Rp (3)
    envRp = wc.envp_of(pcRp); qc, wc_, ac = envRp[0], envRp[1], envRp[2]; epc = wc_**3 - 1 + ac
    FRp = wc.FRs(1, A_ce, B_ce); solsRp = []
    for j in range(3):
        Y1 = mp.expjpi(mp.mpf(2) * j / 3)
        u = [Y1**2, Y1, -(1 + ac + (B - A)*epc)/2, (A + ac*(1 - B) - A*epc)/2]
        for t_ in range(1, 17):
            e2 = dict(envRp); e2[0] = qc * t_ / 16; u = wc.newtonCE(FRp, e2, u)
        solsRp.append(u)
    bRp = int(mp.nint(SC * min(abs(u[0]) for u in solsRp) ** 2 / 4))
    _, _, _, _, _, _, k_, _, Y1c, E2, E3, _, _ = wc.rp_parts(1)
    sgn12 = wc.sub(wc.nsqe(wc.sub(wc.mul(wc.TWO, Y1c), wc.mul(k_, E2))), wc.nsqe(wc.mul(k_, E2)))
    sgn13 = wc.sub(wc.nsqe(wc.add(wc.mul(wc.TWO, Y1c), wc.mul(k_, E3))), wc.nsqe(wc.mul(k_, E3)))
    rRp = wc.family_records('Rp', FRp, wc.gRs(1), pcRp, hRp, solsRp, [cm.lbCE(bRp), sgn12, sgn13], info)
    if not info['ok']: return False, info
    # Hp (1) with [hUb KHp, hLb bHp, HSG13P] and adaptive bHp = z0^2 / 32 (fallback / 128)
    envHp = wc.envp_of(pcHp); qc, Wc, ac = envHp[0], envHp[1], envHp[2]; e00 = ac - 1
    G2 = (A - B*ac - 1 - B*e00) / (2*ac); G1 = -G2
    T = (2*ac*ac*G1 + (A - B*ac + ac) - A*e00) / (2*ac*ac); G0 = -T*(A - B*ac)
    u = [T, G0, G1, G2]; FHp = wc.FHs(1, A_ce, B_ce)
    for t_ in range(1, 31):
        e2 = dict(envHp); e2[0] = qc * t_ / 30; e2[1] = Wc * t_ / 30; u = wc.newtonCE(FHp, e2, u)
    _, _, _, _, _, _, _, _, _, Z0, Z1, Z2, Z3, _ = wc.hp_parts(1)
    env = dict(envHp)
    for j in range(4): env[4 + j] = u[j]
    z0 = abs(wc.ceval(Z0, env))
    KHp = int(mp.nint(SC * 4 * (z0**2 + 1)))
    rHp, bHp = None, 0
    for div in (4, 32, 128):
        bHp = int(mp.nint(SC * z0**2 / div))
        iH = {'ok': True, 'msg': []}
        cand = wc.family_records('Hp', FHp, wc.gHs(1), pcHp, hHp, [u],
                                 [wc.sub(wc.cst(KHp, 0), wc.nsqe(Z0)), wc.sub(wc.nsqe(Z0), wc.cst(bHp, 0)), HSG13P], iH)
        if iH['ok']:
            rHp = cand; break
    if rHp is None:
        return False, {'msg': ['Hp fail']}
    # E (1, 0 for ww2)
    envE = wc.envp_of(pcE); kap = (A + B - 1)**2 - 4*A*B; solsE = []
    if abs(kap) > mp.mpf(10) ** -20:
        Y3 = kap / 2; Yt = [(1 - A - B)*Y3/2, (A - B - 1)*Y3/2, -(A - B + 1)*Y3/2, Y3]
        FE = g1.FE(A_ce, B_ce)
        for t_ in range(1, 25):
            e2 = dict(envE); e2[1] = envE[1]*t_/24; e2[2] = envE[2]*t_/24; Yt = wc.newtonCE(FE, e2, Yt)
        solsE = [Yt]
    KE = int(mp.nint(SC * 4 * ((max(abs(Y[0]) for Y in solsE) if solsE else 1)**2 + 1)))
    rE = wc.family_records('E', g1.FE(A_ce, B_ce), g1.gECE, pcE, hE, solsE, [cm.ubCE(KE)], info)
    if not info['ok']: return False, info
    X = [q1**2 * p1 * a1, ehi * s1**2, q1**2 * a1, ehi * q1**2 * p1**3, ehi * p1**3 / a0]
    def ck(K, x, b_): return K * x.numerator**4 <= x.denominator**4 * b_
    ok_s = (ck(KHp, X[0], bP) and ck(KE, X[1], bP) and ck(KHp, X[2], bRp) and ck(KE, X[3], bRp) and
            ck(KE, X[4], bHp) and min(bP, bRp, bHp) >= 0 and KE <= 64 * SC and
            len(rP) == 6 and len(rRp) == 3 and len(rHp) == 1 and len(rE) == (0 if singular else 1))
    if not ok_s: return False, {'msg': ['sep/KE64 fail']}
    return True, {'pcP': pcP, 'hP': hP, 'pcRp': pcRp, 'hRp': hRp, 'pcHp': pcHp, 'hHp': hHp, 'pcE': pcE, 'hE': hE,
                  'bP': bP, 'bRp': bRp, 'KHp': KHp, 'bHp': bHp, 'KE': KE, 'rP': rP, 'rRp': rRp, 'rHp': rHp, 'rE': rE,
                  's1': s1, 'epl': epl, 'ehi': ehi, 'X': X}


def text_region1(mod, cls, box):
    cn, aa, bb, lA, lB, hab, sing = next(c for c in CL if c[0] == cls)
    ok, d = build_one(cn, box)
    assert ok, (mod, d.get('msg'))
    L = ['import EP1G1.MixRegIBoxV1', '', 'set_option autoImplicit false', 'set_option maxRecDepth 100000', '',
         'namespace %s' % mod, '',
         'open HA1.GK L8B.F1.Iv P1CN.B4 P1CN.B4.Cert RegMhR1.Mix EP1G1.Mix1111 EP1G1.WChart EP1G1.ChartFam EP1G1.MixRegI', '']
    for nm in ('P', 'Rp', 'Hp', 'E'):
        L += ['noncomputable def pc%s : List Int := %s' % (nm, cm.lean_li(d['pc' + nm])),
              'noncomputable def h%s : List Int := %s' % (nm, cm.lean_li(d['h' + nm]))]
    for k in ('bP', 'bRp', 'KHp', 'bHp', 'KE'):
        L.append('noncomputable def %s : Int := %d' % (k, d[k]))
    L.append('')
    for nm in ('P', 'Rp', 'Hp', 'E'):
        L += ['noncomputable def recs%s : List Rec := [' % nm, ',\n'.join(cm.lean_rec(D) for D, _, _ in d['r' + nm]), '  ]', '']
    L += ['theorem okP : recsP.all (recOKG (FR %s %s) gRCE [lbCE bP, rpSg] pcP hP) = true := by decide +kernel' % (lA, lB),
          'theorem prP : pairsOKG (FR %s %s) pcP hP recsP = true := by decide +kernel' % (lA, lB),
          'theorem gP : allGM recsP = true := by decide +kernel',
          'theorem okRp : recsRp.all (recOKG (FRs true %s %s) (gRs true) [lbCE bRp, rSg12, rSg13 true] pcRp hRp) = true := by decide +kernel' % (lA, lB),
          'theorem prRp : pairsOKG (FRs true %s %s) pcRp hRp recsRp = true := by decide +kernel' % (lA, lB),
          'theorem gRp : allGM recsRp = true := by decide +kernel',
          'theorem okHp : recsHp.all (recOKG (FHs true %s %s) (gHs true) [hUb KHp, hLb bHp, hSg13p] pcHp hHp) = true := by decide +kernel' % (lA, lB),
          'theorem prHp : pairsOKG (FHs true %s %s) pcHp hHp recsHp = true := by decide +kernel' % (lA, lB),
          'theorem gHp : allGM recsHp = true := by decide +kernel',
          'theorem okE : recsE.all (recOKG (FE %s %s) gECE [ubCE KE] pcE hE) = true := by decide +kernel' % (lA, lB),
          'theorem prE : pairsOKG (FE %s %s) pcE hE recsE = true := by decide +kernel' % (lA, lB),
          'theorem gE : allGM recsE = true := by decide +kernel', '',
          'end %s' % mod, '', '#print axioms %s.okP' % mod, '#print axioms %s.okRp' % mod,
          '#print axioms %s.okHp' % mod, '#print axioms %s.okE' % mod]
    return '\n'.join(L) + '\n'


def signs_lean(signs, pos):
    names = {'P13': 'hSgP13', 'M13': 'hSgM13', 'P12': 'hSgP12', 'M12': 'hSgM12', '23': 'hSg23'}
    return ['%s %s' % (names[s], 'true' if pos else 'false') for s in signs]


def text_region2(MODE, chain, mod, cls, box):
    cn, aa, bb, lA, lB, hab, sing = next(c for c in CL if c[0] == cls)
    ok = False
    for k in chain:
        m = __import__('region_' + k)
        ok, d = m.build4v(cn, box) if MODE == 'U4' else m.build3v(cn, box)
        if ok:
            break
    assert ok, (mod, d.get('msg'))
    L = ['import EP1G1.MixRegIIBoxV3', '', 'set_option autoImplicit false', 'set_option maxRecDepth 100000', '',
         'namespace %s' % mod, '',
         'open HA1.GK L8B.F1.Iv P1CN.B4 P1CN.B4.Cert RegMhR1.Mix EP1G1.Mix1111 EP1G1.WChart EP1G1.ChartFam EP1G1.MixRegI', '']
    fams = ['P', 'Rp', 'Hp', 'E'] if MODE == 'U4' else ['P', 'Rp', 'Hp', 'Hm', 'E']
    for nm in fams:
        L += ['noncomputable def pc%s : List Int := %s' % (nm, cm.lean_li(d['pc' + nm])),
              'noncomputable def h%s : List Int := %s' % (nm, cm.lean_li(d['h' + nm]))]
    ints = ['bP', 'bRp', 'KHp', 'bHp', 'KE'] + (['KHm', 'bHm'] if MODE == 'U3' else [])
    for k in ints:
        L.append('noncomputable def %s : Int := %d' % (k, d[k]))
    L.append('')
    for nm in fams:
        L += ['noncomputable def recs%s : List Rec := [' % nm, ',\n'.join(cm.lean_rec(D) for D, _, _ in d['r' + nm]), '  ]', '']
    exH = ', '.join(signs_lean(d['signs'], True))
    L += ['theorem okP : recsP.all (recOKG (FR %s %s) gRCE [lbCE bP, rpSg] pcP hP) = true := by decide +kernel' % (lA, lB),
          'theorem prP : pairsOKG (FR %s %s) pcP hP recsP = true := by decide +kernel' % (lA, lB),
          'theorem gP : allGM recsP = true := by decide +kernel',
          'theorem okRp : recsRp.all (recOKG (FRs true %s %s) (gRs true) [lbCE bRp, rSg12, rSg13 true] pcRp hRp) = true := by decide +kernel' % (lA, lB),
          'theorem prRp : pairsOKG (FRs true %s %s) pcRp hRp recsRp = true := by decide +kernel' % (lA, lB),
          'theorem gRp : allGM recsRp = true := by decide +kernel',
          'theorem okHp : recsHp.all (recOKG (FHs true %s %s) (gHs true) [hUb KHp, hLb bHp%s] pcHp hHp) = true := by decide +kernel' % (lA, lB, (', ' + exH) if exH else ''),
          'theorem prHp : pairsOKG (FHs true %s %s) pcHp hHp recsHp = true := by decide +kernel' % (lA, lB),
          'theorem gHp : allGM recsHp = true := by decide +kernel']
    if MODE == 'U3':
        L += ['theorem okHm : recsHm.all (recOKG (FHs false %s %s) (gHs false) [hUb KHm, hLb bHm, hSg23 false, hSgM12 false, hSgM13 false] pcHm hHm) = true := by decide +kernel' % (lA, lB),
              'theorem prHm : pairsOKG (FHs false %s %s) pcHm hHm recsHm = true := by decide +kernel' % (lA, lB),
              'theorem gHm : allGM recsHm = true := by decide +kernel']
    exE = ''.join(', ' + {'M13': 'eSgM13', 'P12': 'eSgP12', 'P23': 'eSgP23'}[k] for k in d['esigns'])
    L += ['theorem okE : recsE.all (recOKG (FE %s %s) gECE [ubCE KE%s] pcE hE) = true := by decide +kernel' % (lA, lB, exE),
          'theorem prE : pairsOKG (FE %s %s) pcE hE recsE = true := by decide +kernel' % (lA, lB),
          'theorem gE : allGM recsE = true := by decide +kernel', '',
          'end %s' % mod, '', '#print axioms %s.okP' % mod, '#print axioms %s.okHp' % mod]
    return '\n'.join(L) + '\n'

# which builders made which family and class: tried in this order, the first that succeeds is taken
CHAIN = {('MRII4', '11'): 'ba', ('MRII4', '1w'): 'ba', ('MRII4', 'ww'): 'ba', ('MRII4', 'ww2'): 'cba', ('MRII4', 'w1'): 'dcba',
         ('MRII3', '11'): 'ba', ('MRII3', 'ww'): 'cba', ('MRII3', 'ww2'): 'cba', ('MRII3', '1w'): 'ecba', ('MRII3', 'w1'): 'fcba'}


def text(module, box):
    fam, name = module.split('.')[1:]
    cls = name.rsplit('_', 1)[1]
    if fam == 'WD':
        info, res = wc.build_w(cls, *box)
        assert info['ok'], info['msg']
        return text_w(module, cls, box, info, res)
    if fam == 'MixD':
        pR, hR, pH, hH = g1.boxes_exact(*box)
        info, out, bnd = g1.build1111(cls, pR, hR, pH, hH, pH, hH)
        assert info['ok'], info['msg']
        return text_s(module, cls, box, pR, hR, pH, hH, out, bnd)
    if fam == 'MRI':
        return text_region1(module, cls, box)
    chain = 'cba' if (fam, cls) == ('MRII3', '11') and int(name.split('_')[1]) >= 100000 else CHAIN[fam, cls]
    return text_region2('U4' if fam == 'MRII4' else 'U3', chain, module, cls, box)


def boxes(path=None):
    """all boxes: (family, tag_number, class) -> six fractions"""
    path = path or os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'data', 'boxes.tsv.zst')
    for l in subprocess.run(['zstd', '-dcq', path], stdout=subprocess.PIPE, check=True).stdout.decode().split('\n'):
        if l and l[0] != '#':
            f, n, c, *b = l.split('\t')
            for k in c.split(','):
                yield 'EP1G1.%s.%s_%s' % (f, n, k), b


if __name__ == '__main__':
    module, out = sys.argv[1:3]
    b = next((b for m, b in boxes() if m == module), None)
    assert b is not None, 'no box for ' + module
    p = os.path.join(out, module.replace('.', '/') + '.lean')
    os.makedirs(os.path.dirname(p), exist_ok=True)
    with open(p, 'w', encoding='utf-8') as f:
        f.write(text(module, tuple(Fr(x) for x in b)))
