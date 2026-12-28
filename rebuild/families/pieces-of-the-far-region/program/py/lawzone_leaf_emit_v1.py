#!/usr/bin/env python3
"""lawzone_leaf_emit_v1: B2 = ONE Lean module per law-zone sigma-chart leaf with all 5 class checks.

Records / data from lawzone_emit_v1.build_class (my copy py/kit_owner/lawzone_emit_v1_copy.py, orig sha16 bf94e1a3c36d715c,
only the KIT path changed: CE trees unchanged), box data from the EXACT leaf ends exactly as lawzone_emit_v1.main / lawzone_cover_v2.
Module FarS0W1H1.LawD.<LEAFID> (imports FarS0W1.LawCertDefsV1): shared defs pcA hA pcL hL; per class <c> in {11, 1w, w1, ww, ww2}
defs b2_<c> K2_<c> K0_<c> K1_<c> K2p_<c> t0_<c> t1_<c> t2_<c> recsA_<c> recsB_<c> recsL_<c> (resc_<c> for a class-11 escaper) and
theorems ok_<c> (certOKLaw, or certOKLawEsc for the class-11 escaper leaf), gA_<c>, gB_<c>, gL_<c>, hb2_<c>, all by decide +kernel.
usage: lawzone_leaf_emit_v1.py LEAFID p0 p1 s0 s1 e0 e1 OUTDIR      (exact fractions a/b; writes OUTDIR/<LEAFID>.lean + <LEAFID>.json)
"""
import sys, os, json, time, importlib.util
from fractions import Fraction as Fr
import mpmath as mp

HERE = __import__('os').path.normpath(__import__('os').path.dirname(__import__('os').path.abspath(__file__)) + '/..')
spec = importlib.util.spec_from_file_location('le', HERE + '/py/kit_owner/lawzone_emit_v1_copy.py')
le = importlib.util.module_from_spec(spec)
spec.loader.exec_module(le)
mp.mp.dps = 50
cm = le.cm
ALLCL = ['11', '1w', 'w1', 'ww', 'ww2']


def M(x):
    return mp.mpf(x.numerator) / x.denominator


def box_data(p0, p1, s0, s1, e0, e1):
    p0, p1, s0, s1, e0, e1 = M(p0), M(p1), M(s0), M(s1), M(e0), M(e1)
    qs = [(pp + ee * ss) / (1 + pp) for pp in (p0, p1) for ss in (s0, s1) for ee in (e0, e1)]
    q0, q1 = min(qs), max(qs)
    pcL, hL = map(list, zip(le.pcm(p0, p1), le.pcm(q0, q1), le.pcm(e0, e1), (le.S3C, le.S3H), le.pcm(s0, s1)))
    pcA = [le.pcm(p0 * p0, p1 * p1)[0], le.pcm(q0 * q0, q1 * q1)[0], le.pcm(e0, e1)[0], le.S3C]
    hA = [le.pcm(p0 * p0, p1 * p1)[1], le.pcm(q0 * q0, q1 * q1)[1], le.pcm(e0, e1)[1], le.S3H]
    return pcA, hA, pcL, hL, pcA[2] + hA[2]


def leaf_module(leafid, ends, Rs, pcA, hA, pcL, hL):
    mod = 'FarS0W1H1.LawD.%s' % leafid
    L = ['import FarS0W1.LawCertDefsV1', '', 'set_option autoImplicit false', 'set_option maxRecDepth 100000',
         'set_option maxHeartbeats 0', '',
         '/-! # %s (farS0w1h1 lawzone_leaf_emit_v1: farS0w1 lawzone_emit_v1 records, 5 classes in one module): law-zone' % mod,
         'sigma-chart leaf, exact ends p [%s, %s] x sigma [%s, %s] x e [%s, %s] (box data scale 2^80). -/' % tuple(str(x) for x in ends),
         '', 'namespace %s' % mod, '', 'open HA1.GK L8B.F1.Iv P1CN.B4 P1CN.B4.Cert RegMhR1.Mix RegMhR1.Mix31 FarS0W1.Law', '',
         'noncomputable def pcA : List Int := %s' % le.lean_li(pcA), 'noncomputable def hA : List Int := %s' % le.lean_li(hA),
         'noncomputable def pcL : List Int := %s' % le.lean_li(pcL), 'noncomputable def hL : List Int := %s' % le.lean_li(hL), '']
    pr = []
    for cn in ALLCL:
        R = Rs[cn]
        s = '_' + cn
        L += ['noncomputable def b2%s : Int := %d' % (s, R['b2']), 'noncomputable def K2%s : Int := %d' % (s, R['K2']),
              'noncomputable def K0%s : Int := %d' % (s, R['Ks'][0]), 'noncomputable def K1%s : Int := %d' % (s, R['Ks'][1]),
              'noncomputable def K2p%s : Int := %d' % (s, R['Ks'][2]),
              'noncomputable def t0%s : Int := %d' % (s, R['thrs'][0]), 'noncomputable def t1%s : Int := %d' % (s, R['thrs'][1]),
              'noncomputable def t2%s : Int := %d' % (s, R['thrs'][2]), '',
              'noncomputable def recsA%s : List Rec := [' % s, ',\n'.join(cm.lean_rec(D) for D in R['DsA']), '  ]', '',
              'noncomputable def recsB%s : List Rec := [' % s, ',\n'.join(cm.lean_rec(D) for D in R['DsB']), '  ]', '']
        args = '%s %s pcA hA recsA%s recsB%s K2%s b2%s pcL hL' % (R['lA'], R['lB'], s, s, s, s)
        tail = 'K0%s K1%s K2p%s t0%s t1%s t2%s' % (s, s, s, s, s, s)
        if R['esc']:
            ie = R['esc'][0]
            others = [il for il in range(len(R['DsL'])) if il != ie]
            L += ['noncomputable def resc%s : Rec :=' % s, le.lean_recK(R['DsL'][ie], ('esc',)), '',
                  'noncomputable def recsL%s : List Rec := [' % s, ',\n'.join(le.lean_recK(R['DsL'][il], R['kills'][il]) for il in others),
                  '  ]', '',
                  'theorem ok%s : certOKLawEsc %s resc%s recsL%s %s = true := by decide +kernel' % (s, args, s, s, tail)]
        else:
            L += ['noncomputable def recsL%s : List Rec := [' % s,
                  ',\n'.join(le.lean_recK(D, k_) for D, k_ in zip(R['DsL'], R['kills'])), '  ]', '',
                  'theorem ok%s : certOKLaw %s recsL%s %s = true := by decide +kernel' % (s, args, s, tail)]
        L += ['theorem gA%s : allGM recsA%s = true := by decide +kernel' % (s, s),
              'theorem gB%s : allGM recsB%s = true := by decide +kernel' % (s, s),
              'theorem gL%s : allGM recsL%s = true := by decide +kernel' % (s, s),
              'theorem hb2%s : 0 < b2%s := by decide +kernel' % (s, s), '']
        pr += ['#print axioms %s.ok%s' % (mod, s), '#print axioms %s.gA%s' % (mod, s), '#print axioms %s.gL%s' % (mod, s)]
    L += ['end %s' % mod, ''] + pr
    return '\n'.join(L) + '\n'


def main():
    leafid = sys.argv[1]
    ends = [Fr(x) for x in sys.argv[2:8]]
    outd = sys.argv[8]
    # (the output folder is free)
    os.makedirs(outd, exist_ok=True)
    pcA, hA, pcL, hL, ehi = box_data(*ends)
    Rs, summ, allok = {}, {'leafid': leafid, 'ends': [str(x) for x in ends], 'classes': {}}, True
    for cn in ALLCL:
        t0 = time.process_time()
        R = le.build_class(cn, pcA, hA, pcL, hL, ehi)
        Rs[cn] = R
        allok = allok and R['ok']
        summ['classes'][cn] = {'ok': R['ok'], 'esc': R['esc'], 'msgs': R['msgs'][:4], 'cpu_s': time.process_time() - t0}
        print('class %-3s ok %s esc %s cpu %.1f s' % (cn, R['ok'], R['esc'], time.process_time() - t0), flush=True)
    summ['ok'] = allok
    if allok:
        with open(os.path.join(outd, '%s.lean' % leafid), 'w') as f:
            f.write(leaf_module(leafid, ends, Rs, pcA, hA, pcL, hL))
    with open(os.path.join(outd, '%s.json' % leafid), 'w') as f:
        json.dump(summ, f, indent=1, default=str)
    print('LEAF %s ok %s' % (leafid, allok), flush=True)


if __name__ == '__main__':
    main()
