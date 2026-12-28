#!/usr/bin/env python3
"""fold_band_piece_emit_v1 = mix31_piece_emit_v1 for a fold-band piece on a LIGHT-MASS BAND [EB0, EB1] (fold_cover_v7 piece_data with EBAND; module FarS0W1H1.FoldB.<PID>; KILL-ONLY V2 fold type).  second fold type built by
fold_cert_nu_v1.build_fold_nu with the shape checks OFF (14 plain A records = 0 clusters, or V2 clusters where the fold pair is close), all g-killed.

Piece = (kp, pn, kl, ln): p in [pn, pn + 1] / 2^kp, Lam in [ln, ln + 1] / 2^kl; certificate box = the q-hull pq-box of
fold_cover_v5.piece_data (exact pc / h, qlo / qhi at 2^-20, thi at 2^-30); records from fold_cert_v3.build_fold.
Module FarS0W1H1.FoldS.<PID> (imports FarS0W1H1.FoldClDefsV2): shared defs pc h; per class <c> defs b2_<c> K2_<c> Kc_<c> bc_<c>
recsA_<c> recsB_<c> cls_<c>; theorems ok_<c> : certOKFold2 A B pc h recsA_<c> recsB_<c> cls_<c> K2_<c> b2_<c> Kc_<c> bc_<c> = true,
gA_<c> : allGM recsA_<c> = true, gB_<c> : allGM recsB_<c> = true (decide +kernel).  Also writes <PID>.json with the exact piece data
(plo phi qlo qhi thi NE DE) for the assembly (FarS0W1H1.Fold.classCensusAll_fold2_pq_box instances).
usage: fold_band_piece_emit_v1.py PID kp pn kl ln EB0 EB1 OUTDIR
"""
import sys, os, json, time, importlib.util
from fractions import Fraction as Fr
import mpmath as mp

HERE = __import__('os').path.normpath(__import__('os').path.dirname(__import__('os').path.abspath(__file__)) + '/..')


def load(name, file):
    spec = importlib.util.spec_from_file_location(name, HERE + '/py/' + file)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


os.environ['FOLD_NU_SHAPE'] = '0'
fv = load('fv', 'fold_cover_v7.py')
nu = load('nu', 'fold_cert_nu_v1.py')
fc = fv.fc
cm = fc.cm
SC = fc.SC
mp.mp.dps = 60
ALLCL = ['11', '1w', 'w1', 'ww', 'ww2']


def main():
    pid = sys.argv[1]
    kp, pn, kl, ln = [int(x) for x in sys.argv[2:6]]
    fv.EBAND = (Fr(sys.argv[6]), Fr(sys.argv[7]))
    outd = sys.argv[8]
    # (the output folder is free)
    os.makedirs(outd, exist_ok=True)
    pc, h, qln, qhn, thn, NE, DE = fv.piece_data(kp, pn, kl, ln)
    ehi = (mp.mpf(pc[2]) + h[2]) / SC
    mod = 'FarS0W1H1.FoldB.%s' % pid
    L = ['import FarS0W1H1.FoldClDefsV2', '', 'set_option autoImplicit false', 'set_option maxRecDepth 100000',
         'set_option maxHeartbeats 0', '',
         '/-! # %s (farS0w1h1 fold_piece_emit_v1): fold-strip piece p [%d, %d] / 2^%d x Lam [%d, %d] / 2^%d; certificate q-hull'
         % (mod, pn, pn + 1, kp, ln, ln + 1, kl),
         '[%d, %d] / 2^20, t <= %d / 2^30 (V2 fold type, 5 classes). -/' % (qln, qhn, thn), '', 'namespace %s' % mod, '',
         'open FarS0W1H1.Fold RegMhR1.Mix RegMhR1.Mix31 P1CN.B4 P1CN.B4.Cert HA1.GK', '',
         'noncomputable def pc : List Int := %s' % cm.lean_li(pc), 'noncomputable def h : List Int := %s' % cm.lean_li(h), '']
    pr, info_all, allok = [], {}, True
    for cn in ALLCL:
        t0 = time.process_time()
        info, data = nu.build_fold_nu(cn, pc, h, ehi)
        ok = info['ok'] and data is not None
        if ok:
            DsA, DsB, DsCl, b2, K2, Kc, bc = data
            ok = (K2 * NE ** 4 <= DE ** 4 * b2) and (Kc * NE ** 2 <= DE ** 2 * bc) and NE <= DE
        info_all[cn] = {'ok': ok, 'msg': info['msg'][:3], 'cpu_s': time.process_time() - t0}
        print('class %-3s ok %s cpu %.1f s' % (cn, ok, time.process_time() - t0), flush=True)
        allok = allok and ok
        if not ok:
            break
        A_ce, B_ce, lA, lB, singular = fc.CLASSES[cn]
        s = '_' + cn
        L += ['noncomputable def b2%s : Int := %d' % (s, b2), 'noncomputable def K2%s : Int := %d' % (s, K2),
              'noncomputable def Kc%s : Int := %d' % (s, Kc), 'noncomputable def bc%s : Int := %d' % (s, bc), '',
              'noncomputable def recsA%s : List Rec := [' % s, ',\n'.join(cm.lean_rec(D) for D in DsA), '  ]', '',
              'noncomputable def recsB%s : List Rec := [' % s, ',\n'.join(cm.lean_rec(D) for D in DsB), '  ]', '',
              'noncomputable def cls%s : List FClRec := [' % s, ',\n'.join(fc.lean_clrec(D) for D in DsCl), '  ]', '',
              'theorem ok%s : certOKFold2 %s %s pc h recsA%s recsB%s cls%s K2%s b2%s Kc%s bc%s = true := by decide +kernel'
              % (s, lA, lB, s, s, s, s, s, s, s),
              'theorem gA%s : allGM recsA%s = true := by decide +kernel' % (s, s),
              'theorem gB%s : allGM recsB%s = true := by decide +kernel' % (s, s), '']
        pr += ['#print axioms %s.ok%s' % (mod, s)]
    L += ['end %s' % mod, ''] + pr
    meta = {'pid': pid, 'kp': kp, 'pn': pn, 'kl': kl, 'ln': ln, 'eband': [str(x) for x in fv.EBAND], 'qln': qln, 'qhn': qhn, 'thn': thn, 'NE': str(NE), 'DE': str(DE),
            'pc': [str(x) for x in pc], 'h': [str(x) for x in h], 'ok': allok, 'classes': info_all}
    if allok:
        with open(os.path.join(outd, '%s.lean' % pid), 'w') as f:
            f.write('\n'.join(L) + '\n')
    with open(os.path.join(outd, '%s.json' % pid), 'w') as f:
        json.dump(meta, f, indent=1, default=str)
    print('PIECE %s ok %s' % (pid, allok), flush=True)


if __name__ == '__main__':
    main()
