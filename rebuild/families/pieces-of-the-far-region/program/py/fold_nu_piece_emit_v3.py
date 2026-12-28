#!/usr/bin/env python3
"""fold_nu_piece_emit_v3 = v2 + env FOLD_NU_CLASSES (comma list: emit ONLY these classes;
default all five) + env FOLD_NU_REQUIRE_MODE0=1 (refuse the piece unless every cluster of every emitted class is mode 0).  v2 header follows.
fold_nu_piece_emit_v2 = v1 + env FOLD_PNS (module namespace FarS0W1H1.<PNS>.<PID>,
default FoldNU) + env FOLD_NU_SHAPE_CLASSES (classes allowed NU shapes; every other class is built KILL-ONLY, as in fold_cover_nu_v8).  v1 header follows.
fold_nu_piece_emit_v1: one NU fold piece (V3 certificate, FarS0W1H1.FoldClNUDefsV3) on a
LIGHT-MASS SUB-BAND, as a Lean module FarS0W1H1.FoldNU.<PID> (imports FarS0W1H1.FoldClNUDefsV3).

Piece = (kp, pn, kl, ln, ke, en) inside the run band [E0, E1]: p in [pn, pn + 1] / 2^kp, Lam in [ln, ln + 1] / 2^kl, e in
[E0 + (E1 - E0) en / 2^ke, E0 + (E1 - E0) (en + 1) / 2^ke] (fold_cover_v8 pieces); certificate box = fold_cover_v7.piece_data with that band;
records from fold_cert_nu_v5.build_fold_nu (the exact python mirror of certOKFoldNU3).  Per class <c>: defs b2 K2 Kc bc recsA recsB cls
(List FClRec3; kill .g or .r i j; cluster modes 0 / 1 / 2 with jsep and the two-disk integer data), theorems
ok_<c> : certOKFoldNU3 A B pc h recsA recsB cls K2 b2 Kc bc = true and gB_<c> : allGM recsB = true (decide +kernel); <PID>.json with the
piece data (plo phi qlo qhi elo ehi NE DE, per class jsep of every cluster) for the band glue (classMNU_fold3_pq_band instances).
usage: fold_nu_piece_emit_v1.py PID kp pn kl ln ke en E0 E1 OUTDIR
"""
import sys, os, json, time, importlib.util
from fractions import Fraction as Fr
import mpmath as mp

HERE = __import__('os').path.normpath(__import__('os').path.dirname(__import__('os').path.abspath(__file__)) + '/..')
os.environ.setdefault('FOLD_NU_SHAPE', '1')
os.environ.setdefault('FOLD_SEPF', '1')
os.environ['FOLD_EBAND'] = '%s,%s' % (sys.argv[8], sys.argv[9]) if len(sys.argv) > 9 else '0,1/8192'


def load(name, file):
    spec = importlib.util.spec_from_file_location(name, HERE + '/py/' + file)
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


fv = load('fv', 'fold_cover_v7.py')
nu = load('nu', 'fold_cert_nu_v5.py')
fc, cm, SC = fv.fc, fv.fc.cm, fv.fc.SC
ALLCL = ['11', '1w', 'w1', 'ww', 'ww2']


def lean_rec3(D):
    """P1CN.B4.Cert.Rec with a g-kill or a regularity kill Kill.r i j"""
    kill = D['kill']
    kl = ('.g (%d) (%d)' % (kill[1], kill[2])) if kill[0] == 'g' else ('.r %d %d' % (kill[1], kill[2]))
    return ('  { cR := %s, cI := %s,\n    V := %s,\n    rR := %s, rI := %s,\n    Y := %s,\n    Z := %s,\n    jn := %d, kill := %s }' %
            (cm.lean_li(D['cR']), cm.lean_li(D['cI']), cm.lean_lli([rw[:4] for rw in D['V']]), cm.lean_li(D['rR']), cm.lean_li(D['rI']),
             cm.lean_lli(D['Y']), cm.lean_lli(D['Z']), D['jn'], kl))


def lean_clrec3(D):
    """FarS0W1H1.Fold.FClRec3"""
    td = D.get('td') or {'r0R': 0, 'r0I': 0, 'lr0': 0, 'ur0': 0, 'dl': 0, 'R': 0, 'lo': [[], []], 'hi': [[], []]}
    # the V2 record text starts '  { j0 := ...' with continuation lines at 4 spaces; Lean structure-instance fields must start at a column
    # >= the first field's column, so the nested record is shifted right by 4 (its '{' at col 6, fields at col 8)
    base = '\n'.join('    ' + ln for ln in fc.lean_clrec(D).split('\n'))
    return ('  { base :=\n%s,\n    jsep := %d, mode := %d, i0 := %d, j1 := %d,\n    r0R := (%d), r0I := (%d), lr0 := (%d), ur0 := (%d), dl := (%d), R := (%d),\n'
            '    lo := %s, hi := %s }' % (base, D['jsep'], D['mode'], D.get('i0', 0), D.get('j1', 0), td['r0R'], td['r0I'], td['lr0'],
                                        td['ur0'], td['dl'], td['R'], cm.lean_lli(td['lo']), cm.lean_lli(td['hi'])))


SHAPE0 = None


def main():
    global SHAPE0
    SHAPE0 = nu.ALLOW_SHAPE
    pid = sys.argv[1]
    kp, pn, kl, ln, ke, en = [int(x) for x in sys.argv[2:8]]
    E0, E1 = Fr(sys.argv[8]), Fr(sys.argv[9])
    outd = sys.argv[10]
    # (the output folder is free)
    os.makedirs(outd, exist_ok=True)
    elo, ehi_f = E0 + (E1 - E0) * Fr(en, 2 ** ke), E0 + (E1 - E0) * Fr(en + 1, 2 ** ke)
    fv.EBAND = (elo, ehi_f)
    pc, h, qln, qhn, thn, NE, DE = fv.piece_data(kp, pn, kl, ln)
    ehi = (mp.mpf(pc[2]) + h[2]) / SC
    mod = 'FarS0W1H1.%s.%s' % (os.environ.get('FOLD_PNS', 'FoldNU'), pid)
    _clsdoc = [c for c in os.environ.get('FOLD_NU_CLASSES', '').split(',') if c] or ['11', '1w', 'w1', 'ww', 'ww2']
    L = ['import FarS0W1H1.FoldClNUDefsV3', '', 'set_option autoImplicit false', 'set_option maxRecDepth 100000',
         'set_option maxHeartbeats 0', '',
         '/-! # %s (farS0w1h1 fold_nu_piece_emit_v1): NU fold piece p [%d, %d] / 2^%d x Lam [%d, %d] / 2^%d x e [%s, %s];'
         % (mod, pn, pn + 1, kp, ln, ln + 1, kl, elo, ehi_f),
         'certificate q-hull [%d, %d] / 2^20 (V3 NU fold type, classes %s). -/' % (qln, qhn, ' '.join(_clsdoc)), '', 'namespace %s' % mod, '',
         'open FarS0W1H1.Fold RegMhR1.Mix RegMhR1.Mix31 P1CN.B4 P1CN.B4.Cert HA1.GK', '',
         'noncomputable def pc : List Int := %s' % cm.lean_li(pc), 'noncomputable def h : List Int := %s' % cm.lean_li(h), '']
    pr, info_all, allok = [], {}, True
    _cls = [c for c in os.environ.get('FOLD_NU_CLASSES', '').split(',') if c] or ALLCL
    assert all(c in ALLCL for c in _cls), _cls
    for cn in _cls:
        t0 = time.process_time()
        _sc = os.environ.get('FOLD_NU_SHAPE_CLASSES', '')
        nu.ALLOW_SHAPE = SHAPE0 and (not _sc or cn in _sc.split(','))
        info, data = nu.build_fold_nu(cn, pc, h, ehi)
        ok = info['ok'] and data is not None
        if ok:
            DsA, DsB, DsCl, b2, K2, Kc, bc = data
            ok = (K2 * NE ** 4 <= DE ** 4 * b2) and (Kc * NE ** 4 <= DE ** 4 * bc) and NE <= DE and all(D['jsep'] < 3 for D in DsCl)
            if os.environ.get('FOLD_NU_REQUIRE_MODE0') == '1':
                ok = ok and all(D['mode'] == 0 for D in DsCl)
        info_all[cn] = {'ok': ok, 'msg': info['msg'][:3], 'cpu_s': time.process_time() - t0,
                        'modes': [D.get('mode') for D in (data[2] if data else [])], 'jsep': [D.get('jsep') for D in (data[2] if data else [])]}
        print('class %-3s ok %s cpu %.1f s modes %s' % (cn, ok, time.process_time() - t0, info_all[cn]['modes']), flush=True)
        allok = allok and ok
        if not ok:
            break
        A_ce, B_ce, lA, lB, singular = fc.CLASSES[cn]
        s = '_' + cn
        L += ['noncomputable def b2%s : Int := %d' % (s, b2), 'noncomputable def K2%s : Int := %d' % (s, K2),
              'noncomputable def Kc%s : Int := %d' % (s, Kc), 'noncomputable def bc%s : Int := %d' % (s, bc), '',
              'noncomputable def recsA%s : List Rec := [' % s, ',\n'.join(lean_rec3(D) for D in DsA), '  ]', '',
              'noncomputable def recsB%s : List Rec := [' % s, ',\n'.join(cm.lean_rec(D) for D in DsB), '  ]', '',
              'noncomputable def cls%s : List FClRec3 := [' % s, ',\n'.join(lean_clrec3(D) for D in DsCl), '  ]', '',
              'theorem ok%s : certOKFoldNU3 %s %s pc h recsA%s recsB%s cls%s K2%s b2%s Kc%s bc%s = true := by decide +kernel'
              % (s, lA, lB, s, s, s, s, s, s, s),
              'theorem gB%s : allGM recsB%s = true := by decide +kernel' % (s, s),
              'theorem js%s : cls%s.all (fun cl => decide (cl.jsep < 3)) = true := by decide +kernel' % (s, s), '']
        pr += ['#print axioms %s.ok%s' % (mod, s), '#print axioms %s.gB%s' % (mod, s), '#print axioms %s.js%s' % (mod, s)]
    L += ['end %s' % mod, ''] + pr
    meta = {'pid': pid, 'kp': kp, 'pn': pn, 'kl': kl, 'ln': ln, 'ke': ke, 'en': en, 'eband': [str(elo), str(ehi_f)], 'qln': qln, 'qhn': qhn,
            'NE': str(NE), 'DE': str(DE), 'pc': [str(x) for x in pc], 'h': [str(x) for x in h], 'ok': allok, 'classes': info_all}
    if allok:
        with open(os.path.join(outd, '%s.lean' % pid), 'w') as f:
            f.write('\n'.join(L) + '\n')
    with open(os.path.join(outd, '%s.json' % pid), 'w') as f:
        json.dump(meta, f, indent=1, default=str)
    print('PIECE %s ok %s' % (pid, allok), flush=True)


if __name__ == '__main__':
    main()
