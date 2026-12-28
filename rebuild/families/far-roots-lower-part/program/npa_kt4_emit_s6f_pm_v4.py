"""The files of a box on which one certificate serves each class (mode_emitLU4), with a tube of order 4 around U."""
import json
import os
import sys
import time
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__))
import npa_kt4_emit_s6f_pm_v3 as EM
import npa_u4s6_v1 as U4S


def mode_emitLU4(a):
    sys.set_int_max_str_digits(0)
    import npa_light_f2_v1 as LG
    gx = a[0]
    w0, w1, q0, q1, s0, s1 = [Fr(x) for x in a[1:7]]
    assert 0 < w0 <= w1 and 0 < q0 <= q1 and 0 < s0 <= s1, (w0, w1, q0, q1, s0, s1)
    outdir, mod, rmin, batch = a[7], a[8], float(a[9]), int(a[10])
    TR = json.load(open(gx))
    recs = [json.loads(l) for f in a[11:] for l in open(f) if l.strip()]
    bad = [(r['key'], r['idx']) for r in recs if not r.get('good')]
    if bad:
        raise SystemExit('NOT GOOD records: %d %s' % (len(bad), bad[:10]))
    recs.sort(key=lambda r: (EM.KEYSE.index(r['key']), r['idx']))
    K = len(recs)
    tags = [EM.KEYSE.index(r['key']) for r in recs]
    cnt = {k: sum(1 for r in recs if r['key'] == k) for k in EM.KEYSE}
    rep = {'mod': mod, 'box': [str(x) for x in (w0, w1, q0, q1, s0, s1)], 'K': K, 'counts': cnt, 'version': 'kt4s6fpm4LU4'}
    dry = os.environ.get('DRYPART', '0') == '1'
    if not dry:
        assert K == 120 and all(cnt[k] > 0 for k in EM.KEYSE), rep
    for r in recs:
        D = r['D']
        assert D['k'] == 4 and D['n'] == 7 and EM.KK[r['key']] == 3, ('record shape', r['key'], r['idx'])
        assert EM.qchkN(4, D['pc'], D['h'], EM.LK4(w0, q0, s0, q1, r['key']), EM.HK4(w1, q1, s1, q0, r['key'])), ('record box misses the piece box', r['key'], r['idx'])
    t0 = time.time()
    u4 = U4S.u4_s6(EM, recs, w0, w1, q0, q1, s0, s1, rmin, rep)
    if u4 is None:
        os.makedirs(outdir, exist_ok=True)
        json.dump(rep, open(os.path.join(outdir, 'emit_%s.json' % mod.replace('.', '_')), 'w'), indent=1)
        raise SystemExit('U4 FAIL %s' % rep.get('u4try', [])[-3:])
    U4, cs, aU, R = u4
    rep['secs_u'] = round(time.time() - t0, 1)
    phL = [('phA', U4S.ePhU4S(1, U4, cs, aU)), ('phB', U4S.ePhU4S(3, U4, cs, aU))]
    phix = {i: ('phB' if EM.KW[EM.KEYSE[i]] == 2 else 'phA') for i in range(10)}
    t0 = time.time()
    why = LG.prepare(recs, tags, TR, phL, phix)
    rep['secs_prepare'] = round(time.time() - t0, 1)
    if why:
        os.makedirs(outdir, exist_ok=True)
        json.dump(rep, open(os.path.join(outdir, 'emit_%s.json' % mod.replace('.', '_')), 'w'), indent=1)
        raise SystemExit('LIGHT FAIL ' + why)
    CFG, E3, SC = EM.CFG, EM.E3, EM.SC
    MG = [E3.zbound(w0, w1, x) * E3.zbound(q0, q1, y) * E3.zbound(s0, s1, z) for (x, y, z) in CFG['exg']]
    LNG, LDG = [m.numerator for m in MG], [m.denominator for m in MG]
    TT = {}
    for (sk, bk, c, gi) in CFG['tiesg']:
        TT[(sk, bk)] = (c, c, LNG[gi], LDG[gi], True)
        TT[(bk, sk)] = (c, c, LNG[gi], LDG[gi], False)
    KAPS = {'kC': int(Fr(2 * SC) / (q1 ** 12 * w1 ** 12)), 'kCT': int(Fr(2 * SC) / (q1 ** 12 * w1 ** 12 * s1 ** 6)),
            'kD': int(Fr(2 * SC) / (q1 ** 12 * w1 ** 28)), 'kDT': int(Fr(2 * SC) / (q1 ** 12 * w1 ** 28 * s1 ** 6))}
    TA = {}
    for (x, y), (c, kn) in CFG['tieA'].items():
        TA[(x, y)] = (c, c, KAPS[kn])
        TA[(y, x)] = (c, c, KAPS[kn])
    badp, how = [], {}
    for i in range(K):
        for j in range(i + 1, K):
            m_ = EM.pairM(recs[i]['rect'], recs[j]['rect'], tags[i], tags[j], TT, TA)
            if m_ is None:
                badp.append([i, j, recs[i]['key'], recs[j]['key']])
            else:
                how[m_] = how.get(m_, 0) + 1
    rep['pairs'] = how
    rep['bad_pairs'] = badp[:50]
    if badp:
        os.makedirs(outdir, exist_ok=True)
        json.dump(rep, open(os.path.join(outdir, 'emit_%s.json' % mod.replace('.', '_')), 'w'), indent=1)
        raise SystemExit('PAIRS FAIL %d (sample %s)' % (len(badp), badp[:5]))
    if dry:
        print('DRYOK %s K %d U4 R %.3g pairs %s' % (mod, K, R, how), flush=True)
        return rep
    base = os.path.join(outdir, *mod.split('.'))
    os.makedirs(base, exist_ok=True)
    EM.wr(os.path.join(base, 'UD.lean'), U4S.ud_u4s(mod, U4, cs, aU))
    SK = {i: set(range(7)) for i in range(10)}
    lr = LG.write_pm_u4(mod, outdir, recs, tags, SK, phL, phix, (w0, w1, q0, q1, s0, s1), (KAPS['kC'], KAPS['kCT'], KAPS['kD'], KAPS['kDT']), LNG, LDG, batch)
    rep['modules'] = lr['modules']
    rep['kills_light'] = lr['kills']
    rep['LN_LD'] = [[str(x) for x in LNG], [str(x) for x in LDG]]
    rep['KAPS'] = KAPS
    json.dump(rep, open(os.path.join(os.environ.get('EMITJSON_DIR', outdir), 'emit_%s.json' % mod.replace('.', '_')), 'w'), indent=1)
    print('EMITTED %s (kt4s6fpm4LU4): K %d U4 R %.3g aU %d ncs %d pairs %s modules %d' % (mod, K, R, aU, len(cs), how, len(rep['modules'])))
