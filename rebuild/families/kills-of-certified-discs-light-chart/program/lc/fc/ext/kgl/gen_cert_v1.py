"""gen_cert_v1.py OUTROOT REC.json.. (maker09, 2026-12-23): for whole-cell certificates (maker01's records) the digit lists of the seven unknowns (a2, g, u1 .. u5) in maker02's words and the Lean module KGC.D<cell>_<root>:
imports the root module GCHC.C<cell>_<n> (INDEX of the emitter given by env IDX) and proves `digB` for its centre polynomials, then `dig` = the zero with its digit enclosures (KGC.dig_of_kraw).
Digits: the certificate's own centre polynomials (exact twin, units 2^-64); coefficients are rounded to 2^k with k = bits of the radius - DROP, zeros left out, the rounding is added to the radius."""
import sys, os, json, time
H = __import__('os').environ['H84'] + '/fc/ext/kgl/'; sys.path[:0] = [H + 'fz']
import mixtm4_twin_v1 as T, mixcore_twin_v4 as CC, twin_fast_v2 as TF
TF.install(T); KS = {}; DROP = int(os.environ.get('DROP', '10'))
def kits(n, W):
    if W not in KS or len(KS[W]) < n: KS[W] = [T.mk_kit(g, 64, W) for g in range(n)]
    return KS[W]
def polys(d):
    cd, yd, gR, gM = d['cfg']; Ks = kits(max(gR, gM) + 1, d['W']); prog = [tuple(o) if isinstance(o, list) else o for o in d['prog']]
    X, Y = CC.newton(Ks, 4, 7, cd, yd, d['pc'] + [0], d['h'] + [0], [tuple(x) for x in d['x0']], [[tuple(z) for z in r] for r in d['Y0']], prog, d['out']); K = Ks[cd]
    assert all(x[0].e == 0 and x[1].e == 0 for x in X); return [(T.digits(K, x[0]), T.digits(K, x[1])) for x in X]
def cut(P, rad):
    """rounded digits of one real polynomial and the l1 norm of what was changed"""
    k = max(0, rad.bit_length() - DROP); o, err = [], 0
    for m in sorted(P):
        v = P[m]; r = ((v + (1 << (k - 1))) >> k) << k if k else v; err += abs(v - r)
        if r: o.append((tuple(int(t) for t in m), r))
    return o, err
def entry(P, rR, rI):
    r0 = max(rR, rI); D, e1 = cut(P[0], r0); E, e2 = cut(P[1], r0); return D, E, max(rR + e1, rI + e2) + 4
z = lambda v: str(v) if v >= 0 else '(%d)' % v
dl = lambda D: '[' + ', '.join('((%d, %d, %d), %s)' % (m + (z(v),)) for m, v in D) + ']'
SFX = {('A', 1): 'A', ('B', 1): 'B', ('C', 1): 'Cp', ('C', -1): 'Cm', ('D2', 1): 'D2p', ('D2', -1): 'D2m', ('D1', 1): 'D1p', ('D1', -1): 'D1m'}
if __name__ == '__main__':
    OUT = sys.argv[1]; os.makedirs(OUT + '/KGC', exist_ok=True); IX = {}
    for l in open(os.environ['IDX']):
        q = l.rstrip('\n').split('\t')
        if q[0] != 'cell': IX[q[0], int(q[1])] = (q[5], q[6])
    for f in sys.argv[2:]:
        d = json.load(open(f)); t = time.time(); P = polys(d); Y = [entry(P[j], d['rR'][j], d['rI'][j]) for j in range(7)]; mod, p = IX[d['cell'], d['root']]; s = SFX[(d['kind'], d['sg'])]; gR, cd = d['cfg'][2], d['cfg'][0]; nm = 'D%s_%d' % (d['cell'], d['root'])
        o = ['import %s' % mod, 'import KGC.DigV1', '', 'set_option autoImplicit false', 'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0', '',
             '/-! # KGC.%s (maker09, written by old/maker09/py/gen_cert_v1.py): cell %s, root %d, kind %s, sign %+d: the zero of the whole-cell certificate in digit form (seven unknowns a2, g, u1 .. u5; units 2^-64, radius included) -/' % (nm, d['cell'], d['root'], d['kind'], d['sg']), '',
             'namespace KGC.%s' % nm, '', 'open MixTM5 MixTMC6 MixTMS MixTMKitsW192 MixHoTM.Sem GCH %s' % mod, '', '/-- digits and radii -/', 'def Y : List (DigL × DigL × ℕ) := [']
        o += ['  (%s,\n   %s, %d)%s' % (dl(D), dl(E), r, ',' if j < 6 else ']') for j, (D, E, r) in enumerate(Y)]
        o += ['', 'theorem dig_ok : digB K%d K%d %s_nw.1 %s_rR %s_rI Y = true := by decide +kernel' % (gR, cd, p, p, p), '', '/-- **the zero of the root at every place of the cell and every `w` of the ball, with its digit enclosures** -/',
              'theorem dig (w : ℂ) (hw : InBall K%d %s_qe w) (u : ℕ → ℝ) (hu : InBox u) : ∃ z : ℕ → ℂ, (∀ j < 7, Near (Y.getD j ([], [], 0)) u (z j)) ∧' % (gR, p),
              '    (∀ i < 7, (MixHoTM.Chk.progSys 4 7 prog%s out%s (parVB K%d %s_pc %s_h w u)).F z i = 0) :=' % (s, s, gR, p, p), '  dig_of_kraw K%d_lok rfl rfl rfl dig_ok hu (%s_kraw w hw u hu)' % (gR, p), '', 'end KGC.%s' % nm, '', '#print axioms KGC.%s.dig' % nm, '']
        open(OUT + '/KGC/%s.lean' % nm, 'w').write('\n'.join(o)); json.dump(dict(cell=d['cell'], root=d['root'], kind=d['kind'], sg=d['sg'], pc=d['pc'], h=d['h'], QE=d['QE'], Y=[[[[list(m), str(v)] for m, v in D], [[list(m), str(v)] for m, v in E], str(r)] for D, E, r in Y]), open(OUT + '/KGC/%s.json' % nm, 'w'))
        print(nm, d['kind'], d['sg'], 'terms', [len(D) + len(E) for D, E, r in Y], 'radius grows by', ['%.4f' % (r / max(d['rR'][j], d['rI'][j]) - 1) for j, (D, E, r) in enumerate(Y)], 'secs %.1f' % (time.time() - t), flush=True)
