"""gch_polys.py (maker02, 2026-12-23): the certificate's OWN centre polynomials (maker01's checkB data: newton Ks 4 7 cd yd (pc ++ [0]) (h ++ [0]) x0 y0 prog out, exact integers, degree cd) of a record, as digit lists in units 2^-64, with the radii max(rR, rI).
digs(d) -> list of 7 pairs (dict re, dict im); python ints."""
import sys, os
F_ = __import__('os').environ['H84'] + '/fc/'; sys.path[:0] = [F_ + 'ext/gch_fz']
import mixtm4_twin_v1 as T, mixcore_twin_v4 as CC, twin_fast_v2 as TF
TF.install(T); KS = {}
def kits(n, W):
    if W not in KS or len(KS[W]) < n: KS[W] = [T.mk_kit(g, 64, W) for g in range(n)]
    return KS[W]
def digs(d):
    cd, yd, gR, gM = d['cfg']; Ks = kits(max(gR, gM) + 1, d['W']); prog = [tuple(o) if isinstance(o, list) else o for o in d['prog']]; X, Y = CC.newton(Ks, 4, 7, cd, yd, d['pc'] + [0], d['h'] + [0], [tuple(x) for x in d['x0']], [[tuple(z) for z in r] for r in d['Y0']], prog, d['out']); K = Ks[cd]; assert all(x[0].e == 0 and x[1].e == 0 for x in X), [(x[0].e, x[1].e) for x in X]
    return [(T.digits(K, x[0]), T.digits(K, x[1])) for x in X]
if __name__ == '__main__':
    import json, time
    d = json.load(open(sys.argv[1])); t = time.time(); D = digs(d); print('kind', d['kind'], d['sg'], 'cfg', d['cfg'], 'secs %.2f' % (time.time() - t), 'prog', d['prog'][:4], 'QE %.4f' % (d['QE'] / 2 ** 64)); [print(i, len(a), 'c0 %.6f %.6f' % (a[0, 0, 0] / 2 ** 64, b[0, 0, 0] / 2 ** 64), 'x0 %.6f %.6f' % tuple(v / 2 ** 64 for v in d['x0'][i]), 'l1 %.3e' % (sum(abs(v) for v in a.values()) / 2 ** 64), 'deg6 %.1e' % (sum(abs(v) for k, v in a.items() if sum(k) == 6) / 2 ** 64), 'rad %.2e %.2e' % (d['rR'][i] / 2 ** 64, d['rI'][i] / 2 ** 64)) for i, (a, b) in enumerate(D)]
