#!/usr/bin/env python3
# sg_test1.py KEY [max files]: the present sign test Im(KN conj KD) on the certified leaves of the dev charts, floats
import sys, re, os, glob, math
sys.path.insert(0, sys.path[0])
from sg_twin import *
B = os.environ.get('SGSRC', '') + 'C143L1/'
def leaves(fn):
    t = open(fn).read(); W = int(re.search(r'def W : Nat := (\d+)', t).group(1)); P = re.search(r'def Ps : List Nat := \[(.*?)\]', t, re.S).group(1); out = []
    ch = re.search(r'C143L1\.E3\.Ch\.(\w+)', t) or re.search(r'C143L1\.E3\.ChR\.(\w+)', t)
    for i, p in enumerate(P.split(',')):
        p = int(p.replace('nat_lit', '').strip(), 0); f = lambda k: ((p >> (W * k)) & ((1 << W) - 1)) - (1 << (W - 1))
        out.append(dict(file=os.path.basename(fn), i=i, ch=ch.group(1), pc=[f(k) for k in range(3)], h=[f(3 + k) for k in range(3)], cR=[f(6 + k) for k in range(6)], cI=[f(12 + k) for k in range(6)], rR=[f(18 + k) for k in range(6)], rI=[f(24 + k) for k in range(6)], V=[[f(30 + 3 * a + b) for b in range(3)] for a in range(12)]))
    return out
if __name__ == '__main__':
    key = sys.argv[1]; mx = int(sys.argv[2]) if len(sys.argv) > 2 else 10 ** 9
    fs = sorted(glob.glob(B + 'E4/L/*/*%s*.lean' % key))[:mx]; rows = [r for f in fs for r in leaves(f)]; print(key, len(fs), 'modules', len(rows), 'leaves')
    for ch in sorted(set(r['ch'] for r in rows)):
        rr = [r for r in rows if r['ch'] == ch]; E, env, pc, h = load(rr); d = defs(B + 'E3/K/%s.lean' % ch, ['KN', 'KD']); m = {}
        kn, kd = ev(E, d['KN'], env, m), ev(E, d['KD'], env, m); K = cmul(E, kn, (kd[0], E.neg(kd[1]))); r = E.rad(K[1]); ok = abs(K[1].c) > r
        zn = kn[0].c + 1j * kn[1].c; zd = kd[0].c + 1j * kd[1].c; ph = np.angle(zn / zd, deg=True)
        print(ch, len(rr), 'leaves, sign test passes', int(ok.sum()))
        for j in list(range(0, len(rr), max(1, len(rr) // 6)))[:7]:
            print('   u %.4g+-%.2g s %.4g+-%.2g t %.4g+-%.2g' % (pc[j, 0], h[j, 0], pc[j, 1], h[j, 1], pc[j, 2], h[j, 2]), '|KN| %.3g rel.err %.2g' % (abs(zn[j]), max(E.rad(kn[0])[j], E.rad(kn[1])[j]) / max(abs(zn[j]), 1e-300)), '|KD| %.3g rel.err %.2g' % (abs(zd[j]), max(E.rad(kd[0])[j], E.rad(kd[1])[j]) / max(abs(zd[j]), 1e-300)), 'phase %.4f deg, 1/2 atan t %.4f' % (ph[j], math.degrees(math.atan(pc[j, 2])) / 2), 'Im %.3g err %.3g' % (K[1].c[j], r[j]))
