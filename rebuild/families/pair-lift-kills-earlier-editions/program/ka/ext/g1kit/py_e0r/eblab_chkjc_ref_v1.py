#!/usr/bin/env python3
""
import json
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import eblab_chkj_ref_v1 as J  # noqa: E402

SC = J.SC
cmul, cadd, cconj, cube, rect = J.cmul, J.cadd, J.cconj, J.cube, J.rect


def jV(BN, BD, M5, Ah, T, X):
    D = cmul(cube(BD), cmul(cmul(M5, M5), cmul(M5, M5)))
    K = cmul(D, cconj(D))
    T3 = cadd(cube(T), T)
    return cadd(cadd(cmul(cmul(T3, K), cmul(cube(X), X)), cmul(cmul(K, cube(Ah)), cube(X))),
                cmul(cmul(cube(T), cube(T)), cmul(cube(BN), cconj(D))))


def jC(Ah, T, X):
    return cadd(cmul(cadd(cube(T), T), X), cube(Ah))


def rectEx(R):
    return R[0][0] > 0 or R[0][1] < 0 or R[1][0] > 0 or R[1][1] < 0


class Ctx:
    def __init__(self, lits, tlo, thi):
        self.BN, self.BD, self.M5, self.Ah, self.Z, self.Y, self.N = (rect(lits[k]) for k in
                                                                      ('BN', 'BD', 'M5', 'Ah', 'Z', 'Y11', 'N10'))
        self.T = ((tlo, thi), (0, 0))

    def seg(self, a, b, tag):
        X = ((a, b), (0, 0))
        if tag:
            return rectEx(J.jQ(self.M5, self.T, X, self.Z, self.Y, self.N))
        return rectEx(jV(self.BN, self.BD, self.M5, self.Ah, self.T, X))

    def tail(self, Y):
        X = ((Y, Y), (0, 0))
        return Y > 0 and jC(self.Ah, self.T, X)[0][0] > 0 and jV(self.BN, self.BD, self.M5, self.Ah, self.T, X)[0][0] > 0


def chkJC(lits, tlo, thi, a0, segs):
    c = Ctx(lits, tlo, thi)
    if not a0 <= 0:
        return False
    a = a0
    for b, tag in segs:
        if not (a < b and c.seg(a, b, bool(tag))):
            return False
        a = b
    return c.tail(a)


def cover(lits, tlo, thi, maxdepth=60, maxsegs=4000):
    c = Ctx(lits, tlo, thi)
    Y = None
    for k in range(-10, 60):
        y = SC * 2 ** k if k >= 0 else SC // 2 ** (-k)
        if c.tail(y):
            Y = y
            break
    if Y is None:
        return False, None, None, dict(why='tail')
    segs = []
    stack = [(0, Y, 0)]
    nq = 0
    while stack:
        a, b, d = stack.pop()
        if c.seg(a, b, False):
            segs.append((a, b, False))
        elif c.seg(a, b, True):
            segs.append((a, b, True))
            nq += 1
        else:
            if d >= maxdepth or b - a < 2 or len(segs) + len(stack) > maxsegs:
                return False, None, None, dict(why='split', at=[a / SC, b / SC], depth=d)
            m = (a + b) // 2
            stack.append((m, b, d + 1))
            stack.append((a, m, d + 1))
    segs.sort()
    out = [[b, tag] for (a, b, tag) in segs]
    ok = chkJC(lits, tlo, thi, 0, out)
    return ok, 0, out, dict(Y=Y / SC, nseg=len(out), nq=nq)


def tint(x, up):
    from fractions import Fraction as F
    q = F(x)
    return math.ceil(q * SC) if up else math.floor(q * SC)


def mode_chk(path):
    for ln in open(path):
        if not ln.strip():
            continue
        r = json.loads(ln)
        tlo = r['tlo80'] if 'tlo80' in r else tint(r['tlo'], False)
        thi = r['thi80'] if 'thi80' in r else tint(r['thi'], True)
        if 'segs' in r:
            ok = chkJC(r, tlo, thi, int(r.get('a0', 0)), [(int(b), bool(g)) for b, g in r['segs']])
            print(json.dumps(dict(key=r.get('key'), chkJC=ok)))
        else:
            ok, a0, segs, info = cover(r, tlo, thi)
            print(json.dumps(dict(key=r.get('key'), chkJC=ok, a0=a0, segs=segs, info=info)))


def mode_synth(secf, jt, prog, n, relrad, which):
    import mpmath as mp
    import eblab_rhoscreen_v1 as R
    mp.mp.dps = 50
    Fm = mp.mpf
    SLABS = {-1: (Fm(11) / 50, Fm(1147) / 5000), 0: (Fm(1147) / 5000, Fm(13) / 50), 1: (Fm(13) / 50, Fm(3) / 10),
             2: (Fm(3) / 10, Fm(2) / 5), 3: (Fm(2) / 5, Fm(1) / 2), 4: (Fm(1) / 2, Fm(7) / 10), 5: (Fm(7) / 10, Fm(999) / 1000),
             6: (Fm(999) / 1000, Fm(99999) / 100000)}
    R.init(prog, 1e4)
    O = R.G['prog']['outputs']; by = R.G['by']; L = R.G['prog']['labels']
    want = []
    for ln in open(jt):
        f = ln.rstrip('\n').split('\t')
        if f[0] == 'row':
            continue
        if which == 'z0' and f[2][:2] != 'z0':
            continue
        want.append((int(f[0]), int(f[1]), f[2]))
    want = want[:n]
    need = set(w[0] for w in want)
    rows = {}
    for i, ln in enumerate(open(secf)):
        if i in need:
            rows[i] = json.loads(ln)
    recs = {}
    for r in rows.values():
        key = (r['record'], int(r['line']))
        if key in recs:
            continue
        with open(r['record']) as fh:
            for q, x in enumerate(fh):
                if q == int(r['line']):
                    recs[key] = json.loads(x)
                    break
    for idx, k, b in want:
        row = rows[idx]
        rec = recs[(row['record'], int(row['line']))]
        pc = [mp.mpf(int(rec['pc'][0])), mp.mpf(int(rec['pc'][1]))]
        h = [mp.mpf(int(rec['h'][0])), mp.mpf(int(rec['h'][1]))]
        uc = [(mp.mpf(int(row['ubox'][0][q])) - pc[q]) / h[q] for q in (0, 1)]
        sg = int(row['sigma'])
        slo, shi = SLABS[k]
        s = (slo + shi) / 2
        t80 = int(mp.nint((1 / s) * SC))
        tq = mp.mpf(t80) / SC
        v = dict(R.run(R.G['base'], R.base_inputs(rec, sg, uc[0], uc[1])))
        v[L['t']] = mp.mpc(tq); v[L['I']] = mp.mpc(0, 1); v[L['W']] = R.W3
        v[L['AhW']] = mp.sqrt((1 + tq * tq) * (tq * tq + R.W3)); v[L['AhWb']] = mp.sqrt((1 + tq * tq) * (tq * tq + mp.conj(R.W3)))
        R.run(R.G['tail'], v)
        sa = 1 if b[2] == 'p' else -1
        Ah = sa * {'z0': mp.mpc(1 + tq * tq), 'z1': v[L['AhW']], 'z2': v[L['AhWb']]}[b[:2]]
        lits = dict(BN=J.lit_of(v[by[b[:3] + '_BN']], relrad), BD=J.lit_of(v[O['BD_' + b]], relrad),
                    M5=J.lit_of(v[54], relrad), Ah=J.lit_of(Ah, relrad), Z=J.lit_of(v[O['Z_' + b]], relrad),
                    Y11=J.lit_of(v[O['Y11_' + b]], relrad), N10=J.lit_of(v[O['N10_' + b]], relrad))
        ok, a0, segs, info = cover(lits, t80, t80)
        print(json.dumps(dict(key='%d/%d/%s' % (idx, k, b), tlo80=t80, thi80=t80, chkJC=ok, a0=a0, segs=segs, info=info,
                              **lits)))


if __name__ == '__main__':
    if sys.argv[1] == 'chk':
        mode_chk(sys.argv[2])
    else:
        mode_synth(sys.argv[2], sys.argv[3], sys.argv[4], int(sys.argv[5]), float(sys.argv[6]),
                   sys.argv[7] if len(sys.argv) > 7 else 'z0')
