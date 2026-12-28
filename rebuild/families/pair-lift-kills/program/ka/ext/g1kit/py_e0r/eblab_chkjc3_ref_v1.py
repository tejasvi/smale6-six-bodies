#!/usr/bin/env python3
""
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import eblab_chkj_ref_v1 as J  # noqa: E402
import eblab_chkjc_ref_v1 as JC  # noqa: E402

SC = J.SC
cmul, cadd, csub, cube, rect = J.cmul, J.cadd, J.csub, J.cube, J.rect


def jQ3(M5, T, X, Z, Y, N, N0):
    t1 = cmul(cmul(Z, cube(M5)), cube(X))
    t2 = cmul(cmul(cmul(T, T), Y), cmul(cmul(M5, M5), cmul(X, X)))
    t3 = cmul(cmul(cmul(cmul(T, T), cmul(T, T)), N), cmul(M5, X))
    t4 = cmul(cmul(cube(T), cube(T)), N0)
    return cadd(cadd(csub(t1, t2), t3), t4)


class Ctx3:
    def __init__(self, lits, tlo, thi):
        self.BN, self.BD, self.M5, self.Ah, self.Z, self.Y, self.N, self.N0 = (rect(lits[k]) for k in
                                                                               ('BN', 'BD', 'M5', 'Ah', 'Z', 'Y11', 'N10', 'N00'))
        self.T = ((tlo, thi), (0, 0))

    def seg(self, a, b, tag):
        X = ((a, b), (0, 0))
        if tag:
            return JC.rectEx(jQ3(self.M5, self.T, X, self.Z, self.Y, self.N, self.N0))
        return JC.rectEx(JC.jV(self.BN, self.BD, self.M5, self.Ah, self.T, X))

    def tail(self, Yv):
        X = ((Yv, Yv), (0, 0))
        return Yv > 0 and JC.jC(self.Ah, self.T, X)[0][0] > 0 and JC.jV(self.BN, self.BD, self.M5, self.Ah, self.T, X)[0][0] > 0


def chkJC3(lits, tlo, thi, a0, segs):
    c = Ctx3(lits, tlo, thi)
    if not a0 <= 0:
        return False
    a = a0
    for b, tag in segs:
        if not (a < b and c.seg(a, b, bool(tag))):
            return False
        a = b
    return c.tail(a)


def cover3(lits, tlo, thi, maxdepth=60, maxsegs=4000):
    c = Ctx3(lits, tlo, thi)
    Yv = None
    for k in range(-10, 60):
        y = SC * 2 ** k if k >= 0 else SC // 2 ** (-k)
        if c.tail(y):
            Yv = y
            break
    if Yv is None:
        return False, None, None, dict(why='tail')
    segs, stack, nq = [], [(0, Yv, 0)], 0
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
    ok = chkJC3(lits, tlo, thi, 0, out)
    return ok, 0, out, dict(Y=Yv / SC, nseg=len(out), nq=nq)


def mode_chk(path):
    n = npass = 0
    for line in open(path):
        if not line.strip():
            continue
        r = json.loads(line)
        n += 1
        if 'segs' in r:
            ok = chkJC3(r, int(r['tlo80']), int(r['thi80']), int(r.get('a0', 0)), r['segs'])
            info = {}
        else:
            ok, _a0, segs, info = cover3(r, int(r['tlo80']), int(r['thi80']))
            if ok:
                info['segs'] = segs
        npass += bool(ok)
        print(json.dumps(dict(id=r.get('id', n), ok=bool(ok), **info)))
    print('rows %d pass %d' % (n, npass), file=sys.stderr)


if __name__ == '__main__':
    if len(sys.argv) >= 3 and sys.argv[1] == 'chk':
        mode_chk(sys.argv[2])
    else:
        print(__doc__)
