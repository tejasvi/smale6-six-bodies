#!/usr/bin/env python3
""
import glob, gzip, itertools, json, math, sys, time
import flint
from flint import arb, acb
flint.ctx.prec = 160
G = '/pair-lift-kit/src/'
T64 = arb(2) ** 64
I = acb(0, 1)
up = lambda x: arb(x.abs_upper())


class A:
    """c + sum l_a e_a + r (|e_a| <= 1)"""
    __slots__ = ('c', 'l', 'r')

    def __init__(s, c, l=(acb(0),) * 3, r=arb(0)):
        s.c, s.l, s.r = acb(c), l, r

    def lin(s):
        return up(s.l[0]) + up(s.l[1]) + up(s.l[2])

    def __add__(s, o):
        o = o if isinstance(o, A) else A(o)
        return A(s.c + o.c, tuple(a + b for a, b in zip(s.l, o.l)), up(s.r + o.r))
    __radd__ = __add__

    def __neg__(s):
        return A(-s.c, tuple(-a for a in s.l), s.r)

    def __sub__(s, o):
        return s + (-(o if isinstance(o, A) else A(o)))

    def __rsub__(s, o):
        return -s + o

    def __mul__(s, o):
        o = o if isinstance(o, A) else A(o)
        n1, n2 = s.lin(), o.lin()
        return A(s.c * o.c, tuple(s.c * b + o.c * a for a, b in zip(s.l, o.l)), up(up(s.c) * o.r + up(o.c) * s.r + (n1 + s.r) * (n2 + o.r)))
    __rmul__ = __mul__

    def inv(s):
        lo = arb(s.c.abs_lower())
        if not lo > 0:
            raise ZeroDivisionError
        w = up((s.lin() + s.r) / lo)
        if not w < 1:
            raise ZeroDivisionError
        i = 1 / s.c
        return A(i, tuple(-a * i * i for a in s.l), up(s.r / lo ** 2 + w ** 2 / (1 - w) / lo))

    def sqrt(s):
        """principal at the centre, continuous on the box: sqrt(c) sqrt(1 + w), |sqrt(1+w) - 1 - w/2| <= |w|^2 / 2 for |w| < 1"""
        lo = arb(s.c.abs_lower())
        w = up((s.lin() + s.r) / lo)
        if not w < 1:
            raise ZeroDivisionError
        q = s.c.sqrt()
        i = q / s.c / 2
        return A(q, tuple(a * i for a in s.l), up(up(i) * s.r + up(q) * w ** 2 / 2))

    def rad(s):
        return up(s.lin() + s.r)

    def hi(s):
        return up(s.c) + s.rad()

    def lo(s):
        return arb(s.c.abs_lower()) - s.rad()

    def im(s):
        """interval (centre, radius) of the imaginary part, with the linear terms taken in the imaginary direction"""
        return s.c.imag, up(sum((abs(a.imag) for a in s.l), arb(0)) + s.r)

    def re(s):
        return s.c.real, up(sum((abs(a.real) for a in s.l), arb(0)) + s.r)


def sgn(cr):
    c, r = cr
    return 1 if c - r > 0 else (-1 if c + r < 0 else 0)


def monos(D):
    return [(d - i, i - j, j) for d in range(D + 1) for i in range(d + 1) for j in range(i + 1)]


class Rec:
    def __init__(s, rec):
        s.te, s.sg = rec['te'], rec['sg']
        s.pc, s.h = [arb(v) / T64 for v in rec['box']['pc'][:3]], [arb(v) / T64 for v in rec['box']['h'][:3]]
        ms = monos(rec['orders']['cdeg'])
        s.P = []
        for k in range(6):
            re_, im_ = rec['centre'][k]
            assert len(re_) == len(ms), (len(re_), len(ms))
            s.P.append([(m, acb(arb(int(a)), arb(int(b))) / T64) for m, a, b in zip(ms, re_, im_) if a or b])
        s.rad = [up(acb(arb(a), arb(b)) / T64) for a, b in zip(rec['radii']['rR'], rec['radii']['rI'])]

    def z(s, c, w):
        """root polynomials recentred exactly at c with half-widths w (units of the record box)"""
        pw = [[arb(1)] for _ in range(3)]
        for a in range(3):
            for _ in range(8):
                pw[a].append(pw[a][-1] * c[a])
        ab = [[up(acb(abs(c[a]) + w[a])) ** n for n in range(9)] for a in range(3)]
        out = []
        for k in range(6):
            c0, l, r = acb(0), [acb(0)] * 3, s.rad[k]
            for m, co in s.P[k]:
                v = [pw[a][m[a]] for a in range(3)]
                d = [m[a] * pw[a][m[a] - 1] * w[a] if m[a] else arb(0) for a in range(3)]
                c0 += co * v[0] * v[1] * v[2]
                g = (d[0] * v[1] * v[2], v[0] * d[1] * v[2], v[0] * v[1] * d[2])
                for a in range(3):
                    l[a] += co * g[a]
                if sum(m) >= 2:
                    q = ab[0][m[0]] * ab[1][m[1]] * ab[2][m[2]] - abs(v[0] * v[1] * v[2]) - sum(abs(x) for x in g)
                    r = up(r + up(co) * arb(max(0.0, 0.0)) + up(co) * up(q))
            out.append(A(c0, tuple(l), r))
        return out

    def quant(s, c, w):
        e = lambda a: tuple(acb(s.h[a] * w[a]) if b == a else acb(0) for b in range(3))
        r2, r3, sv = (A(acb(s.pc[a] + s.h[a] * c[a]), e(a)) for a in range(3))
        a2, ep, ph, lm, r13, r23 = s.z(c, w)
        t = sv * sv * sv
        cc = 1 - t * I
        PP = (1 + t * I) + r2 * a2 * cc
        a3 = -(PP * (cc * r3).inv())
        d25 = a2 * (ep + 1) * s.te
        d35 = a3 * (ph + 1) * s.sg
        d12 = lm.sqrt().inv()
        d13, d23 = d12 * r13.inv(), d12 * r23.inv()
        return r2, r3, sv, a2, a3, d25, d35, d12, d13, d23


def cube(x):
    return x * x * x


def block(q, lift):
    """lam (two ways), S1, Eh for the lift"""
    r2, r3, sv, a2, a3, d25, d35, d12, d13, d23 = q
    if lift == 'B':
        d12, d13, d23 = -d12, -d13, -d23
    e2, e3 = a2 * a2, a3 * a3
    c2, c3 = cube(d25), cube(d35)
    x2, x3 = e2.inv(), e3.inv()
    c12, c13 = cube(d12), cube(d13)
    S1 = r2 * c12 * (1 - x2) + r3 * c13 * (1 - x3)
    Eh = 1 + r2 * (d25 * d25).inv() + r3 * (d35 * d35).inv()
    A1 = (c3 - 1) * c12 * (e2 - 1) + (1 - c2) * c13 * (e3 - 1)
    A2 = (c2 - c3) * c12 * (1 - e2) + (1 - c2) * cube(d23) * (e3 - e2)
    return dict(m=((c2 - 1) * (c2 - c3), (c2 - 1) * (c3 - 1) * e2, (c2 - 1) * (1 - c2) * e3, A1 - A2), D=A1 * c2 - A2, S1=S1, Eh=Eh)


def test(R, c, w, lift):
    q = R.quant(c, w)
    b = block(q, lift)
    r2, r3 = q[0], q[1]
    lam = b['m'][0] * b['m'][3].inv()
    if sgn(lam.im()) or sgn(lam.re()) < 0:
        return 'MU', None
    R1, ee = 1 + r2 + r3, r2 + r3 + r2 * r3
    T = 1 + lam * b['S1']
    lo = (R1 + lam * ee).lo()
    if not lo > 0:
        return 'open', 'lo'
    hol = (1 + lam * R1).hi() * b['Eh'].hi() ** 3 * T.hi() ** 2 / lo ** 3
    if not hol < 1:
        return 'open', 'hol'
    if sgn((cube(lam * b['Eh']) * T * T).im()):
        return 'RAY', float(hol)
    return 'open', 'ray'


def point(R, c, lift):
    q = R.quant(c, [arb(0)] * 3)
    b = block(q, lift)
    m1, m2, m3, m5 = b['m']
    r2, r3 = q[0], q[1]
    f = lambda x: complex(x.c)
    D, M1, M2, M3, M5 = f(b['D']), f(m1), f(m2), f(m3), f(m5)
    lam = M1 / M5
    E = M1 + M2 / f(q[5]) ** 2 + M3 / f(q[6]) ** 2
    S, s = M1 + M2 + M3 + M5, M1 * M2 + M1 * M3 + M1 * M5 + M2 * M3 + M2 * M5 + M3 * M5
    ray, hol = E ** 3 * D ** 2 / M5 ** 5, abs(S) * abs(E) ** 3 * abs(D) ** 2 / abs(s) ** 3
    T = 1 + lam * f(b['S1'])
    ray2 = lam ** 3 * f(b['Eh']) ** 3 * T ** 2
    return dict(lam=[lam.real, lam.imag], ang_lam=math.degrees(math.atan2(lam.imag, lam.real)), hol=hol, ang_ray=math.degrees(math.atan2(ray.imag, ray.real)),
                chk=[abs(M2 / M1 / f(r2) - 1), abs(M3 / M1 / f(r3) - 1), abs(M5 / D * T - 1), abs(ray2 / ray - 1)], a2=abs(f(q[3])), Eh=[f(b['Eh']).real, f(b['Eh']).imag])


def leafbox(path):
    c, w = [arb(0)] * 3, [arb(1)] * 3
    for a, hi in path:
        w[a] = w[a] / 2
        c[a] = c[a] + w[a] if hi else c[a] - w[a]
    return c, w


def loadjobs():
    J = {}
    for fn in ('JOBS.jsonl', 'JOBS_ADD.jsonl'):
        for l in open(G + 's16/nopos/jobs_v1/' + fn):
            k = l[:60].split('"job": "')[1].split('"')[0] if '"job": "' in l[:60] else json.loads(l)['job']
            J[k] = l
    return J


def rows():
    out = []
    for l in gzip.open(G + 's16/out/nopos/HARD_CLASS_v2.tsv.gz', 'rt'):
        f = l.rstrip('\n').split('\t')
        if f[0] == 'm8m1':
            out.append((f[1], f[8], [x[0] for x in json.loads(f[14])]))
    for l in open(G + 's16/out/nopos/HARD_CLASS_v1.tsv'):
        f = l.rstrip('\n').split('\t')
        if f[0] in ('n1_1416', 'n1_1800'):
            out.append((f[0], f[4], json.loads(f[6])))
    return out


def main():
    outp, sh, ns, smax = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    J, RW = loadjobs(), rows()
    with open(outp, 'w') as fo:
        for i, (job, lift, leaves) in enumerate(RW):
            if i % ns != sh:
                continue
            j = json.loads(J[job])
            rec = j['record']
            assert j['census']['pc'] == rec['box']['pc'] and j['census']['h'] == rec['box']['h'], 'census box differs'
            R, t0 = Rec(rec), time.time()
            for n, path in enumerate(leaves):
                c, w = leafbox(path)
                pts = [point(R, c, lift)] + [point(R, [c[a] + w[a] * e[a] for a in range(3)], lift) for e in itertools.product((-1, 1), repeat=3)]
                # rigorous: adaptive bisection of the leaf
                st, res = [(c, w, 0)], {}
                why = {}
                while st:
                    cc, ww, k = st.pop()
                    try:
                        r, y = test(R, cc, ww, lift)
                    except ZeroDivisionError:
                        r, y = 'open', 'div'
                    if r != 'open':
                        res[r] = res.get(r, 0) + 1
                    elif k < smax:
                        a = max(range(3), key=lambda a: ww[a] * [1, 1, 0.25][a])
                        for e in (-1, 1):
                            c2, w2 = list(cc), list(ww)
                            w2[a] = w2[a] / 2
                            c2[a] = c2[a] + e * w2[a]
                            st.append((c2, w2, k + 1))
                    else:
                        why[y] = why.get(y, 0) + 1
                        if sum(why.values()) >= 200:
                            break
                fo.write(json.dumps(dict(job=job, lift=lift, leaf=n, pts=pts, res=res, open=why, closed=not why, sec=round(time.time() - t0, 1))) + '\n')
                fo.flush()


if __name__ == '__main__':
    main()
