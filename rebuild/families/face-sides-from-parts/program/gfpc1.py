"""one of the programs behind write_sides.py; README.md says what they do"""
import io, json, os, re, runpy, sys, time
from fractions import Fraction as Fr
from math import comb

ARGS = sys.argv[1:]
EXT = os.environ['FEXT']
os.environ.setdefault('PK2FAST', EXT + '/pk2fast_sp1')
os.environ['ROWSDIR'] = ARGS[2]
PK = os.environ['PK2FAST']
sys.argv = [sys.argv[0], 'seg', 'x', '/dev/null', '1', '0']
sys.path.insert(0, EXT + '/py')
sys.path.insert(0, PK)
from dp15_v1 import *
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import hp_kernel_v2 as HK
import kernel_floor_v1 as KF
import emit_lean_v4 as E4
exec(open(os.path.join(HERE, 'c1pl_parthelpers_v1.py')).read())
D0 = int(os.environ.get('TRUNC', '6') or 0)
AXL = {'s': 0, 'c': 1, 'x': 2}
TWO64 = 1 << 64
RXCH = re.compile(r'^open PK2\.(ChartSX(?:Mx2|Mix1|Mix3)FE[0-9pm]+(?:E[0-9pm]+)?V1)\b', re.M)

def enc(dg):
    return sum((2 * abs(v) + (1 if v < 0 else 0)) << (96 * n) for n, v in enumerate(dg))

def lst(L):
    return '[' + ', '.join(str(v) for v in L) + ']'

def prl(ts):
    ix = {t: i for i, t in enumerate(ts)}
    o = []
    for t in ts[4:]:
        a = 0 if t[0] else 1 if t[1] else 2
        q = list(t)
        q[a] -= 1
        o.append((ix[tuple(q)], 1 + a))
    return o

def tdt(nm, bi, ts, cen, rin):
    return 'def %s : TD := { c0 := (%d), g0 := (%d), c1 := (%d), g1 := (%d), c2 := (%d), g2 := (%d), wd := 96, ts := %s, cen := [%s], rin := %s }' % (
        (nm,) + tuple(bi) + (lst(ts), ', '.join('[(%d, %d)]' % tuple(p) for p in cen), lst(rin)))

def sub_box(path):

    m, h = [0, 0, 0], [TWO64] * 3
    for i in range(0, len(path), 2):
        a, up = AXL[path[i]], path[i + 1] == '1'
        assert h[a] % 2 == 0
        h[a] //= 2
        m[a] += h[a] if up else -h[a]
    return m, h

def reexpand(poly, ts, m, h):

    mu = [Fr(m[b], TWO64) for b in range(3)]
    eta = [Fr(h[b], TWO64) for b in range(3)]
    out = {}
    for t, d in zip(ts, poly):
        if not d:
            continue

        terms = [{}]
        for b in range(3):
            nt = []
            for k in range(t[b] + 1):
                nt.append((k, comb(t[b], k) * mu[b] ** (t[b] - k) * eta[b] ** k))
            terms.append(nt)
        for k0, f0 in terms[1]:
            for k1, f1 in terms[2]:
                for k2, f2 in terms[3]:
                    key = (k0, k1, k2)
                    out[key] = out.get(key, Fr(0)) + d * f0 * f1 * f2
    return out

def face_tube(segf):
    src = open(segf).read()
    pol, rin, box = G.parse(src)
    ts0 = [tuple(t) for t in G.lean_list(src, 'ts6')]
    cen0 = [tuple([pol[j][q].get(t, 0) for t in ts0] for q in (0, 1)) for j in range(6)]
    mk = re.search(r"genvR2 (K[0-9]+)", src)
    ch = RXCH.search(src).group(1)
    return pol, box, dict(cen=cen0, ts=ts0, rin=[int(v) for v in rin], box=[v for b in box for v in b], kit0=mk.group(1) if mk else '?', chart=ch)

def floor_sub(D0q, rin0, mul=1.05):

    def f(cen):
        o = []
        for q in (0, 1):
            for j in range(6):
                a, b = cen[j][q], D0q[j][q]
                l1 = sum(abs(Fr(a.get(t, 0)) - b.get(t, Fr(0))) for t in set(a) | set(b))
                o.append(int(-(-(l1 + rin0[6 * q + j]) * Fr(mul).limit_denominator(100) // 1)) + 2)
        return o
    return f
