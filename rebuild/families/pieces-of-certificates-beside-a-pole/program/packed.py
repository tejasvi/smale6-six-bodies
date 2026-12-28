"""The packed numbers of a root: the literal list `L` that stands in a certificate file.

A record gives one certificate: box (centre pc, half widths h, unit 2^-64), start values of the root and of the inverse matrix, radii, degrees, word length W.
numbers(records) gives the list of (real part, imaginary part, error of the real part, error of the imaginary part) for the eleven quantities
of the first certificate; several certificates of one root share the list, the errors are then the largest distance over all of them.
Everything is integer arithmetic, so the list is the same on every machine."""
import json
import os

import rows as C
import taylor as T

R_ = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'data', 'rows_pole_chart.json')))
PROG, OUT = [tuple(r) for r in R_['prog']], R_['out']
KITS = {}


def kits(W):
    if W not in KITS:
        KITS[W] = [T.mk_kit(g, 64, W) for g in range(13)]
    return KITS[W]


def quantities(r):
    pc, h = r['box']['pc'], r['box']['h']
    x0 = [tuple(v) for v in r['seed']['x0']]
    y0 = [[tuple(v) for v in w] for w in r['seed']['Y0']]
    o = r['orders']
    Ks = kits(int(r['kit']['W']))
    KR, KM, KC = Ks[o['gR']], Ks[o['gM']], Ks[o['cdeg']]
    X, Y = C.newton(Ks, 5, 6, o['cdeg'], o['ydeg'], pc, h, x0, y0, PROG, OUT)
    XR = [T.csan(KR, T.ccast(KC, KR, x)) for x in X]
    env = C.parEnv(KM, pc, h) + [T.caddErr(T.ccast(KR, KM, C.getD(XR, j, T.czero)), C.getD(r['radii']['rR'], j, 0), C.getD(r['radii']['rI'], j, 0)) for j in range(6)]
    return Ks[7], env[:11]


def numbers(records):
    K, E0 = quantities(records[0])
    base = [tuple(T.psan(K, T.PM(x.v, 0, 0)) for x in c) for c in E0]
    err = [[0, 0] for _ in E0]
    for i, r in enumerate(records):
        E = E0 if i == 0 else quantities(r)[1]
        for a, (c, b) in enumerate(zip(E, base)):
            for k in (0, 1):
                err[a][k] = max(err[a][k], T.mag1(K, T.psub(K, c[k], b[k])))
    return [(b[0].v, b[1].v, e[0], e[1]) for b, e in zip(base, err)]


def lean(L):
    q = lambda v: '(%s)' % v if v < 0 else '%s' % v  # noqa: E731
    return ',\n'.join('(%s, %s, %s, %s)' % (q(a), q(b), c, d) for a, b, c, d in L)
