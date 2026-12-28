import sys
import json
sys.dont_write_bytecode = True
sys.setrecursionlimit(1000000)
SC = 2 ** 80
KONE = ["cst", SC, 0]


def powCE(v, n):
    e = KONE
    for _ in range(n):
        e = ["mul", ["var", v], e]
    return e


def cpowCE(v, n):
    e = KONE
    for _ in range(n):
        e = ["mul", ["conj", ["var", v]], e]
    return e


def padCE(v, i, j, c):
    return ["mul", ["mul", powCE(v, i), cpowCE(v, j)], c]


def clear1(v, t):
    h = t[0]
    if h == "cst":
        return (t, 0, 0)
    if h == "var":
        return (KONE, 1, 0) if t[1] == v else (t, 0, 0)
    if h in ("add", "sub"):
        c1, a1, b1 = clear1(v, t[1])
        c2, a2, b2 = clear1(v, t[2])
        A, B = max(a1, a2), max(b1, b2)
        return ([h, padCE(v, A - a1, B - b1, c1), padCE(v, A - a2, B - b2, c2)], A, B)
    if h == "mul":
        c1, a1, b1 = clear1(v, t[1])
        c2, a2, b2 = clear1(v, t[2])
        return (["mul", c1, c2], a1 + a2, b1 + b2)
    if h == "neg":
        c1, a1, b1 = clear1(v, t[1])
        return (["neg", c1], a1, b1)
    c1, a1, b1 = clear1(v, t[1])
    return (["conj", c1], b1, a1)


def killIgen(vs, t):
    rs = []
    cur = t
    for v in vs:
        r = clear1(v, cur)
        rs.append((v, r))
        cur = r[0]
    inner = cur
    for v, r in reversed(rs):
        m = max(r[1], r[2])
        inner = padCE(v, m - r[1] + 1, m - r[2] + 1, inner)
    return inner, [max(r[1], r[2]) for _, r in rs]


def killI_unused(v1, v2, v3, t):
    r1 = clear1(v1, t)
    r2 = clear1(v2, r1[0])
    r3 = clear1(v3, r2[0])

    def pad(v, r, inner):
        m = max(r[1], r[2])
        return padCE(v, m - r[1] + 1, m - r[2] + 1, inner)
    return pad(v1, r1, pad(v2, r2, pad(v3, r3, r3[0]))), [max(r1[1], r1[2]), max(r2[1], r2[2]), max(r3[1], r3[2])]


def rowgen(vs, t):
    cur, ds = t, []
    for v in vs:
        r = clear1(v, cur)
        assert r[2] == 0, 'conj in a row'
        ds.append(r[1])
        cur = r[0]
    return cur, ds


def row3_unused(v1, v2, v3, t):
    r1 = clear1(v1, t)
    r2 = clear1(v2, r1[0])
    r3 = clear1(v3, r2[0])
    assert r1[2] == 0 and r2[2] == 0 and r3[2] == 0, 'conj in a row'
    return r3[0], [r1[1], r2[1], r3[1]]


def main():
    gin, key, out = sys.argv[1:4]
    vs = [int(x) for x in sys.argv[4].split(',')] if len(sys.argv) > 4 else [5, 6]
    G = json.load(open(gin))
    spec = G['kinds'][key]
    rows, rdeg = [], []
    for r in spec['rows']:
        t, d = rowgen(vs, r)
        rows.append(t)
        rdeg.append(d)
    kills, kdeg = {}, {}
    for kid, e in spec['kills'].items():
        t, m = killIgen(vs, e)
        kills[kid] = t
        kdeg[kid] = m
    eL = ['var', vs[0]]
    for v in vs[1:]:
        eL = ['mul', eL, ['var', v]]
    kind = {'rows': rows, 'kills': kills, 'ex': ['var', 5], 'ey': ['var', 6], 'nzx': [['var', v] for v in vs if v not in (5, 6)], 'eL': eL, 'sg': spec.get('sg', []),
            'row_deg': rdeg, 'kill_m': kdeg, 'slots': [v - 3 for v in vs], 'form': 'Lean-exact clear1 chain + guard pads over vars %s' % vs}
    with open(out, 'x') as fo:
        json.dump({'k': G['k'], 'n': G['n'], 'format': 'npamh_invlean_v1 TEST trees (Lean-exact NPTL1.IK forms)', 'source': gin,
                   'kinds': {key: kind}}, fo)
    print('WROTE', out, 'row_deg', rdeg, 'kill m', kdeg)


if __name__ == '__main__':
    main()
