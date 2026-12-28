import numpy as np
Q30, HQ, S40, M21 = 2 ** 30, 5368709, 2 ** 40, 2097152

def cen1(i): return 450971566 + i * 10737418
def cen2(j): return 268435456 + j * 10737418

# ---------------- exact integer checks ----------------
def up(z):
    x, y = abs(z[0]), abs(z[1])
    return x + (5 * y) // 12 + 1 if y <= x else y + (5 * x) // 12 + 1

def gadd(z, w): return (z[0] + w[0], z[1] + w[1])
def gsub(z, w): return (z[0] - w[0], z[1] - w[1])
def gmul(z, w): return (z[0] * w[0] - z[1] * w[1], z[0] * w[1] + z[1] * w[0])
def shr(z): return (z[0] // S40, z[1] // S40)

Z = (0, 0)

class AF:
    __slots__ = ('c', 'a', 'rem')

    def __init__(s, c, a0, a1, a2, rem=0):
        s.c, s.a, s.rem = c, (a0, a1, a2), rem

    def sl(s): return up(s.a[0]) + up(s.a[1]) + up(s.a[2])
    def hi(s): return up(s.c) + s.sl() + s.rem
    def low(s): return max(0, max(abs(s.c[0]), abs(s.c[1])) - (s.sl() + s.rem))
    def add(f, g): return AF(gadd(f.c, g.c), gadd(f.a[0], g.a[0]), gadd(f.a[1], g.a[1]), gadd(f.a[2], g.a[2]), f.rem + g.rem)
    def sub(f, g): return AF(gsub(f.c, g.c), gsub(f.a[0], g.a[0]), gsub(f.a[1], g.a[1]), gsub(f.a[2], g.a[2]), f.rem + g.rem)

    def mul(f, g):
        sf, sg = f.sl(), g.sl()
        r = (sf * sg + (up(f.c) + sf) * g.rem + (up(g.c) + sg) * f.rem + f.rem * g.rem) // S40 + 9
        return AF(shr(gmul(f.c, g.c)), *(shr(gadd(gmul(f.c, y), gmul(x, g.c))) for x, y in zip(f.a, g.a)), r)

def omC(l, h):
    t = (l + h) * 512
    d = t * t + 2 ** 80
    return ((t * t - 2 ** 80) * S40 // d, 2 * t * S40 * S40 // d)

def omS(l, h):
    t, w = (l + h) * 512, (h - l) * 512
    d = (t * t + 2 ** 80) // S40
    return (4 * t * w // d * S40 // d, 2 * ((2 ** 80 - t * t) // S40) * w // d * S40 // d)

def mdlT(l, h, s): return AF(((l + h) * 512, s * S40), Z, Z, ((h - l) * 512, 0))

def om_model(l, h):
    O = AF(omC(l, h), Z, Z, omS(l, h))
    return AF(O.c, Z, Z, O.a[2], O.mul(mdlT(l, h, -1)).sub(mdlT(l, h, 1)).hi())

def env(l1, h1, l2, h2, lT, hT):
    m1 = AF(((l1 + h1) * 512, 0), ((h1 - l1) * 512, 0), Z, Z)
    m2 = AF(((l2 + h2) * 512, 0), Z, ((h2 - l2) * 512, 0), Z)
    m3 = AF((S40 - (l1 + h1) * 512 - (l2 + h2) * 512, 0), (-(h1 - l1) * 512, 0), (-(h2 - l2) * 512, 0), Z)
    return m1, m2, m3.mul(m3).mul(m3), m1.mul(om_model(lT, hT))

def cen_model(t, l1, h1, l2, h2, lT, hT):
    A, B, C = l1 + h1 - 2 * t['m1c'], l2 + h2 - 2 * t['m2c'], lT + hT - 2 * t['Tc']
    u, g1, g2, gT = t['u'], t['g1'], t['g2'], t['gT']
    return AF((u[0] * 1024 + (g1[0] * A + g2[0] * B + gT[0] * C) // M21, u[1] * 1024 + (g1[1] * A + g2[1] * B + gT[1] * C) // M21),
              (g1[0] * (h1 - l1) // M21, g1[1] * (h1 - l1) // M21), (g2[0] * (h2 - l2) // M21, g2[1] * (h2 - l2) // M21),
              (gT[0] * (hT - lT) // M21, gT[1] * (hT - lT) // M21), 8)

def pval(e, r):
    m1, m2, C3, mo = e
    r2, G = r.mul(r), mo.add(m2.mul(r))
    return m1.mul(r2).add(m2).mul(G.mul(G)).add(C3.mul(r2))

def pder(e, r):
    m1, m2, C3, mo = e
    G = mo.add(m2.mul(r))
    return m1.mul(r).mul(G.mul(G)).add(m2.mul(m1.mul(r.mul(r)).add(m2).mul(G))).add(C3.mul(r))

def in_ok(t, c):
    return (t['m1c'] - t['hq'] <= c[0] and c[1] <= t['m1c'] + t['hq'] and t['m2c'] - t['hq'] <= c[2] and c[3] <= t['m2c'] + t['hq'] and
            t['Tc'] - t['dT'] <= c[4] and c[5] <= t['Tc'] + t['dT'])

def cell_ok(c, ts):

    if not all(in_ok(t, c) for t in ts):
        return 'in'
    e, rs = env(*c), [cen_model(t, *c) for t in ts]
    for k, (t, r) in enumerate(zip(ts, rs)):
        if not 4 * pval(e, r).hi() * Q30 < 2 * pder(e, r).low() * t['R']:
            return 'root%d' % k
    for p in range(4):
        for q in range(p + 1, 4):
            if not (ts[p]['R'] + ts[q]['R']) * 1024 <= rs[p].sub(rs[q]).low():
                return 'apart%d%d' % (p, q)
    return ''

def tube_in(C, B, c):
    return in_ok(B, c) and cen_model(C, *c).sub(cen_model(B, *c)).hi() + C['R'] * 1024 <= B['R'] * 1024

def out_ok(c): return 15 * c[1] < Q30 or 15 * c[3] < Q30 or Q30 < c[0] + 2 * c[2]

# ---------------- numerics ----------------
def roots_at(m1, m2, T):
    m3 = 1 - m1 - m2
    om = (T + 1j) / (T - 1j)
    return list(np.roots([m1 * m2 ** 2, 2 * m1 ** 2 * m2 * om, m1 ** 3 * om ** 2 + m2 ** 3 + m3 ** 3, 2 * m1 * m2 ** 2 * om, m1 ** 2 * m2 * om ** 2]))

def jets(c, order=None):

    m1, m2, T = (c[0] + c[1]) / 2 / Q30, (c[2] + c[3]) / 2 / Q30, (c[4] + c[5]) / 2 / Q30
    om, dom, m3 = (T + 1j) / (T - 1j), -2j / (T - 1j) ** 2, 1 - m1 - m2
    rs = roots_at(m1, m2, T)
    if order is not None:
        out = []
        for p in order:
            out.append(rs.pop(min(range(len(rs)), key=lambda q: abs(rs[q] - p))))
        rs = out
    gs = []
    for r in rs:
        for _ in range(4):
            F, G = m1 * r * r + m2, m1 * om + m2 * r
            r = r - (F * G * G + m3 ** 3 * r * r) / (2 * m1 * r * G * G + 2 * m2 * F * G + 2 * m3 ** 3 * r)
        F, G = m1 * r * r + m2, m1 * om + m2 * r
        Pr = 2 * m1 * r * G * G + 2 * m2 * F * G + 2 * m3 ** 3 * r
        gs.append((r, -(r * r * G * G + 2 * F * G * om - 3 * m3 ** 2 * r * r) / Pr, -(G * G + 2 * F * G * r - 3 * m3 ** 2 * r * r) / Pr,
                   -2 * F * G * m1 * dom / Pr))
    return gs

def sep_low(c, gs, k):

    H = [(c[1] - c[0]) / 2 / Q30, (c[3] - c[2]) / 2 / Q30, (c[5] - c[4]) / 2 / Q30]
    return min(abs(gs[k][0] - s[0]) - sum(abs(gs[k][n + 1] - s[n + 1]) * H[n] for n in range(3)) for q, s in enumerate(gs) if q != k)

def tube_at(c, g, R):
    rd = lambda z: (int(round(z.real * Q30)), int(round(z.imag * Q30)))
    a, b, t = (c[0] + c[1]) // 2, (c[2] + c[3]) // 2, (c[4] + c[5]) // 2
    return dict(m1c=a, m2c=b, hq=max(c[1] - a, a - c[0], c[3] - b, b - c[2]), Tc=t, dT=max(c[5] - t, t - c[4]), u=rd(g[0]), g1=rd(g[1]),
                g2=rd(g[2]), gT=rd(g[3]), R=int(R))

def tile_of(cell5, u=None, absa=None, fr=0.245):

    m1c, m2c, hq, T0, T1 = cell5
    c = (m1c - hq, m1c + hq, m2c - hq, m2c + hq, T0, T1)
    gs = jets(c)
    if u is not None:
        d = sorted((abs(g[0] - u), k) for k, g in enumerate(gs))
    else:
        d = sorted((abs(abs(g[0]) ** 2 - absa) / absa, k) for k, g in enumerate(gs))
    amb = d[1][0] < 3 * d[0][0] + 1e-9
    k = d[0][1]
    t = tube_at(c, gs[k], max(1, fr * sep_low(c, gs, k) * Q30))
    t.update(m1c=m1c, m2c=m2c, hq=hq)
    return t, dict(root=k, miss=d[0][0], ambiguous=amb, u=gs[k][0])

def narrow_tubes(c, order=None, cap=0.2):

    gs = jets(c, order)
    e = env(*c)
    ts = []
    for k, g in enumerate(gs):
        t = tube_at(c, g, 1)
        r = cen_model(t, *c)
        lo = 2 * pder(e, r).low()
        if lo <= 0:
            return None, gs, 'der%d' % k
        t['R'] = int(1.05 * (4 * pval(e, r).hi() * Q30 // lo)) + 4
        s = sep_low(c, gs, k)
        if s <= 0 or t['R'] > cap * s * Q30:
            return None, gs, 'wide%d' % k
        ts.append(t)
    w = cell_ok(c, ts)
    return (None if w else ts), gs, w

# ---------------- one numbering of tiles for a whole tree (added 2026-12-22, same functions above unchanged) ----------------
def box6(t): return (t['m1c'] - t['hq'], t['m1c'] + t['hq'], t['m2c'] - t['hq'], t['m2c'] + t['hq'], t['Tc'] - t['dT'], t['Tc'] + t['dT'])

def incl_ok(B, A):

    c = box6(B)
    return in_ok(A, c) and cen_model(B, *c).sub(cen_model(A, *c)).hi() + B['R'] * 1024 <= A['R'] * 1024

def child_tile(A, cell5, u=None, absa=None, fr=0.245):

    t, info = tile_of(cell5, u=u, absa=absa, fr=fr)
    d = cen_model(t, *box6(t)).sub(cen_model(A, *box6(t))).hi()
    t['R'] = min(t['R'], (A['R'] * 1024 - d) // 1024)
    return t, info

def tiles_of_tree(nodes, fr=0.245, getu=None):

    by = {n['id']: n for n in nodes}
    par = set(n['par'] for n in nodes)
    cen, up_, out = {}, {}, {}
    for n in sorted(nodes, key=lambda n: n['id']):
        i, p, cell = n['id'], n['par'], tuple(n['cell'])
        c = (cell[0] - cell[2], cell[0] + cell[2], cell[1] - cell[2], cell[1] + cell[2], cell[3], cell[4])
        gs = jets(c)
        if getu:
            u = getu(n)
        else:
            tol = 3e-4
            cand = [g[0] for g in gs if abs(abs(g[0]) ** 2 - n['a'][0]) < tol * n['a'][0] + 1e-6]
            if not cand:
                raise ValueError('node %s: no root with |a| = %s' % (i, n['a'][0]))
            if p in cen:
                q = cen_model(cen[p], *c).c
                hint = complex(q[0], q[1]) / S40
                cand.sort(key=lambda v: abs(v - hint))
            elif len(cand) > 1:
                raise ValueError('top node %s: %d roots with the same |a|, give getu' % (i, len(cand)))
            u = cand[0]
        t, info = tile_of(cell, u=u, fr=fr)
        cen[i] = t
        a = p if p in out else up_.get(p)
        up_[i] = a
        if not n['closed'] and i in par:
            continue
        t = dict(t)
        if a is not None:
            d = cen_model(t, *box6(t)).sub(cen_model(out[a], *box6(t))).hi()
            t['R'] = min(t['R'], (out[a]['R'] * 1024 - d) // 1024)
            if t['R'] <= 0 or not incl_ok(t, out[a]):
                raise ValueError('node %s does not fit below node %s (R %d)' % (i, a, t['R']))
        t['above'] = a
        out[i] = t
    return out
