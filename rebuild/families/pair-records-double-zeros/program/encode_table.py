#!/usr/bin/env python3
"""The way back: one certificate as the search wrote it (one JSON line) -> one line of a table.  Not needed to write the texts."""
import json
import lzma
import os
import sys
from fractions import Fraction as Fr
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import fixed_point as P  # noqa: E402
import pair_record as W  # noqa: E402
SC, N, NM = P.SC, P.N, P.NM


class NotInForm(Exception):
    pass


def need(c, w):
    if not c:
        raise NotInForm(w)


def where(r):
    """name of the parent cell, its box, and the place of the record in it"""
    c = [Fr(x) for x in r['cell']]
    sp, sb = r.get('split', [1, 1, 1]), r.get('sub', [0, 0, 0])
    box = []
    for k in range(3):
        d = c[2 * k + 1] - c[2 * k]
        lo = c[2 * k] - sb[k] * d
        box += [lo, lo + sp[k] * d]
    k = box[0] * 128
    need(k.denominator == 1 and sp[2] == 1 and sb[2] == 0, 'cell')
    name = '%sW%dQ%dT%d' % (r['slot'], int(k), int(round(float(box[2]) * 1000)), int(round(float(box[4]) * 100)))
    return name, [str(x) for x in box], [sp[0], sp[1], sb[0], sb[1], r['pair_idx'], r['a'], r['b']]


def terms(e):
    out, res = [], {}
    while e[0] == 'add':
        out.append(e[2])
        e = e[1]
    for t in [e] + out[::-1]:
        m = [0, 0, 0]
        while t[0] == 'mul':
            m[t[2][1][1]] += 1
            t = t[1]
        need(t[0] == 'cst', 'term')
        need(tuple(m) not in res, 'term twice')
        res[tuple(m)] = (t[1], t[2])
    return res


def encode(prog, r):
    D = r['D']
    name, box, rec = where(r)
    words, pc, h = W.box_of([Fr(x) for x in box], (rec[0], rec[1], 1), (rec[2], rec[3], 0))
    need(words == list(r['cell']) and pc == D['pc'][:3] and h == D['h'][:3] and D['n'] == N, 'box')
    v = [0] * W.NCOL
    odd = {}

    def store(k, xs):
        a, b = W.AT[k]
        need(len(xs) == b - a, k)
        v[a:b] = xs

    def off(x, T):
        u = P.unit(T)
        c = x - (P.near(T, u) << u)
        need(c & ((1 << u) - 1) == 0, 'last place')
        return c >> u
    store('root', D['cR'] + D['cI'])
    V, Y, DY, path, eta, scl = P.predict(prog, pc, h, D['cR'], D['cI'])
    store('V', [off(D['V'][a + k * N][t], V[a][t][k]) for a in range(N) for t in range(3) for k in (0, 1)])
    ys, zs = [], []
    for a in range(N):
        for b in range(N):
            for k in (0, 1):
                ys.append(off(D['Y'][a + k * N][b], Y[a][b][k]))
                u = P.unit(Y[a][b][k])
                for t in range(3):
                    x = D['Y1'][t][a + k * N][b]
                    if a in W.ZERO_ROWS and b > 1:
                        zs.append(x)
                        continue
                    m = round(x / SC / scl[t] * SC / 2 ** u)
                    if abs(m) < 1 << 53 and W.y1_from(m, u, scl[t]) == x:
                        zs.append(m - P.near(DY[t][a][b][k], u))
                    else:
                        odd[len(zs)] = x
                        zs.append(0)
    store('Y', ys)
    store('Y1', zs)
    qs = []
    for a in range(N):
        q = terms(r['Q'][a])
        need(all(sum(m) >= 2 for m in q) or r['Q'][a] == ['cst', 0, 0], 'shift')
        for m in range(4, NM):
            w = q.get(P.MON[m], (0, 0))
            qs += [off(w[0], path[a][0][m]), off(w[1], path[a][1][m])]
    store('Q', qs)
    d = r['disc']
    need(d['mode'] in W.MODES, 'mode')
    cT = terms(d['cT'])
    e0 = cT.get((0, 0, 0), (0, 0))
    if d['mode'] == 'zero':
        need(d['cT'] == ['cst', 0, 0], 'zero')
    else:
        es = []
        for m in range(NM):
            w = cT.get(P.MON[m], (0, 0))
            es += [off(w[0], eta[0][m]), off(w[1], eta[1][m])]
        store('eta', es)
    store('radii', D['rR'] + D['rI'])
    store('ell', r['ell'])
    ab = e0 if d['mode'] == 'linf' else (0, 0)
    need((d.get('a', 0), d.get('b', 0)) == ab, 'a b')
    store('disc', [d['d2'], d['m2'], d['rhoS'] - W.radius(d['mode'], d['d2'], d['m2'], *ab)])
    store('mode', [W.MODES.index(d['mode'])])
    mb = r['members']
    store('kills', [mb['P']['kc'], mb['M']['kc']])
    mid, wide = [], []
    for g, c0 in zip('PM', W.centres(D['cR'], D['cI'], e0)):
        for c in range(7):
            x = mb[g]['rect'][c]
            for k in (0, 1):
                lo, hi = x[2 * k], x[2 * k + 1]
                need((lo + hi) % 2 == 0, 'rectangle')
                mid.append((lo + hi) // 2 - c0[2 * c + k])
                wide.append((hi - lo) // 2)
    for j in range(14):
        wide[14 + j] -= wide[j]
    store('mid', mid)
    store('wide', wide)
    return name, box, rec, v, odd


def pack(text):
    return lzma.compress(text, format=lzma.FORMAT_XZ, filters=[{'id': lzma.FILTER_LZMA2, 'preset': 6 | lzma.PRESET_EXTREME, 'lc': 3, 'lp': 1, 'pb': 1}])


def write_cell(path, name, box, items):
    """items: (rec, v, odd)"""
    items = sorted(items, key=lambda x: (x[0][4], x[0][0], x[0][1], x[0][2], x[0][3]))
    head = {'cell': name, 'box': box, 'records': [x[0] for x in items],
            'odd': {str(i): {str(k): z for k, z in sorted(x[2].items())} for i, x in enumerate(items) if x[2]}}
    cols = [[W.zigzag(x[1][c]) for x in items] for c in range(W.NCOL)]
    wid = [(max(z).bit_length() + 7) // 8 for z in cols]
    out = bytearray(wid)
    for p in range(max(wid)):
        for c in range(W.NCOL):
            if wid[c] > p:
                out += bytes((z >> (8 * p)) & 255 for z in cols[c])
    with open(path, 'wb') as f:
        f.write(pack(json.dumps(head, separators=(',', ':')).encode() + b'\n' + out.hex().encode() + b'\n'))
    return len(out)
