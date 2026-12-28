"""Tubes of a path over the slabs of c."""
import sys, os, json, re, math
from fractions import Fraction as Fr
S = 1 << 128

def slabs(spd):
    pts = set()
    for d in range(-4, 3):
        for i in range(spd):
            pts.add(round(Fr(10) ** d * Fr(10 ** (i / spd)).limit_denominator(10 ** 12) * S))
    for c in ('1/10000', '1/1000', '1/100', '1/10', '1', '2', '10', '100', '1000'):
        pts.add(round(Fr(c) * S))
    xs = sorted((p for p in pts if round(Fr(1, 10000) * S) <= p <= 1000 * S))
    assert all((a < b for a, b in zip(xs, xs[1:])))
    return xs

def load(d):
    return [json.loads(l) for l in open(os.path.join(d, 'boxes.jsonl'))]

def path_tubes(chain_dirs, XS):
    import bisect
    boxes = []
    for d in chain_dirs:
        boxes += load(d)
    tubes = {}
    ranges = []
    M = len(XS) - 1
    for b in boxes:
        cg, h, H = (b['cg'], b['hN'], b['H'])
        ns = len(H)
        w = 2 * h // ns
        assert w * ns == 2 * h
        lo, hi = (cg - h, cg + h)
        jl = next((j for j in range(M) if XS[j + 1] >= lo)) if XS[-1] >= lo else M
        jh = max((j for j in range(M) if XS[j] <= hi), default=-1)
        ranges.append((jl, jh))
        for s in range(ns):
            slo, shi = (cg - h + s * w, cg - h + (s + 1) * w)
            for j in range(max(jl, 0), min(jh, M - 1) + 1):
                if slo <= XS[j + 1] and XS[j] <= shi:
                    rows = tubes.setdefault(j, [[None, None] for _ in H[s]])
                    for l, (cen, rad) in enumerate(H[s]):
                        a, z = (cen - rad, cen + rad)
                        if rows[l][0] is None or a < rows[l][0]:
                            rows[l][0] = a
                        if rows[l][1] is None or z > rows[l][1]:
                            rows[l][1] = z
    return (boxes, tubes, ranges)

def to_cr(rows):
    out = []
    for a, z in rows:
        c = (a + z) // 2
        r = (z - a + 1) // 2 + 1
        assert c - r <= a and z <= c + r
        out.append([c, r])
    return out

def mirror(rows_cr, nx):
    return [[-c, r] if l >= nx else [c, r] for l, (c, r) in enumerate(rows_cr)]

def sep(a, b):
    return any((ra + rb < abs(ca - cb) for (ca, ra), (cb, rb) in zip(a, b)))

def sweep(items, k):
    L = sorted(items, key=lambda it: it[1][k][0] - it[1][k][1])
    bad = []
    for i, (na, a) in enumerate(L):
        hi_a = a[k][0] + a[k][1]
        for nb, b in L[i + 1:]:
            if b[k][0] - b[k][1] > hi_a:
                break
            if not sep(a, b):
                bad.append((na, nb))
    return bad
if __name__ == '__main__':
    SPD, D = (int(sys.argv[1]), sys.argv[2])
    XS = slabs(SPD)
    rows = sorted(set((int(m.group(1)) for m in (re.match('r(\\d+)_x1r_(up|dn)$', nm) for nm in os.listdir(D)) if m)))
    paths = {}
    for r in rows:
        ds = [os.path.join(D, 'r%d_x1r_%s' % (r, leg)) for leg in ('up', 'dn')]
        if all((os.path.exists(os.path.join(d, 'boxes.jsonl')) for d in ds)):
            paths[r] = path_tubes(ds, XS)
    print('slabs', len(XS) - 1, 'paths', len(paths))
    nx = 11
    kind = {}
    for l in open('reps.txt'):
        if l.startswith('#'):
            continue
        k_, t_ = l.split()
        kind[int(k_)] = t_
        if t_.startswith('pair:'):
            kind[int(t_[5:])] = 'pair:' + k_

    def mirrored(r):
        t_ = kind.get(r, '')
        return t_.startswith('pair:') and int(t_[5:]) not in paths
    nbad = 0
    worst = []
    for j in range(len(XS) - 1):
        items = []
        for r, (boxes, tubes, ranges) in paths.items():
            if j in tubes:
                cr = to_cr(tubes[j])
                items.append(('%d' % r, cr))
                if mirrored(r):
                    items.append(('%d*' % r, mirror(cr, nx)))
        if len(items) < 2:
            continue
        best = min(range(len(items[0][1])), key=lambda k: len(sweep(items, k)))
        bad = sweep(items, best)
        if bad:
            nbad += 1
            worst.append((j, len(bad), bad[:3]))
    print('slabs with unseparated pairs:', nbad)
    for w in worst[:10]:
        print(w)
