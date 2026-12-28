import os
import re
from math import isqrt

LIT = r'\((?:nat_lit \d+|nathex% "[0-9a-f]+")\)'

def lit(t):

    t = t[1:-1]
    return int(t[8:]) if t.startswith('nat_lit ') else int(t[9:-1], 16)

def num(t):
    t = t.strip()
    if re.fullmatch(r'-?\d+', t):
        return int(t)
    m = re.fullmatch(r'\(Int\.(ofNat|negSucc) (%s)\)' % LIT, t)
    if m:
        v = lit(m.group(2))
        return v if m.group(1) == 'ofNat' else -v - 1
    assert re.fullmatch(LIT, t), t[:80]
    return lit(t)

def line_of(src, name):
    i = src.index('def %s ' % name)
    j = src.index(':=', i)
    k = src.index('\n\n', j)
    return src[j + 2:k].strip()

def parse_box(d, tag):
    src = open(os.path.join(d, 'PTMNPBox_%s_v2.lean' % tag)).read()
    out = dict(tag=tag, dir=d)
    for f in ('m1c', 'm2c', 'hq', 'acr', 'aci', 'raq'):
        out[f] = int(re.search(r'^  %s := (-?\d+)$' % f, src, re.M).group(1))
    dr = re.search(r'^  drops := \[(.*)\]$', src, re.M).group(1)
    out['drops'] = [num(v) for v in dr.split(', ')] if dr else []
    T = []
    for m in re.finditer(r'⟨(\d), (PTM\.T4\.P0|⟨[a-z, ]+⟩), (PTMNPLeaf2\.\S+?)\.C(\d+)_cen, \S+_rad, \S+_Y, \S+, (D3PTM\.NP2\.KEvF\.(?:u|hand))',
                         line_of(src, 'BOXT')):
        fl = [False] * 3 if 'P0' in m.group(2) else [v.strip() == 'true' for v in m.group(2)[1:-1].split(',')]
        T.append(dict(grp=int(m.group(1)), ns=m.group(3), cls=int(m.group(4)), kill=m.group(5).split('.')[-1],
                      chart=tuple(k for k, f in zip(('12', '13', '23'), fl) if f)))
    R = line_of(src, 'BOXR')
    regs = []
    for m in re.finditer(r'\[(\(\(nat_lit [01]\), .*?\))\](?=, \[|\]$)', R):
        ds = re.findall(r'\((%s), (\(Int\.\w+ %s\)), (\(Int\.\w+ %s\)), (%s)\)' % (LIT, LIT, LIT, LIT), m.group(1))
        regs.append([tuple(num(v) for v in q) for q in ds])
    assert len(regs) == len(T) and all(len(r) == 2 and [q[0] for q in r] == [0, 1] for r in regs), (len(regs), len(T))
    assert len(T) + len(out['drops']) == 120, (len(T), len(out['drops']))
    for t, r in zip(T, regs):
        t['reg'] = r
    out['tubes'] = T
    return out

def slots(d):
    D = 2 * d + 1
    L = [(a, b, c) for a in range(d + 1) for b in range(d + 1) for c in range(d + 1) if a + b + c <= d]
    return sorted(((a + b * D + c * D * D) for a, b, c in L), key=lambda s: ((s % D) + (s // D) % D + s // (D * D), s)), D

POS = {6: slots(6), 8: slots(8)}

def unpack(x, d):

    P, D = POS[d]
    e, w, m = x & 255, (x >> 8) & 255, (x >> 16) & 1023
    x >>= 26
    out = {}
    for k in range(m):
        f = x & ((1 << w) - 1)
        x >>= w
        g = f >> 1
        if g:
            out[P[k]] = (-g if f & 1 else g) << e
    return out

def leaf_data(d, tag, box, coords=2):

    out = {}
    for fn in sorted(os.listdir(d)):
        m = re.fullmatch(r'PTMNPLeaf_%s_d(\d)_b\d+_v2\.lean' % re.escape(tag), fn)
        if not m:
            continue
        deg = int(m.group(1))
        src = open(os.path.join(d, fn)).read()
        for q in re.finditer(r'def C(\d+)_cenR : List Nat := \[(.*?)\]\n', src, re.S):
            v = [lit(u) for u in re.findall(LIT, q.group(2))]
            assert len(v) == 10, (fn, q.group(1), len(v))
            r = re.search(r'def C%s_rad : List Nat := \[(.*?)\]\n' % q.group(1), src).group(1)
            rad = [lit(t) for t in re.findall(LIT, r)]
            out[int(q.group(1))] = (deg, [(unpack(v[2 * k], deg), unpack(v[2 * k + 1], deg)) for k in range(coords)], rad)
    return out

def up_sqrt(n):
    s = isqrt(n)
    return s if s * s == n else s + 1

def moving(box):

    L = leaf_data(box['dir'], box['tag'], box)
    out = []
    for t in box['tubes']:
        deg, cen, rad = L[t['cls']]
        D = 2 * deg + 1
        row = []
        for k in (0, 1):
            re_, im_ = cen[k]
            c = [(re_.get(s, 0), im_.get(s, 0)) for s in (0, 1, D, D * D)]
            eps = sum(abs(v) for s, v in re_.items() if s not in (0, 1, D, D * D)) + sum(abs(v) for s, v in im_.items() if s not in (0, 1, D, D * D))
            row.append((k, c[0], c[1], c[2], c[3], *(up_sqrt(q[0] ** 2 + q[1] ** 2) for q in c[1:]), eps + rad[k]))
        out.append(row)
    return out

def box_in(A, B):
    return (abs(A['m1c'] - B['m1c']) + B['hq'] <= A['hq'] and abs(A['m2c'] - B['m2c']) + B['hq'] <= A['hq'] and B['raq'] <= A['raq']
            and (A['acr'] - B['acr']) ** 2 + (A['aci'] - B['aci']) ** 2 <= (A['raq'] - B['raq']) ** 2)

def on_reg(A, B, q):

    k, c0, c1, c2, c3, M1, M2, M3, r = q
    n1, n2, n3, n4 = B['m1c'] - A['m1c'], B['m2c'] - A['m2c'], B['acr'] - A['acr'], B['aci'] - A['aci']
    return (k, c0[0] + (c1[0] * n1 + c2[0] * n2) // A['hq'] + (c3[0] * n3 - c3[1] * n4) // A['raq'],
            c0[1] + (c1[1] * n1 + c2[1] * n2) // A['hq'] + (c3[0] * n4 + c3[1] * n3) // A['raq'],
            r + (M1 + M2) * B['hq'] // A['hq'] + M3 * B['raq'] // A['raq'] + 6)

def disc_sep(q, p):

    return q[0] == p[0] and (q[3] + p[3]) ** 2 < (q[1] - p[1]) ** 2 + (q[2] - p[2]) ** 2

def reg_sep(R, S):
    return any(disc_sep(q, p) for q in R for p in S)
