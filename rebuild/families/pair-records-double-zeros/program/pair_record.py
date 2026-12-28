#!/usr/bin/env python3
"""Writes the Lean text of one certificate for two zeros that meet ("pair record", modules NPMP1.SP.*).

    python3 -I pair_record.py MODULE OUT      -> OUT/<path of MODULE>.lean
    python3 -I pair_record.py --all CELL OUT  -> every module of one parent cell (the third part of the name)

A certificate belongs to one small box in the three parameters (w^6, q^3, t) and to one pair of zeros of the class system.
Its numbers are: the root at the centre of the box, the inverse of the Jacobian matrix there and its three derivatives, the
Taylor polynomials of degree 3 of the twelve unknowns and of half the difference of the two zeros, radii, and rectangles
for both zeros.  Almost all of them follow from the box and the root.  data/cells/<cell>.xz keeps the root, the radii, and
for every other number how many units of its last place it lies away from the value that this program computes with whole
numbers only.  So the text comes out the same byte for byte on every machine; nothing is searched and nothing is rounded by
the processor in a way that could differ.  Only the standard library of Python (3.8 or later) is needed."""
import json
import lzma
import math
import os
import sys
from fractions import Fraction as Fr

sys.dont_write_bytecode = True
sys.setrecursionlimit(100000)
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import fixed_point as P  # noqa: E402

SC, N, NM = P.SC, P.N, P.NM
Z0 = ('cst', 0, 0)
MODES = ['lin', 'linf', 'sqrt', 'zero']
ZERO_ROWS = (0, 1)             # rows 0 and 1 of the inverse vanish in the columns 2 .. 11: only rounding noise stands there


# ------------------------------------------------------------------ the twelve rows: the class system for two zeros at once
def lift(e, memo):
    """c0, c1 with e(z) = c0 + c1 * x, where z_j = A_j + B_j x, z_6 = x and x^2 + F1 x + F0 = 0 (A, B, F0, F1 = the unknowns)"""
    k = id(e)
    if k in memo:
        return memo[k][1]
    t = e[0]
    if t == 'cst':
        r = (e, Z0)
    elif t == 'var':
        i = e[1]
        if i < 3:
            r = (('var', i), Z0)
        elif i == 9:
            r = (Z0, ('cst', SC, 0))
        elif i < 5:
            r = (('var', i), Z0)
        else:
            r = (('var', i), ('var', i + 5))
    elif t in ('add', 'sub'):
        a, b = lift(e[1], memo), lift(e[2], memo)
        r = ((t, a[0], b[0]), (t, a[1], b[1]))
    elif t == 'mul':
        a, b = lift(e[1], memo), lift(e[2], memo)
        f0, f1 = ('var', 9), ('var', 14)
        r = (('sub', ('mul', a[0], b[0]), ('mul', f0, ('mul', a[1], b[1]))),
             ('sub', ('add', ('mul', a[0], b[1]), ('mul', a[1], b[0])), ('mul', f1, ('mul', a[1], b[1]))))
    else:
        a = lift(e[1], memo)
        r = ((t, a[0]), (t, a[1]))
    memo[k] = (e, r)
    return r


def is_zero(e):
    return e[0] == 'cst' and e[1] == 0 and e[2] == 0


def prune(e, memo):
    k = id(e)
    if k in memo:
        return memo[k][1]
    t = e[0]
    if t == 'add':
        a, b = prune(e[1], memo), prune(e[2], memo)
        r = b if is_zero(a) else (a if is_zero(b) else ('add', a, b))
    elif t == 'sub':
        a, b = prune(e[1], memo), prune(e[2], memo)
        r = a if is_zero(b) else (('neg', b) if is_zero(a) else ('sub', a, b))
    elif t == 'mul':
        a, b = prune(e[1], memo), prune(e[2], memo)
        r = Z0 if (is_zero(a) or is_zero(b)) else ('mul', a, b)
    elif t == 'neg':
        a = prune(e[1], memo)
        r = Z0 if is_zero(a) else ('neg', a)
    elif t == 'conj':
        r = ('conj', prune(e[1], memo))
    else:
        r = e
    memo[k] = (e, r)
    return r


def tup(e):
    return tuple(e) if e[0] in ('cst', 'var') else (e[0],) + tuple(tup(x) for x in e[1:])


def twelve_rows(path):
    R = [tup(e) for e in json.load(open(path))]
    out = [R[0], R[1]]
    for e in R[2:7]:
        a = lift(e, {})
        m = {}
        out += [prune(a[0], m), prune(a[1], m)]
    return out


# ------------------------------------------------------------------ the box
def box_of(parent, split, sub):
    """parent: six fractions w0 w1 q0 q1 t0 t1; the sub-box (split, sub), as the words of its corners and as centre and half widths"""
    c = []
    for k in range(3):
        lo, hi = parent[2 * k], parent[2 * k + 1]
        d = (hi - lo) / split[k]
        c += [lo + sub[k] * d, lo + (sub[k] + 1) * d]
    g = 1 << 20
    pc, h = [], []
    for k, p in ((0, 6), (1, 3), (2, 1)):
        lo = math.floor(c[2 * k] ** p * g)
        hi = math.ceil(c[2 * k + 1] ** p * g)
        pc.append((lo + hi) << 59)
        h.append((hi - lo) << 59)
    return [str(x) for x in c], pc, h


# ------------------------------------------------------------------ the radius of the disc round half the difference
def radius(mode, d2, m2, a, b):
    if mode in ('lin', 'linf'):
        num, den = (d2 * SC * SC, m2) if mode == 'lin' else (d2 * SC * (a * a + b * b), m2 * m2)
        r = math.isqrt(num // den) + 1
        while num > r * r * den:
            r += 1
        return r
    X = d2 * SC ** 3
    r = math.isqrt(math.isqrt(X))
    return r if r ** 4 >= X else r + 1


# ------------------------------------------------------------------ the columns of a table, in this order
def layout():
    c = [('root', 24), ('V', 72), ('Y', 288), ('Y1', 864), ('Q', 384), ('eta', 40), ('radii', 24), ('ell', 24), ('disc', 3),
         ('mode', 1), ('kills', 2), ('mid', 28), ('wide', 28)]
    at, n = {}, 0
    for k, m in c:
        at[k] = (n, n + m)
        n += m
    return at, n


AT, NCOL = layout()


def y1_from(m, u, scl):
    """the stored entry of a derivative of the inverse, from the difference m * 2^u of the two inverses"""
    return int(round(math.ldexp(float(m), u) / SC * scl * SC))


def centres(cR, cI, eta):
    """the seven coordinates of both zeros at the centre of the box, scale 2^80 (first guess for the rectangles)"""
    out = []
    F1 = (cR[11], cI[11])
    for sg in (1, -1):
        x = (sg * eta[0] - (F1[0] >> 1), sg * eta[1] - (F1[1] >> 1))
        row = []
        for c in range(7):
            if c < 2:
                row += [cR[c], cI[c]]
            elif c == 6:
                row += [x[0], x[1]]
            else:
                b = (cR[c + 5], cI[c + 5])
                row += [cR[c] + ((b[0] * x[0] - b[1] * x[1]) >> 80), cI[c] + ((b[0] * x[1] + b[1] * x[0]) >> 80)]
        out.append(row)
    return out


def numbers_of(prog, v, odd, pc, h):
    """all numbers of a certificate from one line of the table"""
    s = {k: v[a:b] for k, (a, b) in AT.items()}
    cR, cI = s['root'][:N], s['root'][N:]
    V, Y, DY, path, eta, scl = P.predict(prog, pc, h, cR, cI)

    def at(T, c):
        u = P.unit(T)
        return (P.near(T, u) + c) << u
    i = 0
    VR = [[0] * 3 for _ in range(2 * N)]
    YR = [[0] * (2 * N) for _ in range(2 * N)]
    Y1R = [[[0] * (2 * N) for _ in range(2 * N)] for _ in range(3)]
    for a in range(N):
        for t in range(3):
            for k in (0, 1):
                VR[a + k * N][t] = at(V[a][t][k], s['V'][i])
                i += 1
    i = j = 0
    for a in range(N):
        for b in range(N):
            for k in (0, 1):
                x = at(Y[a][b][k], s['Y'][i])
                i += 1
                y = []
                u = P.unit(Y[a][b][k])
                for t in range(3):
                    c = s['Y1'][j]
                    if j in odd:
                        z = odd[j]
                    elif a in ZERO_ROWS and b > 1:
                        z = c
                    else:
                        z = y1_from(P.near(DY[t][a][b][k], u) + c, u, scl[t])
                    y.append(z)
                    j += 1
                for M, z in [(YR, x)] + list(zip(Y1R, y)):
                    if k == 0:
                        M[a][b] = M[a + N][b + N] = z
                    else:
                        M[a + N][b] = z
                        M[a][b + N] = -z
    i = 0
    Q = []
    for a in range(N):
        q = []
        for m in range(4, NM):
            q.append((m, at(path[a][0][m], s['Q'][i]), at(path[a][1][m], s['Q'][i + 1])))
            i += 2
        Q.append(q)
    mode = MODES[s['mode'][0]]
    cT = [] if mode == 'zero' else [(m, at(eta[0][m], s['eta'][2 * m]), at(eta[1][m], s['eta'][2 * m + 1])) for m in range(NM)]
    e0 = (cT[0][1], cT[0][2]) if cT else (0, 0)
    d2, m2 = s['disc'][0], s['disc'][1]
    a, b = e0 if mode == 'linf' else (0, 0)
    rho = radius(mode, d2, m2, a, b) + s['disc'][2]
    rect = []
    for p, mid in enumerate(centres(cR, cI, e0)):
        r = []
        for c in range(7):
            x = []
            for k in (0, 1):
                j = 2 * c + k
                w = s['wide'][j] + (s['wide'][14 + j] if p else 0)
                o = mid[j] + s['mid'][14 * p + j]
                x += [o - w, o + w]
            r.append(x)
        rect.append(r)
    return dict(cR=cR, cI=cI, V=VR, Y=YR, Y1=Y1R, Q=Q, cT=cT, rR=s['radii'][:N], rI=s['radii'][N:], ell=s['ell'], mode=mode,
                d2=d2, m2=m2, rho=rho, a=a, b=b, kills=s['kills'], rect=rect)


# ------------------------------------------------------------------ the text
def cst(a, b):
    return '(CE.cst (%d) (%d))' % (a, b)


def poly_text(terms, pc):
    """sum of coefficient * (var s - centre) ^ .., terms that are zero left out"""
    r = None
    for m, a, b in terms:
        if a == 0 and b == 0:
            continue
        t = cst(a, b)
        for s, e in enumerate(P.MON[m]):
            for _ in range(e):
                t = '(CE.mul %s (CE.sub (CE.var %d) %s))' % (t, s, cst(pc[s], 0))
        r = t if r is None else '(CE.add %s %s)' % (r, t)
    return cst(0, 0) if r is None else r


def row_text(e):
    """a row with every unknown v written as (var v + Q<v-3>)"""
    t = e[0]
    if t == 'cst':
        return cst(e[1], e[2])
    if t == 'var':
        return '(CE.var %d)' % e[1] if e[1] < 3 else '(CE.add (CE.var %d) Q%d)' % (e[1], e[1] - 3)
    return '(CE.%s %s)' % (t, ' '.join(row_text(x) for x in e[1:]))


def l1(xs):
    return '[' + ', '.join('(%d)' % x for x in xs) + ']'


def l2(xss):
    return '[' + ', '.join(l1(x) for x in xss) + ']'


def l3(xsss):
    return '[' + ', '.join(l2(x) for x in xsss) + ']'


BODY = open(os.path.join(HERE, 'body.txt'), encoding='utf-8').read()


def text_of(mod, slot, cell, pa, pb, idx, pc, h, R, rows_txt):
    n = N
    d = {}
    d['MOD'] = mod
    d['SLOT'] = slot
    d['CELL'] = ' '.join(cell)
    d['A'], d['B'], d['IDX'] = str(pa), str(pb), str(idx)
    d['MODE'] = R['mode']
    d['RHO'] = '%.3g' % (R['rho'] / SC)
    d['KP'], d['KM'] = str(R['kills'][0]), str(R['kills'][1])
    d['QDEFS'] = '\n'.join('noncomputable def Q%d : CE := %s\n' % (j, poly_text(R['Q'][j], pc)) for j in range(n))
    d['PC'], d['H'], d['CR'], d['CI'] = l1(pc), l1(h), l1(R['cR']), l1(R['cI'])
    d['V'], d['RR'], d['RI'] = l2(R['V']), l1(R['rR']), l1(R['rI'])
    d['Y'], d['Y1'], d['ROWS'], d['ELL'] = l2(R['Y']), l3(R['Y1']), rows_txt, l1(R['ell'])
    d['CR13'], d['CI13'] = l1(R['cR'] + [0]), l1(R['cI'] + [0])
    d['V13'] = l2(R['V'][:n] + [[0, 0, 0]] + R['V'][n:] + [[0, 0, 0]])
    d['RR13'], d['RI13'] = l1(R['rR'] + [R['rho']]), l1(R['rI'] + [R['rho']])
    d['CT'] = poly_text(R['cT'], pc)
    d['RHOS'], d['D2'], d['M2'], d['AC'], d['BC'] = str(R['rho']), str(R['d2']), str(R['m2']), str(R['a']), str(R['b'])
    for nm, r in zip(('RP', 'RM'), R['rect']):
        for k in range(4):
            d['%s%d' % (nm, k)] = l1([x[k] for x in r])
    d['CD'] = {'lin': '  Or.inl ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩',
               'linf': '  Or.inr (Or.inr ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩)'}.get(
                   R['mode'], '  Or.inr (Or.inl ⟨by decide +kernel, by decide +kernel⟩)')
    out = []
    for i, part in enumerate(BODY.split('@@')):
        out.append(part if i % 2 == 0 else d[part])
    return ''.join(out)


# ------------------------------------------------------------------ the tables
def zigzag(x):
    return (x << 1) if x >= 0 else ((-x << 1) - 1)


def unzigzag(z):
    return (z >> 1) if z & 1 == 0 else -((z + 1) >> 1)


def read_cell(path):
    """-> head (dict), function line(i) = the numbers of record i"""
    first, digits = lzma.open(path).read().split(b'\n', 1)
    head = json.loads(first)
    raw = bytes.fromhex(digits.decode())
    n, wid = len(head['records']), raw[:NCOL]
    pos, planes = NCOL, []
    for p in range(max(wid)):
        for c in range(NCOL):
            if wid[c] > p:
                planes.append((c, p, pos))
                pos += n
    if pos != len(raw):
        raise SystemExit('table %s: wrong length' % path)

    def line(i):
        v = [0] * NCOL
        for c, p, o in planes:
            v[c] |= raw[o + i] << (8 * p)
        return [unzigzag(x) for x in v]
    return head, line


def name_of(cell, rec):
    return 'NPMP1.SP.%s.Q%dx%dS%d_%dP%02d' % (cell, rec[0], rec[1], rec[2], rec[3], rec[4])


def one_text(prog, rows_txt, head, line, i):
    rec = head['records'][i]
    parent = [Fr(x) for x in head['box']]
    words, pc, h = box_of(parent, (rec[0], rec[1], 1), (rec[2], rec[3], 0))
    odd = {int(k): x for k, x in head['odd'].get(str(i), {}).items()}
    R = numbers_of(prog, line(i), odd, pc, h)
    return text_of(name_of(head['cell'], rec), head['cell'][:2], words, rec[5], rec[6], rec[4], pc, h, R, rows_txt)


def start(root):
    rows = twelve_rows(os.path.join(root, 'data', 'rows7.json'))
    return P.compile_rows(rows), ',\n  '.join(row_text(e) for e in rows)


def put(out, mod, text):
    path = os.path.join(out, *mod.split('.')) + '.lean'
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, 'w', encoding='utf-8', newline='\n') as f:
        f.write(text)


def main():
    a = sys.argv[1:]
    root = os.path.dirname(HERE)
    if len(a) == 3 and a[0] == '--all':
        cell, out = a[1], a[2]
        mods = None
    elif len(a) == 2 and a[0].startswith('NPMP1.SP.') and len(a[0].split('.')) == 4:
        cell, out = a[0].split('.')[2], a[1]
        mods = {a[0]}
    else:
        raise SystemExit('usage: pair_record.py MODULE OUT | --all CELL OUT')
    table = os.path.join(root, 'data', 'cells', cell + '.xz')
    if not os.path.isfile(table):
        raise SystemExit('no table for the cell %s' % cell)
    prog, rows_txt = start(root)
    head, line = read_cell(table)
    n = 0
    for i, rec in enumerate(head['records']):
        m = name_of(cell, rec)
        if mods is None or m in mods:
            put(out, m, one_text(prog, rows_txt, head, line, i))
            n += 1
    if n == 0:
        raise SystemExit('the table of the cell %s has no module %s' % (cell, a[0]))


if __name__ == '__main__':
    main()
