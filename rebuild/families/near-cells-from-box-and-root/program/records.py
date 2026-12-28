"""records.py: puts the numbers of the records back into the skeleton of a text. In the skeleton of a file R0, R1, .. seven terms of every record are replaced by marks:
@cR @cI   real and imaginary parts of the solution at the centre of the box        @V   its slopes in the three parameters        @rR @rI   the radii
@Y   the approximate inverse of the matrix of derivatives, written as a real 14 x 14 matrix        @Y1   its slopes in the three parameters
Each of them is one packed decimal number: n whole numbers x, of equal width w, written as 2 |x| (+ 1 if x < 0), the first in the lowest bits; the text holds w, the sizes and the packed number."""
import re
import numpy as np
import branch
MARKED = '=> @cR\n'
MARK = re.compile(r'@([A-Za-z0-9]+)')
HEAD = re.compile(r'noncomputable def T\d+ : KDataT where\n.*\n.*\n  F := (?:\S+\.)?(\w+\.F\w+)\n  pc := fun t => (.*)\n  h := fun t => (.*)\n')


def pack(xs):
    z = [2 * abs(x) + (x < 0) for x in xs]; w = max([1] + [x.bit_length() for x in z]); n = 0
    for i, x in enumerate(z): n |= x << (w * i)
    return w, n


def dec1(xs, v): w, n = pack(xs); return '(NPAL1.Pack.decI %d %d %d).getD %s 0' % (w, len(xs), n, v)
def dec2(M, a, b): w, n = pack([x for r in M for x in r]); return '((NPAL1.Pack.decI2 %d %d %d %d).getD %s []).getD %s 0' % (w, len(M[0]), len(M), n, a, b)
def dec3(M, a, b, c): w, n = pack([x for m in M for r in m for x in r]); return '(((NPAL1.Pack.decI3 %d %d %d %d %d).getD %s []).getD %s []).getD %s 0' % (w, len(M[0]), len(M[0][0]), len(M), n, a, b, c)


def unpack(s):
    m = re.search(r'NPAL1\.Pack\.decI (\d+) (\d+) (\d+)', s); w, n, N = int(m[1]), int(m[2]), int(m[3])
    return [(-1 if x & 1 else 1) * (x >> 1) for i in range(n) for x in [(N >> (w * i)) & ((1 << w) - 1)]]


def correct(fix, F, Q):
    """fix: (place, difference) for the few numbers of a record whose last digits do not follow from the stored root (a part of the root so small that its low bits are not in the text);
    places run through the rows of F without their first entry, then through the rows of Q"""
    if not fix: return
    P = [(f, i) for f in F for i in range(1, len(f))] + [(q, i) for q in Q for i in range(len(q))]
    for i, x in fix: q, j = P[i]; q[j] += x


def together(items):
    """the numbers of all records of a text, those of one chart in one go; items = (Chart, centre, half-widths, root); for each: rows F, Y, Y1 of whole numbers"""
    out = [None] * len(items); G = {}
    for i, x in enumerate(items): G.setdefault(id(x[0]), []).append(i)
    whole = lambda M: [[int(x) for x in r] for r in M.tolist()]
    for I in G.values():
        pc, h = (np.array([[x / branch.SC for x in items[i][k]] for i in I]) for k in (1, 2)); F, Y, Y1 = branch.numbers(items[I[0]][0], pc, h, np.array([items[i][3] for i in I]))
        for q, i in enumerate(I): out[i] = (whole(F[q]), whole(Y[q]), [whole(y) for y in Y1[q]])
    return out


def fill(text, rows, chart):
    """text: the skeleton; rows: one row a record = (root: 7 complex numbers, 14 radii, corrections); chart: name -> branch.Chart"""
    M = list(HEAD.finditer(text)); assert len(M) == len(rows); o = [text[:M[0].start()]]
    N = together([(chart(m[1].replace('.F', '.', 1)), unpack(m[2]), unpack(m[3]), r[0]) for m, r in zip(M, rows)])
    for i, (m, (_, r, fix), (F, Y, Y1)) in enumerate(zip(M, rows, N)):
        correct(fix, F, Y + [y for q in Y1 for y in q]); c = [f[0] for f in F]
        W = dict(cR=dec1(c[:7], 'j'), cI=dec1(c[7:], 'j'), V=dec2([f[1:] for f in F], 'a', 't'), rR=dec1(r[:7], 'j'), rI=dec1(r[7:], 'j'), Y=dec2(Y, 'a', 'c'), Y1=dec3(Y1, 't', 'a', 'c'))
        o.append(MARK.sub(lambda k: W[k[1]] if k[1] in W else k[0], text[m.start():M[i + 1].start() if i + 1 < len(M) else len(text)]))
    return ''.join(o)
