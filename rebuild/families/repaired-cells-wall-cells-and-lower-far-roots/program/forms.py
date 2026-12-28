"""forms.py: the four written forms of a record, and how its numbers go back into the frame of a text.

L  light: one hexadecimal number a record (mark @L);  B  lists of whole numbers, second and third order as terms Q0 .. Q6;  M  lists, second and third order as W and C3 (X: both in one file);  R  packed decimal numbers (marks @cR, @V, ...).
All numbers are whole, in units of 2^-80. A record keeps in the tables: the root (14 doubles), 14 radii r, 14 small numbers (half-width of its rectangle minus the plain formula half_widths), for B and M 14 bounds ell,
and a short list of corrections (place, difference), mostly empty: a part of the root so small that its low bits are not in the text."""
import re
import numpy as np
import branch as V
SC = V.SC; HALF = 1 << 127
LREC = re.compile(r'KT4X\.CRec := ⟨([^,\n]+), ([^,\n]+), nat_lit @L⟩\n\n?(?:noncomputable def ds\w* : .*\n)?theorem ok\w* : KT4X\.c\w+ ((?:\S+\.)?k\w+) ')
RREC = re.compile(r'(?:noncomputable )?def T\d+ : KDataT where\n  k := \d+\n  n := 7\n  F := (\S+)\n  pc := fun t => (.*)\n  h := fun t => (.*)\n  cR := fun j => @cR\n')
HREC = re.compile(r'^noncomputable def pcL : List Int := (.*)\nnoncomputable def hL : List Int := (.*)\nnoncomputable def cRL : List Int := (@cRL)?', re.M)
FL = re.compile(r'^noncomputable def FL : List CE := (\[(?:.*\n)+?)\n', re.M)
KFR = re.compile(r'^abbrev kfR := (\S+) ⟨(\d+), by decide⟩$', re.M)
OPENK = re.compile(r'^open (\S+K)$', re.M); LKEY = re.compile(r'^/-- (\S+ (?:key )?\d+) ?(?:\(\w+\) )?-/\n(?:noncomputable )?def (k\d+) : ', re.M)
BOX = re.compile(r'def (bP|bh)(\d+) : Nat := nat_lit (0x[0-9a-f]+)')
NUM = re.compile(r'-?\d+'); QV = re.compile(r'\(CE\.add \(CE\.var (\d+)\) Q[0-6]\)')
UTRI2 = [(s, t) for s in range(3) for t in range(s, 3)]; UTRI3 = [(u, s, t) for u in range(3) for s in range(u, 3) for t in range(s, 3)]
AW = [4 + V.WPOS.index(p) for p in UTRI2]; AC = [10 + V.C3POS.index(p) for p in UTRI3]      # where W[s][t], C3[u][s][t] stand among the 20 coefficients
MON = [(m, 4 + V.WPOS.index(p) if len(p) == 2 else 10 + V.C3POS.index(p)) for m in V.MONO if sum(m) >= 2 for p in [tuple(t for t in range(3) for _ in range(m[t]))]]


def undec(s):
    q = [int(x) for x in re.search(r'decI\d? ([0-9 ]+)\)', s)[1].split()]; w, N = q[0], q[-1]; n = 1
    for x in q[1:-1]: n *= x
    M = (1 << w) - 1; return [(-1 if x & 1 else 1) * (x >> 1) for i in range(n) for x in [(N >> (w * i)) & M]]


def lanes(x, signed):
    M = (1 << 192) - 1; return [((x >> (192 * i)) & M) - ((1 << 191) if signed else 0) for i in range(3)]


def boxes(t):
    """the parameter boxes of a cell out of its text LU: name -> three whole numbers"""
    return {m[1] + m[2]: lanes(int(m[3], 16), m[1] == 'bP') for m in BOX.finditer(t)}


def own_keys(t):
    """the equations that stand in the file K of a piece: k0, k1, .. -> their name in equations.json, out of the comment above each"""
    return {m[2]: m[1].replace(' key ', ' ') for m in LKEY.finditer(t)}


def places(form, t, other):
    """what a frame says about each of its records: the name of its equations (for B and M the list FL itself), the centre and the half-widths of its box; other(module): the frame of another text"""
    if form == 'L':
        M = list(LREC.finditer(t)); K = own_keys(other(OPENK.search(t)[1])) if any('.' not in m[3] for m in M) else {}; B = boxes(other(None)) if any(m[1][-1:].isdigit() and 'bP' in m[1] for m in M) else {}
        f = lambda x, s: B[x] if x in B else lanes(int(x.split()[-1], 16), s); return [(K.get(m[3], m[3]), f(m[1], True), f(m[2], False)) for m in M]
    if form == 'R': return [(m[1], undec(m[2]), undec(m[3])) for m in RREC.finditer(t)]
    F = [(f.start(), f[1]) for f in FL.finditer(t)]; N = [(k.start(), k[1] + ' ' + k[2]) for k in KFR.finditer(t)]; o = []; M = [m for m in HREC.finditer(t) if m[3]]
    for m, e in zip(M, [m.start() for m in M[1:]] + [len(t)]):      # the equations stand in the list FL behind the numbers of the record, or the name kfR in front of them says which of the systems in equations.json it is
        f = [y for x, y in F if m.end() < x < e]; o.append((f[0] if f else [y for x, y in N if x < m.start()][-1], [int(x) for x in NUM.findall(m[1])], [int(x) for x in NUM.findall(m[2])]))
    return o


def rows_of(fl):
    """the seven equations out of a list FL (in form B the unknown x stands there as x + Q)"""
    return V.rows_at(QV.sub(r'(CE.var \1)', fl), 0)


# ------------------------------------------------ the numbers of a record
def _up(x): return -((-x) // SC)


def half_widths(F, r, h):
    """14 half-widths by the plain formula: deviation of the polynomial over the box, the radius, one part in a thousand"""
    H = []
    for A in range(14):
        f = F[A]; d = r[A]
        for t in range(3): d += _up(abs(f[1 + t]) * h[t])
        for a, (s, t) in enumerate(V.WPOS, 4): d += _up(_up(abs(f[a]) * h[s]) * h[t])
        for a, (u, s, t) in enumerate(V.C3POS, 10): d += _up(_up(_up(abs(f[a]) * h[u]) * h[s]) * h[t])
        H.append(d + max(8, d // 1000))
    return H


def ints(a): return [int(x) for x in a]


class Num:
    """the numbers of one record as whole numbers: F 14 x 20 (R: 14 x 4 or 5), Q the rows of the inverse; light: s the shift, Q the 14 rounded rows"""
    __slots__ = ('F', 'Q', 's', 'raw')

    def correct(self, fix):
        for i, x in fix:
            if i < 0:                      # another shift than the one that follows from the size of the numbers
                if self.s != x: _, U = V.rounded(self.raw[0][None], self.raw[1][None], np.array([x])); self.s = x; self.Q = [ints(q) for q in U[0]]
                continue
            w = len(self.F[0]) - 1; n = 14 * w
            if i < n: self.F[i // w][1 + i % w] += x
            else: w = len(self.Q[0]); self.Q[(i - n) // w][(i - n) % w] += x


def nums(form, F, Y, Y1, shift=None):
    """the arrays of crecv.numbers for a list of records -> a list of Num"""
    o = []
    if form == 'L':
        s, U = V.rounded(Y, Y1, shift)
        for i in range(len(F)): n = Num(); n.F = [ints(f) for f in F[i]]; n.Q = [ints(q) for q in U[i]]; n.s = int(s[i]); n.raw = (Y[i], Y1[i]); o.append(n)
        return o
    for i in range(len(F)): n = Num(); n.F = [ints(f) for f in F[i]]; n.Q = [ints(q) for q in Y[i]] + [ints(q) for y in Y1[i] for q in y]; n.s = 0; o.append(n)
    return o


# ------------------------------------------------ back into the text
def light_hex(n, r, H, L):
    c = [f[0] for f in n.F]; R = [c[a] - L[a] for a in range(7)] + [c[a] + H[a] for a in range(7)] + [c[a] - L[a] for a in range(7, 14)] + [c[a] + H[a] for a in range(7, 14)]
    b = [n.s.to_bytes(8, 'little')] + [(x + HALF).to_bytes(16, 'little') for x in R]
    for A in range(14): b += [(x + HALF).to_bytes(16, 'little') for x in n.F[A]]; b.append(r[A].to_bytes(16, 'little'))
    for q in n.Q: b += [(x + (1 << 63)).to_bytes(8, 'little') for x in q]
    return b''.join(b)[::-1].hex().lstrip('0')


def _pack(xs):
    z = [2 * abs(x) + (x < 0) for x in xs]; w = max([1] + [x.bit_length() for x in z]); n = 0
    for x in reversed(z): n = n << w | x
    return w, n


def dec1(xs, v): w, n = _pack(xs); return '(NPAL1.Pack.decI %d %d %d).getD %s 0' % (w, len(xs), n, v)
def dec2(M, a, b): w, n = _pack([x for r in M for x in r]); return '((NPAL1.Pack.decI2 %d %d %d %d).getD %s []).getD %s 0' % (w, len(M[0]), len(M), n, a, b)
def dec3(M, a, b, c): w, n = _pack([x for m in M for r in m for x in r]); return '(((NPAL1.Pack.decI3 %d %d %d %d %d).getD %s []).getD %s []).getD %s 0' % (w, len(M[0]), len(M[0][0]), len(M), n, a, b, c)
def list1(xs): return '[%s]' % ', '.join('(%d)' % x for x in xs)
def list2(M): return '[%s]' % ', '.join(list1(r) for r in M)
def list3(M): return '[%s]' % ', '.join(list2(r) for r in M)
def list4(M): return '[%s]' % ', '.join(list3(r) for r in M)


def shift_term(re_, im_, pc):
    """second and third order part of one unknown as a term in p - pc"""
    s = ['(CE.sub (CE.var %d) (CE.cst (%d) (0)))' % (t, pc[t]) for t in range(3)]; T = []
    for m, a in MON:
        x, y = re_[a], im_[a]
        if x == 0 and y == 0: continue
        w = '(CE.cst (%d) (%d))' % (x, y)
        for t in range(3):
            for _ in range(m[t]): w = '(CE.mul %s %s)' % (w, s[t])
        T.append(w)
    return '(CE.add ' * (len(T) - 1) + T[0] + ''.join(' %s)' % w for w in T[1:]) if T else '(CE.cst (0) (0))'


MARK = re.compile(r'@([A-Za-z][A-Za-z0-9]*)')


def words(form, n, r, H, ell, pc, L=None):
    """the text for every mark of a record; H: half-widths of its rectangle, L: the lower ones where they are others"""
    L = L or H
    if form == 'L': return {'L': '0x' + light_hex(n, r, H, L)}
    c = [f[0] for f in n.F]; Y = n.Q[:14]; Y1 = [n.Q[14 * k:14 * k + 14] for k in range(1, len(n.Q) // 14)]
    if form == 'R': return dict(cR=dec1(c[:7], 'j'), cI=dec1(c[7:], 'j'), V=dec2([f[1:] for f in n.F], 'a', 't'), rR=dec1(r[:7], 'j'), rI=dec1(r[7:], 'j'), Y=dec2(Y, 'a', 'c'), Y1=dec3(Y1, 't', 'a', 'c'))
    W = dict(cRL=list1(c[:7]), cIL=list1(c[7:]), VL=list2([f[1:4] for f in n.F]), rRL=list1(r[:7]), rIL=list1(r[7:]), YL=list2(Y), Y1L=list3(Y1), ellL=list1(ell), rlL=list1([c[a] - L[a] for a in range(7)]), rhL=list1([c[a] + H[a] for a in range(7)]), ilL=list1([c[a] - L[a] for a in range(7, 14)]), ihL=list1([c[a] + H[a] for a in range(7, 14)]))
    if form in 'BX':
        for j in range(7): W['Q%d' % j] = shift_term(n.F[j], n.F[7 + j], pc)
    if form in 'MX':
        w, c3 = [], []
        for f in n.F:
            x = [[0] * 3 for _ in range(3)]; y = [[[0] * 3 for _ in range(3)] for _ in range(3)]
            for (s, t), a in zip(UTRI2, AW): x[s][t] = f[a]
            for (u, s, t), a in zip(UTRI3, AC): y[u][s][t] = f[a]
            w.append(x); c3.append(y)
        W.update(WL=list3(w), C3L=list4(c3))
    return W


LAST = dict(L='L', R='Y1', B='ihL', M='ihL', X='ihL')


def fill(form, red, W):
    """W: one dictionary of words() a record, in the order of the text"""
    o, p, i, last = [], 0, 0, LAST[form]
    for m in MARK.finditer(red):
        k = m[1]
        if i < len(W) and k in W[i]:
            o.append(red[p:m.start()]); o.append(W[i][k]); p = m.end()
            if k == last: i += 1
    o.append(red[p:]); assert i == len(W); return ''.join(o)
