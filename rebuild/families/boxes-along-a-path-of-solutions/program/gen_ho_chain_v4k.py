"""One leg of a path: follows a solution of the realified equations along the real parameter c from C0 to C1 by boxes; in each box a Taylor polynomial of degree 10 in c, a polynomial approximate inverse of degree 5 and radii, all as integers in units of 2^-128, accepted by the same integer test that Lean makes. Arithmetic: ball arithmetic with 256 bits, so the result is the same on every computer."""
import sys, time
from fractions import Fraction as Fr
import os as _os
KITPY = _os.path.dirname(_os.path.abspath(__file__))
sys.path.insert(0, KITPY)
GEN_MAXBOX = int(_os.environ.get('GEN_MAXBOX', '600'))
import slp_parse, fxlean as FL, hoct4 as hoct
from flint import acb, arb, fmpq, ctx, acb_mat
import pcont_v3 as PC
SYS, SF = (sys.argv[1], sys.argv[2])
PATH, M, Q = (int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]))
QY = Q
C0, C1, A0, OUTDIR = (Fr(sys.argv[6]), Fr(sys.argv[7]), float(sys.argv[8]), sys.argv[9])
BRANCH = sys.argv[10] if len(sys.argv) > 10 else str(PATH)
NS = 8
UP = C1 > C0
S = FL.S
import re as _re
nx = int(_re.search('^NV = (\\d+)', open(SYS).read(), _re.M).group(1))
n = 2 * nx
ctx.prec = 256
nodes, outs, names = slp_parse.parse_F(SYS)
R = []
memo = {}

def add(nd):
    if nd in memo:
        return memo[nd]
    R.append(nd)
    memo[nd] = len(R) - 1
    return memo[nd]

def bin_(t, x, y):
    if t == 'add':
        if x is None:
            return y
        if y is None:
            return x
        return add(('add', x, y))
    if y is None:
        return x
    if x is None:
        return add(('neg', y))
    return add(('sub', x, y))

def mulr(x, y):
    if x is None or y is None:
        return None
    return add(('mul', x, y) if x <= y else ('mul', y, x))
rep = {}
for k, nd in enumerate(nodes):
    t = nd[0]
    if t == 'var':
        i = nd[1]
        rep[k] = (add(('var', i)), add(('var', nx + i))) if i < nx else (add(('var', n)), None)
    elif t == 'cst':
        rep[k] = (add(('cst', nd[1])), None)
    elif t in ('add', 'sub'):
        (ar, ai), (br, bi) = (rep[nd[1]], rep[nd[2]])
        rep[k] = (bin_(t, ar, br), bin_(t, ai, bi))
    elif t == 'neg':
        ar, ai = rep[nd[1]]
        rep[k] = (add(('neg', ar)), None if ai is None else add(('neg', ai)))
    elif t == 'smul':
        ar, ai = rep[nd[2]]
        rep[k] = (add(('smul', nd[1], ar)), None if ai is None else add(('smul', nd[1], ai)))
    elif t == 'mul':
        (ar, ai), (br, bi) = (rep[nd[1]], rep[nd[2]])
        rep[k] = (bin_('sub', mulr(ar, br), mulr(ai, bi)), bin_('add', mulr(ar, bi), mulr(ai, br)))
z0 = add(('cst', 0))
routs = [rep[o][0] for o in outs] + [rep[o][1] if rep[o][1] is not None else z0 for o in outs]
ops, louts = FL.to_ops(R, routs)
print('realified program: %d ops (%d mul)' % (len(ops), sum((1 for o in ops if o[0] == 'mul'))), flush=True)
NMUL = sum((1 for o in ops if o[0] == 'mul'))
E = PC.Engine(SYS)
SD = max(M, QY)

class Ser:

    def __init__(self, c):
        c = list(c)[:SD + 1]
        self.c = c + [acb(0)] * (SD + 1 - len(c))

    @staticmethod
    def k(v):
        return Ser([acb(v)])

    def _w(self, o):
        return o if isinstance(o, Ser) else Ser.k(o)

    def __add__(self, o):
        o = self._w(o)
        return Ser([a + b for a, b in zip(self.c, o.c)])
    __radd__ = __add__

    def __sub__(self, o):
        o = self._w(o)
        return Ser([a - b for a, b in zip(self.c, o.c)])

    def __rsub__(self, o):
        return self._w(o) - self

    def __neg__(self):
        return Ser([-a for a in self.c])

    def __mul__(self, o):
        if not isinstance(o, Ser):
            return Ser([a * o for a in self.c])
        out = [acb(0)] * (SD + 1)
        for i, a in enumerate(self.c):
            if a == 0:
                continue
            for j in range(SD + 1 - i):
                out[i + j] += a * o.c[j]
        return Ser(out)
    __rmul__ = __mul__

    def __pow__(self, e):
        r = Ser.k(1)
        for _ in range(e):
            r = r * self
        return r

def A_(q):
    return arb(fmpq(q.numerator, q.denominator))

def fr(a):
    return Fr(a.mid().str(110, radius=False))

def centre_data(xs, cq):
    cA = A_(cq)
    J0 = E.Jmat(xs, cA)
    Y0 = E.pinv(J0)
    P = [[xs[i]] + [acb(0)] * SD for i in range(nx)]
    for k in range(1, SD + 1):
        Fk = E.M.F(*[Ser(P[i]) for i in range(nx)] + [Ser([acb(cA), acb(1)])])
        e = acb_mat([[Fk[j].c[k]] for j in range(nx)])
        pk = -(Y0 * e)
        for i in range(nx):
            P[i][k] = pk[i, 0].mid()
    Jser = E.M.J(*[Ser(P[i]) for i in range(nx)] + [Ser([acb(cA), acb(1)])])

    def Jk(k):
        return acb_mat([[Jser[j * nx + l].c[k] if isinstance(Jser[j * nx + l], Ser) else Jser[j * nx + l] if k == 0 else acb(0) for l in range(nx)] for j in range(nx)])
    Js = [Jk(k) for k in range(QY + 1)]
    Ys = [Y0]
    for k in range(1, QY + 1):
        acc = acb_mat(nx, nx)
        for j in range(1, k + 1):
            acc = acc + Js[j] * Ys[k - j]
        Ys.append(E.point(-(Y0 * acc), nx, nx))
    return ([[P[i][k] for k in range(M + 1)] for i in range(nx)], Ys)

def realify_mat(Mc):
    out = [[0] * n for _ in range(n)]
    for j in range(nx):
        for k in range(nx):
            re, im = (fr(Mc[j, k].real), fr(Mc[j, k].imag))
            out[j][k] = re
            out[j][nx + k] = -im
            out[nx + j][k] = im
            out[nx + j][nx + k] = re
    return [[round(v * S) for v in row] for row in out]
import json

def cont(xs, ca, cb):
    lo = min(ca, cb)
    steps = max(1, int(abs(cb - ca) / (lo * Fr(1, 200))) + 1)
    for s_ in range(1, steps + 1):
        cn = ca + (cb - ca) * s_ / steps
        Vv = E.vel(xs, A_(ca + (cb - ca) * (s_ - 1) / steps))
        xs = [(xs[i] + Vv[i] * acb(A_((cb - ca) / steps))).mid() for i in range(nx)]
        xs, ok = E.newton(xs, A_(cn))
        assert ok
    return xs

def peval(row, d):
    acc = Fr(0)
    for c in reversed(row):
        acc = acc * d + c
    return acc

def try_box(xs_c, cg, hN, rmin):
    cqq = Fr(cg, S)
    xs2, ok = E.newton(xs_c, A_(cqq))
    assert ok
    P, Ys = centre_data(xs2, cqq)
    Pg = [[round(fr(P[i][k].real) * S) for k in range(M + 1)] for i in range(nx)] + [[round(fr(P[i][k].imag) * S) for k in range(M + 1)] for i in range(nx)]
    Yg = [realify_mat(Y) for Y in Ys]
    return finish_box(dict(cg=cg, hN=hN, Pg=Pg, Yg=Yg, xs=xs2), rmin)

def finish_box(b, rmin):
    PN = [[Bn + v for v in row] for row in b['Pg']]
    YN = [[[Bn + b['Yg'][k][i][j] for k in range(Q + 1)] for j in range(n)] for i in range(n)]
    r = [max(1, x) for x in rmin]
    for it in range(48):
        K, okh = hoct.kRad(n, M, Q, ops, louts, PN, r, Bn + b['cg'], b['hN'], YN)
        if not okh:
            return None
        if all((k < ri for k, ri in zip(K, r))):
            out = dict(b)
            out.update(r=r, K=K, kr=max((k / ri for k, ri in zip(K, r))))
            return out
        if it < 8:
            r = [max(2 * r[i], 2 * K[i], rmin[i]) for i in range(n)]
        else:
            r = [max(r[i], K[i], rmin[i]) * 21 // 20 + 1 for i in range(n)]
        if max(r) > S // 1000:
            return None
    return None
Bn = hoct.B
lines = [l for l in open(SF) if not l.startswith('#')]
v = [arb(x) for x in lines[PATH].split()]
xs = [acb(v[2 * i], v[2 * i + 1]) for i in range(len(v) // 2)]
if len(xs) == nx - 1 and nx == 11:
    x2_, s_, t_ = (xs[7], xs[8], xs[9])
    xs = xs[:7] + [-(t_ * x2_ + acb(A_(C0))) / s_] + xs[7:]
assert len(xs) == nx
xs, ok = E.newton(xs, A_(C0))
assert ok
import os
os.makedirs(OUTDIR, exist_ok=False)
a = A0
boxes = []
t00 = time.time()
fails = 0
cE = round(C0 * S)
cEnd = round(C1 * S / 16) * 16
assert cE % 16 == 0
cprev = C0
SEAMS = [round(Fr(x) * S / 16) * 16 for x in (['10', '100', '1000'] if UP else ['1', '1/10', '1/100', '1/1000', '1/10000'])]
stall_c = None

def ident_need(prev, b):
    if UP:
        dp, db = (Fr(prev['hN'], S), Fr(-b['hN'], S))
    else:
        dp, db = (Fr(-prev['hN'], S), Fr(b['hN'], S))
    return [int((abs(peval([Fr(c) for c in prev['Pg'][i]], dp) - peval([Fr(c) for c in b['Pg'][i]], db)) + prev['K'][i]) * Fr(5, 4)) + 2 for i in range(n)]

def ident_rev_ok(prev, b):
    if UP:
        dp, db = (Fr(prev['hN'], S), Fr(-b['hN'], S))
    else:
        dp, db = (Fr(-prev['hN'], S), Fr(b['hN'], S))
    return all((int((abs(peval([Fr(c) for c in prev['Pg'][i]], dp) - peval([Fr(c) for c in b['Pg'][i]], db)) + b['K'][i]) * Fr(5, 4)) + 2 < prev['r'][i] for i in range(n)))
NREV = [0]
import math, os as _os2
CHIST = []
CRAWL_N = int(_os2.environ.get('GEN_CRAWL_N', '20'))
CRAWL_FRAC = float(_os2.environ.get('GEN_CRAWL_FRAC', '0.01'))
while cE < cEnd if UP else cE > cEnd:
    if len(boxes) >= GEN_MAXBOX:
        stall_c = cE
        print('STALL: box cap %d reached at c %.9e; leg ends at the last box' % (GEN_MAXBOX, float(Fr(cE, S))), flush=True)
        break
    t0 = time.time()
    cf = Fr(cE, S)
    hN = int(a * float(cf) / (1 + a) * S) if not UP else int(a * float(cf) / (1 - a) * S) if a < 0.9 else int(a * float(cf) * S)
    while True:
        if UP:
            tgt = min([sm for sm in SEAMS if sm > cE] + [cEnd])
            if cE + 2 * hN >= tgt:
                hN = (tgt - cE) // 2
        else:
            tgt = max([sm for sm in SEAMS if sm < cE] + [cEnd])
            if cE - 2 * hN <= tgt:
                hN = (cE - tgt) // 2
        hN = hN // 8 * 8 if hN >= 8 else 8
        cg = cE + hN if UP else cE - hN
        try:
            xs_c = cont(xs, cprev, Fr(cg, S))
            b = try_box(xs_c, cg, hN, [0] * n)
        except AssertionError:
            b = None
        if b is not None and boxes and ident_rev_ok(boxes[-1], b):
            NREV[0] += 1
        elif b is not None and boxes:
            need = ident_need(boxes[-1], b)
            if any((need[i] >= b['r'][i] for i in range(n))):
                xsb = b['xs']
                b = finish_box(b, [max(need[i], b['r'][i]) for i in range(n)])
                if b is not None:
                    b['xs'] = xsb
            if b is not None:
                need = ident_need(boxes[-1], b)
                assert all((need[i] < b['r'][i] * Fr(5, 4) for i in range(n)))
        if b is not None:
            break
        fails += 1
        hN = int(hN * 0.8)
        if hN < float(cf) * 1e-07 * S:
            break
    if b is None:
        stall_c = cE
        print('STALL: half-width below 1e-7 c at c %.9e; leg ends at the last box' % float(cf), flush=True)
        break
    xs = b.pop('xs')
    cprev = Fr(cg, S)
    boxes.append(b)
    CHIST.append(cg)
    if len(CHIST) > CRAWL_N and abs(math.log(CHIST[-1] / CHIST[-1 - CRAWL_N])) < CRAWL_FRAC:
        cE = cg + hN if UP else cg - hN
        stall_c = cE
        print('STALL: crawling (the last %d boxes moved c by less than %g relative) at c %.9e; leg ends here' % (CRAWL_N, CRAWL_FRAC, float(Fr(cE, S))), flush=True)
        print('box %d: c~ %.6e h %.4e (h/c %.4f) K/r %.3f max r %.1e  fails %d  %.0f s' % (len(boxes) - 1, cg / S, hN / S, hN / cg, b['kr'], max(b['r']) / S, fails, time.time() - t0), flush=True)
        break
    print('box %d: c~ %.6e h %.4e (h/c %.4f) K/r %.3f max r %.1e  fails %d  %.0f s' % (len(boxes) - 1, cg / S, hN / S, hN / cg, b['kr'], max(b['r']) / S, fails, time.time() - t0), flush=True)
    cE = cg + hN if UP else cg - hN
    a = min(1.15 * hN / cg, 0.5) if b['kr'] < 0.9 else hN / cg

def horner_iv(coeffs, D):
    acc = FL.ZERO
    for c in reversed(coeffs):
        acc = FL.iadd(FL.pt(c), FL.imul(D, acc))
    return acc
for b in boxes:
    hN = b['hN']
    w = 2 * hN // NS
    assert w * NS == 2 * hN
    H = []
    for s_ in range(NS):
        D = (s_ * w - hN, (s_ + 1) * w - hN, hN)
        row = []
        for l in range(n):
            E = horner_iv(b['Pg'][l], D)
            assert E[2] <= FL.AMAX
            lo, hi = (E[0] - b['K'][l], E[1] + b['K'][l])
            cen = (lo + hi) // 2
            rad = max(cen - lo, hi - cen) + 2
            row.append([cen, rad])
        H.append(row)
    b['H'] = H
boxes.sort(key=lambda b: -b['cg'])
dirs = ['up' if UP else 'dn'] * max(0, len(boxes) - 1)
with open(OUTDIR + '/boxes.jsonl', 'w') as fo:
    for b in boxes:
        fo.write(json.dumps({k_: b[k_] for k_ in ('cg', 'hN', 'Pg', 'Yg', 'r', 'K', 'kr', 'H')}) + '\n')
json.dump({'ops': ops, 'outs': louts, 'n': n, 'm': M, 'q': Q, 'path': PATH, 'branch': BRANCH, 'c0': str(max(C0, C1)), 'c1': str(min(C0, C1)), 'sys': SYS, 'sols': SF, 'start_c': str(C0), 'dirs': dirs, 'ns': NS, 'stall_c': None if stall_c is None else str(Fr(stall_c, S)), 'seams': [str(Fr(x, S)) for x in SEAMS]}, open(OUTDIR + '/meta.json', 'w'))

def dec(x, digits=40):
    from decimal import Decimal, getcontext
    getcontext().prec = digits
    return str(Decimal(x) / Decimal(S))

def dec_exact(x):
    from decimal import Decimal, getcontext
    getcontext().prec = 200
    return str(Decimal(x) / Decimal(S))
with open(OUTDIR + '/hulls.txt', 'w') as fh:
    fh.write('# hull lines: branch_id c_lo c_hi | per complex coordinate re_c re_r im_c im_r ; c exact (x/2^128 in decimal), hull centre/radius to 40 digits, radius rounded up; Lean-checked hulls are the exact grid data in boxes.jsonl H\n')
    for b in boxes:
        hN = b['hN']
        w = 2 * hN // NS
        for s_ in range(NS):
            clo, chi = (b['cg'] - hN + s_ * w, b['cg'] - hN + (s_ + 1) * w)
            parts = []
            for l in range(nx):
                (cr, rr_), (ci, ri) = (b['H'][s_][l], b['H'][s_][nx + l])
                parts.append('%s %s %s %s' % (dec(cr), dec(rr_ + 1), dec(ci), dec(ri + 1)))
            fh.write('%s %s %s | %s\n' % (BRANCH, dec_exact(clo), dec_exact(chi), ' '.join(parts)))
with open(OUTDIR + '/coeffs.txt', 'w') as fc:
    fc.write('# centre curves: branch_id c~ h | per real coordinate (re 0..nx-1, im 0..nx-1) m+1 coefficients of P(d), d = c - c~ (all x/2^128 as integers) | K | r\n')
    for b in boxes:
        fc.write('%s %d %d | %s | %s | %s\n' % (BRANCH, b['cg'], b['hN'], ' ; '.join((' '.join(map(str, row)) for row in b['Pg'])), ' '.join(map(str, b['K'])), ' '.join(map(str, b['r']))))
print('DONE path %s: %d boxes from c %s to %s, %d retries, %d pairs by the reverse identity, %.0f s%s' % (BRANCH, len(boxes), C0, C1, fails, NREV[0], time.time() - t00, '' if stall_c is None else ' (STALLED at c %.9e)' % (stall_c / S)), flush=True)
