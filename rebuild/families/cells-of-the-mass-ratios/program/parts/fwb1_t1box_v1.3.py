#!/usr/bin/env python3
"""exact data for the kill T1 over a whole box (Lean: FWSG.PairT:
one(C, ci, hi, EX, UNK)       one zero, unknowns P or Z<k>: dict(X, U, S, r, D) or None
two(C, ci, hi, EX, UNK, J)    two zeros, unknowns P: dict(kind 'T', Y, E, O, w, S, r, D) or dict(kind 'T2', Y, E, O, d, A, B, S, r, D, D2) or None
C: cen_st, rinN of the box.  lean(d, ..): the Lean text of the data."""
import sys, os, math
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [HERE, HERE + '/t1']
import disc_emit_v3 as DE
from fwb1_chartZ_v1 import T6
T64 = 1 << 64; T6 = [tuple(m) for m in T6]; I0 = T6.index((0, 0, 0)); others = lambda s: [i for i in range(4) if i != s]; PQ = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
def digs(s):
    s = int(s); o = []
    for _ in range(len(T6)): f = s & ((1 << 96) - 1); s >>= 96; o.append(-(f >> 1) if f & 1 else f >> 1)
    return o
EVEN = [i != I0 and all(e % 2 == 0 for e in m) for i, m in enumerate(T6)]
def rg(d, s):
    """(centre, radius) of the polynomial over the cube and s: monomials with even exponents lie in [0, 1] (FWSG.K.rgL)"""
    c2 = 2 * d[I0]; s2 = 2 * s
    for i, v in enumerate(d):
        if v == 0 or i == I0: continue
        if EVEN[i]: c2 += v; s2 += abs(v)
        else: s2 += 2 * abs(v)
    v = c2 // 2; return v, (abs(c2 - 2 * v) + s2 + 1) // 2
def ball(C, N, j):
    """the ball of the unknown j over the box: range of the centre polynomial + inner radius"""
    a, ra = rg(digs(C['cen_st'][j][0][0]), int(C['rinN'][j])); b, rb = rg(digs(C['cen_st'][j][0][1]), int(C['rinN'][N + j])); return a, b, max(ra, rb)
def mul(x, y): return (x[0] * y[0] - x[1] * y[1]) // T64, (x[0] * y[1] + x[1] * y[0]) // T64, ((abs(x[0]) + abs(x[1])) * y[2] + (abs(y[0]) + abs(y[1])) * x[2] + 2 * (x[2] * y[2])) // T64 + 2
def add(x, y): return x[0] + y[0], x[1] + y[1], x[2] + y[2]
def sub(x, y): return x[0] - y[0], x[1] - y[1], x[2] + y[2]
def up(x): return abs(x[0]) + abs(x[1]) + 2 * x[2]
Z0 = (0, 0, 0); ONE = (T64, 0, 0)
def masses(ci, hi, EX, r=3, S=1 << 40):
    """ml a <= S m_a / m_r <= mh a over the box, the best whole numbers of FWSG.K.msOK"""
    lo = [max(0, int(c) - int(h)) for c, h in zip(ci, hi)]; up_ = [max(0, int(c) + int(h)) for c, h in zip(ci, hi)]; ml, mh = [], []
    pr = lambda f, e: f[0] ** e[0] * f[1] ** e[1] * f[2] ** e[2]
    for a in range(4):
        A = [max(0, EX[k][a] - EX[k][r]) for k in range(3)]; B = [max(0, EX[k][r] - EX[k][a]) for k in range(3)]; u, v = 1 << (64 * sum(A)), 1 << (64 * sum(B))
        ml.append(S * pr(lo, A) * v // (pr(up_, B) * u)); d = pr(lo, B) * u
        if d == 0: return None
        mh.append(-((-S * pr(up_, A) * v) // d))
    return ml, mh
def disc(M, U, rr): q = dict(ml=M[0], mh=M[1], cr=[u[0] for u in U], ci=[u[1] for u in U], r=rr); s = DE.solve(q); assert s is None or DE.check(s); return s
def one(C, ci, hi, EX, UNK):
    X = [Z0] * 10
    for j in (range(4, 10) if UNK == 'P' else range(3, 10)): X[j] = ball(C, 10, j)
    if UNK == 'P': U = X[4:10]
    elif UNK[0] == 'Z':
        pl = others(int(UNK[1])) + [int(UNK[1])]; s2 = mul(X[3], X[3]); U = [None] * 6; px = lambda i, j: PQ.index(tuple(sorted((pl[i], pl[j]))))
        for (i, j), v in (((0, 1), mul(s2, X[4])), ((0, 2), mul(s2, X[5])), ((1, 2), mul(s2, X[6])), ((0, 3), X[7]), ((1, 3), X[8]), ((2, 3), X[9])): U[px(i, j)] = v
    else: return None
    M = masses(ci, hi, EX); D = M and disc(M, U, [2 * u[2] for u in U]); return D and dict(kind='T', X=X, U=U, S=1 << 40, r=3, D=D)
hpl = lambda J, j: 10 + j if j < J else 9 + j
def two(C, ci, hi, EX, UNK, J):
    if UNK != 'P': return None
    Y = [Z0] * 20
    for j in set(range(4, 10)) | {hpl(J, j) for j in range(4, 10) if j != J} | {19}: Y[j] = ball(C, 20, j)
    E = Y[4:10]; O = [ONE if j == J else Y[hpl(J, j)] for j in range(4, 10)]; w = math.isqrt(up(Y[19]) * T64) + 1; M = masses(ci, hi, EX)
    if not M: return None
    D = disc(M, E, [2 * e[2] + (w * up(o) // T64 + 1) for e, o in zip(E, O)]); b = dict(Y=Y, E=E, O=O, S=1 << 40, r=3)
    if D: return dict(b, kind='T', w=w, D=D)
    # a disc per zero: a root of D in the ball d
    a = complex(Y[19][0], Y[19][1]) / 2. ** 64; s = a ** .5
    if abs(s) == 0: return None
    dc = (int(round(s.real * 2. ** 64)), int(round(s.imag * 2. ** 64))); lo = max(abs(dc[0]), abs(dc[1]))
    if lo == 0: return None
    e = up(sub(Y[19], mul((*dc, 0), (*dc, 0)))) * T64; d = (*dc, -(-e // lo))
    if d[2] > lo // 2: return None
    A = [add(x, mul(d, o)) for x, o in zip(E, O)]; B = [sub(x, mul(d, o)) for x, o in zip(E, O)]; D1 = disc(M, A, [2 * u[2] for u in A]); D2 = D1 and disc(M, B, [2 * u[2] for u in B])
    return dict(b, kind='T2', d=d, A=A, B=B, D=D1, D2=D2) if D2 else None
bl = lambda x: '⟨%s, %s, %d⟩' % (*['(%d)' % v if v < 0 else '%d' % v for v in x[:2]], x[2]); bls = lambda n, L: 'def %s : List FWSG.K.Bl := [%s]' % (n, ', '.join(bl(x) for x in L))
def dat(n, s): L = lambda l: '[' + ', '.join('(%d)' % x if x < 0 else '%d' % x for x in l) + ']'; return 'def %s : FFarGap1.T1Disc.Dat := { %s }' % (n, ', '.join('%s := %s' % (k, L(s[k]) if isinstance(s[k], list) else s[k]) for k in ('ml', 'mh', 'cr', 'ci', 'r', 'd', 'a', 'c', 'md', 'lo', 'up', 'v', 'ls', 'ua', 'C1', 'C2')))
DK = '(by decide +kernel)'
def lean_one(q, RO, ok, name='kill', st=None):
    """data and the theorem of the kill; RO = the conversion, ok = proof of C.ok, st = statement"""
    return [bls('tX', q['X']), bls('tU', q['U']), dat('tD', q['D']), 'theorem %s : %s :=' % (name, st), '  FWSG.K.ka_of_t1 (FWSG.K.t1_one %s %s okc loc rfl (X := tX) (U := tU) (r := %d) (S := %d) (D := tD) %s)' % (RO, ok, q['r'], q['S'], ' '.join([DK] * 5))]
def lean_two(q, RO, ok, name='kl', st=None):
    L = [bls('tY', q['Y']), bls('tE', q['E']), bls('tO', q['O']), dat('tD', q['D'])]
    if q['kind'] == 'T': return L + ['theorem %s : %s :=' % (name, st), '  FWSG.K.ka_of_t1 (FWSG.K.t1_two %s %s okc loc rfl (Y := tY) (E := tE) (O := tO) (w := %d) (r := %d) (S := %d) (D := tD) %s)' % (RO, ok, q['w'], q['r'], q['S'], ' '.join([DK] * 5))]
    return L + [dat('tD2', q['D2']), bls('tA', q['A']), bls('tB', q['B']), 'theorem %s : %s :=' % (name, st),
                '  FWSG.K.ka_of_t1 (FWSG.K.t1_twoS %s %s okc loc rfl (Y := tY) (E := tE) (O := tO) (A := tA) (B := tB) (d := %s) (r := %d) (r\' := %d) (S := %d) (S\' := %d) (D := tD) (D\' := tD2) %s)' % (RO, ok, bl(q['d']), q['r'], q['r'], q['S'], q['S'], ' '.join([DK] * 10))]
if __name__ == '__main__':   # fwb1_t1box_v1.py NP CERT.pkl.gz ..: exact pass counts of T1 on two-zero boxes, and of the forms H (floating point) or T1
    import pickle, gzip, multiprocessing as mp; sys.set_int_max_str_digits(0); NP = int(sys.argv[1])
    def job(f):
        d = pickle.load(gzip.open(f)); EX = [list(map(int, r)) for r in d['EX']]; BX = [b for b in d['boxes'] if b['kind'].lower() == 'two' and b['rc'] == 0 and b['C']]; r = [two(b['C'], b['ci'], b['hi_'], EX, d['unk'], int(b['J'])) for b in BX]
        from fwb1_killtest_v1 import kills
        h = [kills(b, d['unk'], EX)[1] > .003 for b in BX]; bad = [b['number'] for b, q, g in zip(BX, r, h) if q is None and not g]
        return os.path.basename(f), d['unk'], len(BX), sum(q is not None and q['kind'] == 'T' for q in r), sum(q is not None and q['kind'] == 'T2' for q in r), sum(q is None for q in r), 'H', sum(h), 'neither', len(bad), ' '.join(map(str, bad[:12]))
    with mp.get_context('fork').Pool(NP) as P:
        for r in P.imap(job, sys.argv[2:]): print('\t'.join(map(str, r)), flush=True)
