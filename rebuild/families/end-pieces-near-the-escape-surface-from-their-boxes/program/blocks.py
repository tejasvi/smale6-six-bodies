"""blocks.py: the parts of the files that are computed: records of all solutions over a box, the box of the sheet, and the certificate of a sheet point with its eight further unknowns.
Only what follows from the box is computed: centres, slopes, near-inverses, directions. The radii, and what excludes a solution, are read from the table; no test of the kernel is computed here."""
import re
import numpy as np
import mpmath as mp
from solutions import SC, S3C, solutions, inverse


def ints(s): return [int(x) for x in re.findall(r'-?\d+', s)]
def li(xs): return '[' + ', '.join('(%d)' % x for x in xs) + ']'
def lli(rows): return '[' + ', '.join(map(li, rows)) + ']'


def fields(D):
    return ('  pc := fun t => (%s).getD t 0\n  h := fun t => (%s).getD t 0\n  cR := fun j => (%s).getD j 0\n  cI := fun j => (%s).getD j 0\n  V := fun a t => ((%s : List (List Int)).getD a []).getD t 0\n'
            '  rR := fun j => (%s).getD j 0\n  rI := fun j => (%s).getD j 0\n  Y := fun a c => ((%s : List (List Int)).getD a []).getD c 0\n' % (*(li(D[k]) for k in ('pc', 'h', 'cR', 'cI')), lli(D['V']), li(D['rR']), li(D['rI']), lli(D['Y'])))


# ---- the records of a box
def numbers(text, k):
    """box and third mass of the k-th list of records"""
    pc, h = (ints(re.search(r'def %s%s : List Int := \[([^\n]*)\]' % (n, k), text)[1]) for n in ('pc', 'h'))
    return pc, h, ints(re.search(r'\(aff ((?:\(-?\d+\) ?){3})\) pc%s h%s recs%s\b' % (k, k, k), text)[1])


def records(pc, A, mark):
    """the solutions in the order of the file. A letter of the first word is the place of a solution when they are sorted by their centres; the second word says what excludes it: g, the direction of the sum
    of all m_j y_j^3; r, its smallest and its largest coordinate; o, nothing, it stays. Then the radii, eight for each."""
    order, ends, *radii = mark.split(' '); s = solutions(pc, A)
    if len(s) != len(order): raise ArithmeticError('%d solutions found, not %d' % (len(s), len(order)))
    out = []
    for i, c in enumerate(order): D = dict(s[ord(c) - 97]); r = list(map(int, radii[8 * i:8 * i + 8])); D['rR'], D['rI'] = r[:4], r[4:]; D['end'] = '.r %d %d' % D['r'] if ends[i] == 'r' else '.g (%d) (%d)' % (D['g'] if ends[i] == 'g' else (0, 0)); out.append(D)
    return out


def record(D):
    return '  { cR := %s, cI := %s,\n    V := %s,\n    rR := %s, rI := %s,\n    Y := %s,\n    Z := %s,\n    jn := %d, kill := %s }' % (li(D['cR']), li(D['cI']), lli(D['V']), li(D['rR']), li(D['rI']), lli(D['Y']), lli(D['Z']), D['jn'], D['end'])


# ---- the box of the sheet: y0 .. y3 and the mass n as functions of t1, t2
def sheetF(x, t):
    y = x[:4]; n = x[4]
    m = [1.0, t[0], t[1], n]
    F = [y[i] ** 2 - sum(m[j] * y[j] for j in range(4) if j != i) for i in range(4)] + [sum(m[j] * y[j] ** 3 for j in range(4))]
    J = np.zeros((5, 5), dtype=complex)
    for i in range(4):
        for j in range(4):
            J[i, j] = 2 * y[i] if i == j else -m[j]
        J[i, 4] = -y[3] if i != 3 else 0.0
    for j in range(4):
        J[4, j] = 3 * m[j] * y[j] ** 2
    J[4, 4] = y[3] ** 3
    Ft = np.zeros((5, 2), dtype=complex)
    for i in range(4):
        if i != 1: Ft[i, 0] = -y[1]
        if i != 2: Ft[i, 1] = -y[2]
    Ft[4, 0] = y[1] ** 3; Ft[4, 1] = y[2] ** 3
    return np.array(F), J, Ft


SCQ = [1, 1, 64, 32, 16, 4, 2, 2]
PAIRS = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]


def realified(J):
    """the near-inverse of a complex matrix, as a real one of twice the size"""
    n = J.shape[0]; J = mp.matrix([[mp.mpc(complex(J[i, j])) for j in range(n)] for i in range(n)]); R = mp.matrix(2 * n, 2 * n)
    for i in range(n):
        for j in range(n):
            R[i, j] = mp.re(J[i, j]); R[i, n + j] = -mp.im(J[i, j]); R[n + i, j] = mp.im(J[i, j]); R[n + i, n + j] = mp.re(J[i, j])
    Ri = mp.inverse(R); return [[int(mp.nint(SC * Ri[a, c])) for c in range(2 * n)] for a in range(2 * n)]


def sheet_box(R, pc, h, A, radii):
    """out of the record R of the solution that stays: centre and slopes, and the near-inverse"""
    A0, A1, A2 = A; C = A0 * SC + A1 * pc[0] + A2 * pc[1]; V = R['V']; cR = R['cR'] + [C // SC]; cI = R['cI'] + [0]
    J = sheetF(np.array([complex(cR[j], cI[j]) / SC for j in range(5)]), (pc[0] / SC, pc[1] / SC))[1]
    return {'pc': [pc[0], pc[1], S3C], 'h': [h[0], h[1], 1], 'cR': cR, 'cI': cI, 'V': [[V[j][0], V[j][1], V[j][3]] for j in range(4)] + [[A1, A2, 0]] + [[V[4 + j][0], V[4 + j][1], V[4 + j][3]] for j in range(4)] + [[0, 0, 0]],
            'rR': radii[:5], 'rI': radii[5:], 'Y': realified(J)}


# ---- a point of the sheet with eight further unknowns, quotients of powers of y0 .. y3
def resid_jac(x, t):
    """numerical F13 and its Jacobian in the 13 unknowns + parameter derivatives (t1, t2)"""
    y = x[:4]; n = x[4]; w = x[5:]
    m = [1.0, t[0], t[1], n]
    F = [y[i] ** 2 - sum(m[j] * y[j] for j in range(4) if j != i) for i in range(4)] + [sum(m[j] * y[j] ** 3 for j in range(4))]
    F += [SCQ[0] * w[0] * y[3] ** 3 - y[1] ** 3, SCQ[1] * w[1] * y[3] ** 3 - y[2] ** 3]
    for p, (i, j) in enumerate(PAIRS):
        F.append(SCQ[2 + p] * w[2 + p] * (y[i] * y[j]) ** 2 - y[3] ** 4)
    J = np.zeros((13, 13), dtype=complex)
    eps = 1e-7
    for c in range(13):
        dx = np.zeros(13, dtype=complex); dx[c] = eps
        F1 = resid_jac_F(x + dx, t); F0 = resid_jac_F(x - dx, t)
        J[:, c] = (F1 - F0) / (2 * eps)
    Ft = np.zeros((13, 2), dtype=complex)
    for c in range(2):
        tt = list(t); tt[c] += 1e-7; F1 = resid_jac_F(x, tt); tt[c] -= 2e-7; F0 = resid_jac_F(x, tt)
        Ft[:, c] = (F1 - F0) / 2e-7
    return np.array(F), J, Ft


def resid_jac_F(x, t):
    y = x[:4]; n = x[4]; w = x[5:]
    m = [1.0, t[0], t[1], n]
    F = [y[i] ** 2 - sum(m[j] * y[j] for j in range(4) if j != i) for i in range(4)] + [sum(m[j] * y[j] ** 3 for j in range(4))]
    F += [SCQ[0] * w[0] * y[3] ** 3 - y[1] ** 3, SCQ[1] * w[1] * y[3] ** 3 - y[2] ** 3]
    for p, (i, j) in enumerate(PAIRS):
        F.append(SCQ[2 + p] * w[2 + p] * (y[i] * y[j]) ** 2 - y[3] ** 4)
    return np.array(F)


def sheet_point(numbers, t1c, t1h, t2c, t2h):
    """centre (13 numbers) and slopes (26) are given as double numbers, then the 26 radii; the near-inverse is computed"""
    c = [float(x) for x in numbers[:13]]; v = [float(x) for x in numbers[13:39]]; r = list(map(int, numbers[39:])); tc = (t1c / 2 ** 24, t2c / 2 ** 24); th = (t1h / 2 ** 24, t2h / 2 ** 24)
    return {'pc': [int(round(tc[0] * SC)), int(round(tc[1] * SC)), S3C], 'h': [int(round(th[0] * SC)) + 1, int(round(th[1] * SC)) + 1, 1], 'cR': [int(round(x * SC)) for x in c], 'cI': [0] * 13,
            'V': [[int(round(v[2 * j] * SC)), int(round(v[2 * j + 1] * SC)), 0] for j in range(13)] + [[0, 0, 0]] * 13, 'rR': r[:13], 'rI': r[13:], 'Y': realified(resid_jac(np.array(c, dtype=complex), tc)[1])}


def block(marks, text, other):
    """what stands at the marks; other(module) gives wording and marks of another file of this folder"""
    out = []; D = None
    for m, before in zip(marks, text.split('\x01')):
        if m[0] == 'R': pc, h, A = numbers(text, re.findall(r'def recs(\d*) : List Rec := $', before)[0]); out.append('[\n' + ',\n'.join(map(record, records(pc, A, m[1:]))) + '\n  ]')
        elif m[0] == 'X':
            t, w = other(re.search(r'import (\w+\.EPX\.\S+_M)\n', text)[1]); pc, h, A = numbers(t, ''); R = records(pc, A, w[0][1:])[int(re.search(r'recs\.get ⟨(\d+), by decide⟩', text)[1])]
            D = sheet_box(R, pc, h, A, ints(m[1:])); out.append(fields(D))
        elif m[0] == 'F': D = sheet_point(m[1:].split(' '), *ints(re.search(r'LeafD := ⟨\d+, ([^(]*)', text)[1])[:4]); out.append(fields(D))
        elif m[0] == 'Z': out.append(lli(inverse(D['Y'])))
    return out
