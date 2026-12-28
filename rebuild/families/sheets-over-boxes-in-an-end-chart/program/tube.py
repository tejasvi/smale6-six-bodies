"""tube.py: the certificate of the solution over one box of parameters: centre, slopes, quadratic part, preconditioner and radii.

The box is given in the coordinates 1/rho1, rho3/rho2, 1/rho3; w, rho1, rho2 run over a box around it.  Everything but the radii is a guess in double
precision, rounded to whole numbers at the scale 2^80: the solution at the centre by Newton's method, its first and second differences, the inverse of the
Jacobian there and how it changes.  The radii come out of the exact test (exact.py).

The last digits hang on numpy and on the kernels of its library.  All files were made with the kernels for AVX2; the switches below make every processor
with AVX2 use them.  They have to be set before numpy starts, so import this module first.  Lengths of complex numbers and roots of the first equations do not
come from the C library of the machine: its versions differ in the last digit (from_glibc.py, UNITY, ROOT_A, ROOT_C)."""
import os
for _k, _v in (('OPENBLAS_CORETYPE', 'Haswell'), ('NPY_DISABLE_CPU_FEATURES', 'X86_V4 AVX512_ICL AVX512_SPR'), ('OPENBLAS_NUM_THREADS', '1'),
               ('OMP_NUM_THREADS', '1')):
    os.environ[_k] = _v
import warnings
with warnings.catch_warnings():
    warnings.simplefilter('ignore')        # numpy says so when the processor has no AVX-512 that could be switched off
    import numpy as np
import equations as E
import exact
from equations import SC, add, cst, mul, sub, var
from from_glibc import length

ROWS = E.tree()


def whole(x):
    return int(round(x * SC))


# ---------------------------------------------------------------- Newton's method: first with the exact Jacobian, then with differences
def solve(Y, P):
    for _ in range(60):
        d = np.linalg.solve(E.jacobian(Y, P), E.rows(Y, P))
        Y = Y - d
        if np.max(np.abs(d)) < 1e-15 * (1 + np.max(np.abs(Y))):
            break
    return Y


def differences(Y, P):
    f, J = E.rows(Y, P), np.zeros((10, 10), complex)
    for j in range(10):
        s = 1e-7 * max(1.0, length(float(Y[j].real), float(Y[j].imag)))      # not abs(Y[j]): its last digit hangs on the version of the C library
        Z = Y.copy()
        Z[j] += s
        J[:, j] = (E.rows(Z, P) - f) / s
    return J


def refine(Y, P):
    for _ in range(60):
        f, J = E.rows(Y, P), differences(Y, P)
        d = np.linalg.solve(J, -f)
        Y = Y + d
        if np.max(np.abs(d)) < 1e-14 * max(1, np.max(np.abs(Y))):
            break
    return Y


# ---------------------------------------------------------------- boxes
def parameters(box):
    """bounds of w, rho1, rho2 over the box (fractions)"""
    (a1, b1), (a2, b2), (a3, b3) = box
    r1 = (float(1 / b1), float(1 / a1))
    r2 = (float(1 / (b2 * b3)), float(1 / (a2 * a3)))
    lo = max(0, 1 / b3 - 1, a1 / (b2 * b3 * b3) - 1)
    hi = b1 / (a2 * a3 * a3) - 1
    return (float(lo) ** (1 / 3) * (1 - 1e-9) if lo > 0 else 0.0, r1[0], r2[0]), (float(hi) ** (1 / 3) * (1 + 1e-9), r1[1], r2[1])


def centre(box):
    lo, hi = parameters(box)
    return [(lo[k] + hi[k]) / 2 for k in range(3)], [(hi[k] - lo[k]) / 2 * (1 + 1e-9) + 2.0 / SC for k in range(3)]


def start(limit, box, steps):
    """from the solution `limit` at w = 0, rho1 = rho2 = 1 to the centre of a box"""
    lo, hi = parameters(box)
    p, Y = [(lo[k] + hi[k]) / 2 for k in range(3)], limit.copy()
    for t in np.linspace(0, 1, steps + 1)[1:]:
        Y = solve(Y, (t * p[0], 1 + t * (p[1] - 1), 1 + t * (p[2] - 1)))
    return Y


# ---------------------------------------------------------------- the certificate
def quadratic(W, pc):
    """a tree for sum W_ab (p_a - pc_a) (p_b - pc_b)"""
    r = None
    for (a, b), w in sorted(W.items()):
        re, im = whole(w.real), whole(w.imag)
        if re or im:
            x = mul(cst(re, im), mul(sub(var(a), cst(pc[a])), sub(var(b), cst(pc[b]))))
            r = x if r is None else add(r, x)
    return r or cst(0)


def moved(e, Q, memo):
    """the tree e with the unknown j replaced by unknown j + Q[j]"""
    k = id(e)
    if k not in memo:
        if e[0] == 'cst':
            r = e
        elif e[0] == 'var':
            r = add(e, Q[e[1] - 3]) if e[1] >= 3 else e
        else:
            r = (e[0],) + tuple(moved(x, Q, memo) for x in e[1:])
        memo[k] = r
    return memo[k]


def real(J):
    return np.block([[J.real, -J.imag], [J.imag, J.real]])


def certificate(Y, box):
    """Y: the solution at the centre from the search; returns the numbers of the file"""
    p, hw = centre(box)
    y = refine(Y.copy(), p)
    J = differences(y, p)

    def at(moves):
        q = list(p)
        for k, s in moves:
            q[k] += s
        return q
    step = [0.25 * h if h > 0 else 1e-6 for h in hw]
    ends, d1, d2 = [], [], {}
    for a, s in enumerate(step):
        u, v = refine(y.copy(), at([(a, s)])), refine(y.copy(), at([(a, -s)]))
        ends.append((u, v))
        d1.append((u - v) / (2 * s))
        d2[a, a] = (u - 2 * y + v) / (s * s)
    for a in range(3):
        for b in range(a + 1, 3):
            s, t = step[a], step[b]
            z = {(i, j): refine(y.copy(), at([(a, i * s), (b, j * t)])) for i in (1, -1) for j in (1, -1)}
            d2[a, b] = (z[1, 1] - z[1, -1] - z[-1, 1] + z[-1, -1]) / (4 * s * t)
    pc, h = [whole(x) for x in p], [whole(x) for x in hw]
    Q = [quadratic({(a, b): v[j] / 2 if a == b else v[j] for (a, b), v in d2.items()}, pc) for j in range(10)]
    X = np.linalg.inv(real(J))
    X1 = []
    for a, s in enumerate(step):
        u, v = ends[a]
        dJ = (real(differences(u, at([(a, s)]))) - real(differences(v, at([(a, -s)])))) / (2 * s)
        X1.append(-X @ dJ @ X)
    D = dict(pc=pc, h=h, cR=[whole(v.real) for v in y], cI=[whole(v.imag) for v in y],
             V=[[whole(d1[t][j].real) for t in range(3)] for j in range(10)] + [[whole(d1[t][j].imag) for t in range(3)] for j in range(10)],
             Y=[[whole(x) for x in r] for r in X], Y1=[[[whole(x) for x in r] for r in m] for m in X1], Q=Q)
    memo = {}
    r = exact.radii(D, [moved(e, Q, memo) for e in ROWS])
    if r is None:
        raise ArithmeticError('no radii')
    D['rR'], D['rI'] = r[:10], r[10:]
    return D


# ---------------------------------------------------------------- the solutions at w = 0, rho1 = rho2 = 1
UNITY = (('0x1.0000000000000p+0', '0x0.0p+0'), ('-0x1.ffffffffffffcp-2', '0x1.bb67ae8584cabp-1'), ('-0x1.0000000000004p-1', '-0x1.bb67ae8584ca8p-1'))      # exp(2 pi i k / 3)
ROOT_A = float.fromhex('0x1.1753e0ec6422ap+0'), float.fromhex('0x1.428a2f98d728ap-1')      # 1 / e^2 = -2i or 2i: the third root of 2i
ROOT_C = float.fromhex('0x1.428a2f98d728bp-1')      # the third root of 1/4


def limits():
    """all 972 of them in a fixed order"""
    out, w = [], [np.complex128(complex(float.fromhex(x), float.fromhex(y))) for x, y in UNITY]
    for mu in (1j * np.sqrt(1.0), -1j * np.sqrt(1.0)):
        for s in (1j, -1j):
            e = 1 / (s - 1)
            for k in range(3):
                A = np.complex128(complex(ROOT_A[0], -s.imag * ROOT_A[1])) * w[k]
                c = np.complex128(ROOT_C)
                M = np.array([[2 * A, 0, 0], [A, A, -mu], [A, -A, -mu]], dtype=complex)
                for r02, r03, r12, r13 in ((c * w[i], c * w[j], c * w[m], c * w[n]) for i in range(3) for j in range(3) for m in range(3) for n in range(3)):
                    v = -np.array([-mu * (r12 - r02) - mu * (r13 - r03), 2 * mu * r02 + mu * r12 + mu * r03, 2 * mu * r03 + mu * r13 + mu * r02])
                    a = np.linalg.solve(M, v)
                    out.append(np.array([mu, a[0], a[1], e, A, a[2], r02, r03, r12, r13], dtype=complex))
    return out
