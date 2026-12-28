"""linear.py: the linear algebra of the certificates in a fixed order of single steps (numbers.c), so that the last digits depend neither on the processor nor on the version of a library.
The files were made with a matrix library on three kinds of processors; its last digits depend on the kind: on the order in which a long sum is added and on which products are rounded alone.
kind 1: AVX-512, long sums in pieces of 256;  2: AVX-512, pieces of 128;  3: AVX2, pieces of 192.
The order of the steps is that of OpenBLAS and numpy (both BSD 3-Clause); their notices stand in the head of numbers.c.  No line of their code stands here."""
import ctypes, os
import numpy as np
L = ctypes.CDLL(os.environ['NUMBERS_LIB']); KIND = {1: (0, 256), 2: (0, 128), 3: (1, 192)}; P = lambda a: ctypes.c_void_p(a.ctypes.data)
OP = dict(var=0, cst=1, cstD=1, add=2, sub=3, mul=4, neg=5, kmul=6)


class Linear:
    def __init__(s, kind): s.form, s.piece = KIND[kind]

    def mul(s, A, B):
        """A @ B for complex matrices (a real one is taken as complex)"""
        A, B = np.ascontiguousarray(A, complex), np.ascontiguousarray(B, complex); k = A.shape[1]; o = np.empty((A.shape[0], B.shape[1]), complex); c = [0]
        while c[-1] < k: m = k - c[-1]; c.append(c[-1] + (s.piece if m >= 2 * s.piece else (m // 2 + 3) // 4 * 4 if m > s.piece else m))
        L.cproduct(A.shape[0], k, B.shape[1], P(A), P(B), len(c), (ctypes.c_int * len(c))(*c), P(o), s.form); return o

    def real(s, A, B):
        """A @ B for real matrices with three columns"""
        A, B = np.ascontiguousarray(A, float), np.ascontiguousarray(B, float); o = np.empty((A.shape[0], B.shape[1])); L.rproduct(A.shape[0], A.shape[1], B.shape[1], P(A), P(B), P(o)); return o

    def inverse(s, J):
        J = np.ascontiguousarray(J, complex); o = np.empty_like(J); assert L.inverse(len(J), J.shape[1], P(J), P(o), s.form) == 0; return o

    def solve(s, A, b):
        """one real system"""
        A, y = np.ascontiguousarray(A, float), np.array(b, float); assert L.solution(len(y), P(A), P(y), s.form) == 0; return y


def program(K):
    """the equations of a kernel as numbers.c reads them; constants are folded in the same order as numpy did it"""
    N, C, op, a, b, kr, ki = K.N, {}, [], [], [], [], []
    for i, t in enumerate(K.cprog):
        o = t[0]; c = None
        if o == 'cst': c = complex(t[1], t[2])
        elif o == 'cstD': c = complex(t[1], t[2]) / 2.0 ** t[3]
        elif o in ('add', 'sub', 'mul') and t[1] in C and t[2] in C: c = C[t[1]] + C[t[2]] if o == 'add' else C[t[1]] - C[t[2]] if o == 'sub' else C[t[1]] * C[t[2]]
        elif o == 'neg' and t[1] in C: c = -C[t[1]]
        elif o == 'kmul' and t[1] in C: c = complex(t[2], t[3]) * C[t[1]]
        if c is not None: C[i] = c; op.append(1); a.append(0); b.append(0); kr.append(c.real); ki.append(c.imag); continue
        op.append(OP[o]); a.append(t[1]); b.append(t[2] if o in ('add', 'sub', 'mul') else 0); kr.append(float(t[2]) if o == 'kmul' else 0.); ki.append(float(t[3]) if o == 'kmul' else 0.)
    n = len(op); I = lambda x: (ctypes.c_int * len(x))(*x); D = lambda x: (ctypes.c_double * n)(*x)
    return (n, I(op), I(a), I(b), D(kr), D(ki), N), I(K.outB)


def newton(prog, lin, X, Pm, its, tol):
    """Newton's method at all rows of X (parameters: rows of Pm): zeros, size of one more step, derivatives; not finite: the size is infinite"""
    A, out = prog; N = A[6]; X = np.array(X, complex); Pm = np.ascontiguousarray(Pm, complex); B = len(X); r = np.empty(B); J = np.empty((B, N, N), complex)
    e = L.newton(*A, B, P(X), P(Pm), out, its, ctypes.c_double(tol), P(r), P(J), lin.form); assert e in (0, 1)
    return X, (r if e == 0 else np.full(B, np.inf)), J
