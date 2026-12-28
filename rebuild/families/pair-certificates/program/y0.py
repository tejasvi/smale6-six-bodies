# The length of a complex number is formed after C. F. Borges, An Improved Algorithm for hypot(a,b), arXiv:1904.09481 (2019), as the GNU C Library does it.
"""y0.py : the start inverse of the pair certificates. Reads one JSON line a certificate from stdin, [xi, centre of the box over 2^64, start point as 22 hexadecimal floating-point numbers], writes y0 (11 x 11 complex numbers
over 2^64, each rounded to 20 binary digits). It is the only step with floating-point numbers, and its last digits depend on the kind of processor for which the linear algebra library was chosen (OPENBLAS_CORETYPE, set by make.py)."""
import sys, json, math
import numpy as np
import mp_pairslp_v1 as PSL
N = 11; ONE = 1 << 64; PROG = {}
try:
    from math import fma                                          # Python 3.13 and later
except ImportError:
    from fractions import Fraction
    def fma(a, b, c): return float(Fraction(a) * Fraction(b) + Fraction(c))     # the same number: exact, then rounded once


def cabs(z):
    """abs() of a complex number as the C library glibc 2.43 computes it (one fused step below the root); older ones have another last digit now and then"""
    a, b = max(abs(z.real), abs(z.imag)), min(abs(z.real), abs(z.imag)); s, d = b + b, a - b
    return a + b if b <= a * 2.0 ** -54 else math.sqrt(fma(s, a, d * d)) if s >= a else math.sqrt(fma(a, a, b * b))


def rnd20(v):
    if v == 0: return 0
    q = 2.0 ** (math.frexp(abs(v))[1] - 20); return int(round(round(v / q) * q * ONE))


def feval(prg, out, pcf, u):
    R = PSL.ceval(lambda i: pcf[i] if i < 3 else (u[i - 3] if i < 3 + len(u) else 0), prg); return np.array([R[o] for o in out], dtype=complex)


def _fast():
    """the evaluations in C (y0eval.c, the same doubles): env Y0EVAL_SO = the compiled library, else it is compiled into a temporary folder; without a compiler the Python steps run"""
    import os, ctypes
    so = os.environ.get('Y0EVAL_SO')
    if so: lib = ctypes.CDLL(so)
    else:
        import subprocess, tempfile, shutil
        d = tempfile.mkdtemp(); c = next((c for c in ('gcc', 'clang', 'cc') if shutil.which(c)), None); s = d + '/y.so'
        try: lib = ctypes.CDLL(s) if c and subprocess.run([c, '-O2', '-ffp-contract=off', '-shared', '-fPIC', '-o', s, os.path.dirname(os.path.abspath(__file__)) + '/y0eval.c'], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode == 0 else None
        finally: shutil.rmtree(d, ignore_errors=True)
        if lib is None: return None
    f = lib.y0eval; f.restype = ctypes.c_int; OP = dict(v=0, c=1, a=2, s=3, m=4, n=5, k=6, p=7, d=8); known = {}; D = ctypes.POINTER(ctypes.c_double)

    def run(pp, po, pcf, uf, J):
        k = id(pp)
        if k not in known: a = [x for i in pp for x in (OP[i[0]], *(list(i[1:]) + [0, 0, 0])[:3])]; known[k] = (pp, (ctypes.c_int64 * len(a))(*a), (ctypes.c_int * len(po))(*po))
        _, a, o = known[k]; U = np.array([uf] * (2 * N), dtype=complex); st = [1e-7 * max(1.0, cabs(v)) for v in uf]; F = np.empty((2 * N, len(po)), dtype=complex); q = np.array(pcf, dtype=float)
        for j in range(N): U[2 * j, j] = uf[j] + st[j]; U[2 * j + 1, j] = uf[j] - st[j]
        if f(a, len(pp), o, len(po), q.ctypes.data_as(D), 3, U.ctypes.data_as(D), N, 2 * N, F.ctypes.data_as(D)): raise SystemExit('y0eval')
        for j in range(N): J[:, j] = (F[2 * j] - F[2 * j + 1]) / (2 * st[j])
    return run


if __name__ == '__main__':
    FAST = _fast()
    from make import pair_prog
    for l in sys.stdin:
        xi, pc, x = json.loads(l); x = [float.fromhex(v) for v in x]; uf = [complex(x[2 * i], x[2 * i + 1]) for i in range(N)]; pp, po = pair_prog(xi); pcf = [v / ONE for v in pc]; J = np.zeros((N, N), dtype=complex)
        if FAST: FAST(pp, po, pcf, uf, J)
        else:
            for j in range(N):
                st = 1e-7 * max(1.0, cabs(uf[j])); up, um = list(uf), list(uf); up[j] += st; um[j] -= st; J[:, j] = (feval(pp, po, pcf, up) - feval(pp, po, pcf, um)) / (2 * st)
        Y = np.linalg.inv(J); print(json.dumps([[(rnd20(Y[i, j].real), rnd20(Y[i, j].imag)) for j in range(N)] for i in range(N)]), flush=True)
