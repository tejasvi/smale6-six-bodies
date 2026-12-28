"""fixed_linear.py: inverses and solutions of small complex linear systems with the digits of the first computation on any processor.  linear.c does it; make.py compiles it and
names the library (LINEAR) and the order of the operations (FORM, 0: records made on processors with AVX-512, 1: with AVX2).  Without a library numpy itself, which gives the same digits
only with the matrix kernel of the first machine"""
import ctypes, os
import numpy as np
LIB = ctypes.CDLL(os.environ['LINEAR']) if os.environ.get('LINEAR') else None
FORM = int(os.environ.get('FORM', '0') in ('1', 'B', 'H'))      # 0 or A: the order for AVX-512, 1, B or H: the order for AVX2
def _p(a): return a.ctypes.data_as(ctypes.c_void_p)      # this pointer keeps its array
def inv(A):
    if LIB is None: return np.linalg.inv(A)
    A = np.ascontiguousarray(A, dtype=complex); m = A.shape[-1]; o = np.empty_like(A)
    if LIB.inverse(A.size // (m * m), m, _p(A), _p(o), FORM): raise ValueError('more than 16 unknowns')
    return o
def solve(A, b):
    if LIB is None: return np.linalg.solve(A, b[..., None])[..., 0]
    A = np.ascontiguousarray(A, dtype=complex); b = np.ascontiguousarray(b, dtype=complex); m = A.shape[-1]; x = np.empty_like(b); assert b.shape == A.shape[:-1]
    if LIB.solutions(A.size // (m * m), m, _p(A), _p(b), _p(x), FORM): raise ValueError('more than 16 unknowns')
    return x
OPS = {'fv': 0, 'pv': 1, 'add': 2, 'sub': 3, 'neg': 4, 'mul': 5}
class Steps:
    """a program for newton() of linear.c: steps between registers.  What hangs on constants alone is worked out here, as python does it in fevalP; a register is used again when its value is no longer needed"""
    def __init__(s, prog, out, one, npar):
        V = []; E = []                                          # value of a step that is constant, else None; the two steps it takes
        for i, q in enumerate(prog):
            at = [i - 1 - (d - 1 if d >= 1 else 0) for d in (q[2:] if q[0] == 'smul' else q[1:])] if q[0] in ('add', 'sub', 'neg', 'mul', 'smul') else []; c = [V[j] if j >= 0 else 0.0 for j in at]; v = None
            if q[0] == 'cst': v = complex(q[1] / one, q[2] / one)
            elif q[0] == 'pv' and q[1] >= npar: v = 0.0
            elif q[0] not in OPS and q[0] != 'smul': raise ValueError(q)
            elif at and None not in c: v = q[1] * c[0] if q[0] == 'smul' else c[0] + c[1] if q[0] == 'add' else c[0] - c[1] if q[0] == 'sub' else -c[0] if q[0] == 'neg' else c[0] * c[1]
            V.append(v); E.append(at if v is None else [])
        last = {j: len(prog) for j in out}
        for i in range(len(prog) - 1, -1, -1):
            if i in last:
                for j in E[i]: last.setdefault(j, i)
        k = []; R = {}; name = {}
        def const(j, v=None):
            v = complex(v if v is not None else V[j] if j >= 0 else 0.0); t = np.array([v]).tobytes()
            if t not in name: name[t] = len(k); k.append(v)
            return name[t]
        for i in sorted(last):
            if i < 0 or V[i] is not None: R[i] = const(i)
            elif prog[i][0] == 'smul': const(i, prog[i][1])
        n = len(k); free = []; S = []; ends = {}
        for j, i in last.items():
            if j >= 0 and V[j] is None: ends.setdefault(i, []).append(j)
        for i, q in enumerate(prog):
            if i not in last or V[i] is not None: continue
            if free: r = free.pop()
            else: r = n; n += 1
            R[i] = r; a = [const(i, q[1]), R[E[i][0]]] if q[0] == 'smul' else [R[j] for j in E[i]] if E[i] else [q[1]]; S.append((OPS['mul' if q[0] == 'smul' else q[0]], a[0], a[1] if len(a) > 1 else a[0], r)); free += [R[j] for j in ends.get(i, [])]
        s.args = [len(S), len(k), n, np.array(S, np.int32).reshape(-1, 4), np.array(k, complex), np.array([R[j] for j in out], np.int32)]
KNOWN = {}
def newton(fs, z, p, iters):
    """Newton's method at all points of the arrays z, p, or None where this way is not open"""
    if LIB is None or 'VO' not in fs.K or np.ndim(z[0]) != 1 or any(np.shape(q) != np.shape(z[0]) for q in (*z, *p)): return None
    k = id(fs), len(p)
    if k not in KNOWN:
        try: st = Steps(fs.K['JP'], fs.K['VO'] + [j for r in fs.K['JO'] for j in r], 2.0 ** fs.SC, len(p))     # the values of the equations are steps of the derivatives' program too
        except ValueError: st = None                        # a step that is not known here: numpy as before
        KNOWN[k] = fs, st
    if KNOWN[k][1] is None: return None
    X = np.stack(z, -1).astype(complex); P = np.ascontiguousarray(np.stack(p, -1), dtype=complex); d = np.empty_like(X); a = [_p(q) if isinstance(q, np.ndarray) else q for q in KNOWN[k][1].args]
    if LIB.newton(fs.m, len(X), len(p), _p(X), _p(P), _p(d), iters, FORM, *a): raise ValueError('more than 16 unknowns')
    return [X[:, i].copy() for i in range(fs.m)], float(np.max(np.abs(d)))
