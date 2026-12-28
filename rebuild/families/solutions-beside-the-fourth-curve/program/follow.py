"""follow.py: solutions carried along a straight line. The way is walked in double precision; only at its end the solution is computed to 60 digits (polish), so the way leaves no trace in the numbers, it only decides which solution is meant."""
import rows
from big import D, big, nearest


def solve(M, b):
    """linear equations, complex numbers, largest pivot"""
    n = len(b); M = [r + [x] for r, x in zip(M, b)]
    for i in range(n):
        k = max(range(i, n), key=lambda r: abs(M[r][i])); M[i], M[k] = M[k], M[i]
        if not M[i][i]: raise ZeroDivisionError
        for r in range(i + 1, n):
            c = M[r][i] / M[i][i]
            if c: M[r] = [x - c * y for x, y in zip(M[r], M[i])]
    x = [0] * n
    for i in reversed(range(n)): x[i] = (M[i][n] - sum(M[i][k] * x[k] for k in range(i + 1, n))) / M[i][i]
    return x
def quick(prog, out, P, U):
    """Newton's method in double precision; None if it does not settle"""
    n = len(U); last = 9e9
    for it in range(30):
        R, G = rows.run(prog, P + U, der=range(4, 4 + n)); s = [max(abs(x) for x in G[o]) for o in out]; d = solve([[x / m for x in G[o]] for o, m in zip(out, s)], [-R[o] / m for o, m in zip(out, s)]); U = [x + y for x, y in zip(U, d)]; e = max(abs(x) / (abs(y) + 1e-9) for x, y in zip(d, U))
        if e < 1e-12 or e < 1e-7 and e >= last / 4: return U
        last = e
    return None
def walk(prog, out, A, B, U, near, first=1.0):
    """from A to B (parameters and q); near(V, U) says whether the solution moved little enough, else the step is halved"""
    A, B, U = [complex(x) for x in A], [complex(x) for x in B], [complex(x) for x in U]; t, h, n = 0.0, first, 0
    while t < 1:
        n += 1; h = min(h, 1 - t); w = t + h
        try: V = quick(prog, out, B if w >= 1 else [x + (y - x) * w for x, y in zip(A, B)], U)
        except (ZeroDivisionError, OverflowError): V = None
        if V is not None and near(V, U): U, t = V, w; h *= 2
        else: h /= 2
        if n > 900 or h < 1e-9: raise SystemExit('a solution is lost on its way')
    return U
def polish(prog, out, P, U):
    """the solution at the place P (three parameters and q) to 60 digits, and the matrix of derivatives"""
    n = len(U); P = [big(x) for x in P]; U = [big(x) for x in U]
    for it in range(40):
        R, G = rows.run(prog, P + U, der=range(4, 4 + n)); s = [max(abs(x) for x in G[o]) for o in out]; d = solve([[big(x) / m for x in G[o]] for o, m in zip(out, s)], [-R[o] / m for o, m in zip(out, s)]); U = [x + y for x, y in zip(U, d)]
        if max(abs(x) for x in d) < D('1e-42'): return U, [[big(x) for x in G[o]] for o in out]
    raise SystemExit('no solution')
def integers(U, J, S=1 << 64):
    """centre and inverse of the derivative in units of 2^-64"""
    n = len(U); s = [max(abs(x) for x in r) for r in J]; Y = [solve([[x / m for x in r] for r, m in zip(J, s)], [big(1) / s[j] if i == j else big(0) for i in range(n)]) for j in range(n)]
    I_ = lambda x: (nearest(x.re * S), nearest(x.im * S)); return [I_(x) for x in U], [[I_(Y[y][x]) for y in range(n)] for x in range(n)]
