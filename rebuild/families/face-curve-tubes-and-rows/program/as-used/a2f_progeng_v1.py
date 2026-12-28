# engine a2f_progeng_v1.py = verbatim copy of cells3 seam/progeng_h3_v1.py (sha16 369f0efccc8cf977) with the library path set to engine/py/lib
# cells3 progeng_h3_v1.py: float TM engine (hotm_proto_v1.Engine interface) driven directly by an HX straight-line program
# (instructions v / c / a / s / m / n / k / p of hotm_exact_v1, e.g. cells1's seam programs), so no sympy rows / lambdified Jacobian are
# needed. rows.run(env, cst, mul) = the program's outputs as TMs; jac.run(env, cst, mul) = forward-mode slopes w.r.t. the unknowns
# (registers k..k+n-1), flattened row-major (i * n + j), the same rule as hotm_exact_v1.slp_slopes. fF / fJ: point values and Jacobian
# (complex128, forward mode). The exact certificate check stays hotm_exact_v1.check on the same program.
import hashlib
import json
import sys

import numpy as np

sys.path.insert(0, './engine/py/lib')
import hotm_proto_v1 as HP  # noqa: E402


def load_prog(path):
    P = json.load(open(path))
    body = json.dumps(dict(ins=[list(x) for x in P['ins']], out=P['out']), separators=(',', ':'))
    sha = hashlib.sha256(body.encode()).hexdigest()
    if P.get('sha256') not in (None, sha):
        raise ValueError('program sha mismatch %s vs field %s' % (sha, P.get('sha256')))
    return P, sha


class _Run:
    def __init__(self, ins, out, k, n, jac):
        self.ins, self.out, self.k, self.n, self.jac = ins, out, k, n, jac

    def run(self, env, cst, mul):
        ins, k, n = self.ins, self.k, self.n
        V = [None] * len(ins)
        PW = {}
        for r, t in enumerate(ins):
            op = t[0]
            if op == 'v':
                V[r] = env[t[1]]
            elif op == 'c':
                V[r] = cst(complex(t[1], t[2]))
            elif op == 'a':
                V[r] = V[t[1]] + V[t[2]]
            elif op == 's':
                V[r] = V[t[1]] - V[t[2]]
            elif op == 'm':
                V[r] = mul(V[t[1]], V[t[2]])
            elif op == 'n':
                V[r] = -V[t[1]]
            elif op == 'k':
                V[r] = V[t[1]].scale(complex(t[2], t[3]))
            elif op == 'p':
                A = V[t[1]]
                acc = A
                for _ in range(t[2] - 2):
                    acc = mul(acc, A)
                PW[r] = acc
                V[r] = mul(acc, A)
            else:
                raise ValueError(op)
        if not self.jac:
            return [V[o] for o in self.out]
        S = [None] * len(ins)
        for r, t in enumerate(ins):
            op = t[0]
            if op == 'v':
                j = t[1] - k
                S[r] = {j: cst(1.0)} if 0 <= j < n else {}
            elif op == 'c':
                S[r] = {}
            elif op in ('a', 's'):
                d = dict(S[t[1]])
                for j, v in S[t[2]].items():
                    if j in d:
                        d[j] = d[j] + v if op == 'a' else d[j] - v
                    else:
                        d[j] = v if op == 'a' else -v
                S[r] = d
            elif op == 'n':
                S[r] = {j: -v for j, v in S[t[1]].items()}
            elif op == 'k':
                kk = complex(t[2], t[3])
                S[r] = {j: v.scale(kk) for j, v in S[t[1]].items()}
            elif op == 'm':
                A, Bv, Sa, Sb = V[t[1]], V[t[2]], S[t[1]], S[t[2]]
                d = {}
                for j in set(Sa) | set(Sb):
                    acc = mul(A, Sb[j]) if j in Sb else None
                    if j in Sa:
                        u = mul(Sa[j], Bv)
                        acc = u if acc is None else acc + u
                    d[j] = acc
                S[r] = d
            elif op == 'p':
                mA = PW[r].scale(float(t[2]))
                S[r] = {j: mul(mA, v) for j, v in S[t[1]].items()}
        zero = cst(0.0)
        return [S[o].get(j, zero) for o in self.out for j in range(n)]


class ProgEngine(HP.Engine):
    def __init__(self, P, k, n):
        self.k, self.n = k, n
        ins = [tuple(x) for x in P['ins']]
        self.ins, self.outr = ins, list(P['out'])
        self.rows = _Run(ins, self.outr, k, n, False)
        self.jac = _Run(ins, self.outr, k, n, True)

    def point(self, args):
        """args: k params + n unknowns (complex). Returns (F (n,), J (n, n)) by forward mode in complex128."""
        k, n = self.k, self.n
        val = [0j] * len(self.ins)
        gr = [None] * len(self.ins)
        z = np.zeros(n, dtype=complex)
        for r, t in enumerate(self.ins):
            op = t[0]
            if op == 'v':
                val[r] = complex(args[t[1]])
                j = t[1] - k
                if 0 <= j < n:
                    g = np.zeros(n, dtype=complex)
                    g[j] = 1
                    gr[r] = g
                else:
                    gr[r] = z
            elif op == 'c':
                val[r] = complex(t[1], t[2])
                gr[r] = z
            elif op == 'a':
                val[r] = val[t[1]] + val[t[2]]
                gr[r] = gr[t[1]] + gr[t[2]]
            elif op == 's':
                val[r] = val[t[1]] - val[t[2]]
                gr[r] = gr[t[1]] - gr[t[2]]
            elif op == 'm':
                a, b = val[t[1]], val[t[2]]
                val[r] = a * b
                gr[r] = a * gr[t[2]] + b * gr[t[1]]
            elif op == 'n':
                val[r] = -val[t[1]]
                gr[r] = -gr[t[1]]
            elif op == 'k':
                kk = complex(t[2], t[3])
                val[r] = kk * val[t[1]]
                gr[r] = kk * gr[t[1]]
            elif op == 'p':
                a = val[t[1]]
                m = t[2]
                val[r] = a ** m
                gr[r] = (m * a ** (m - 1)) * gr[t[1]]
            else:
                raise ValueError(op)
        F = np.array([val[o] for o in self.outr], dtype=complex)
        J = np.array([gr[o] for o in self.outr], dtype=complex)
        return F, J

    def fF(self, *args):
        return self.point(args)[0]

    def fJ(self, *args):
        return self.point(args)[1]
