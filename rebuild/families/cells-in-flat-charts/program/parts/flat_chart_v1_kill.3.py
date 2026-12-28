"""the light kill of the flat chart as a program (from flat_chart_v1.py)"""
N = 11
def killprog():   # S psi^2, T psi^2 and the three outputs; registers 0..9 unknowns, 10 psi, 11..13 = t, g, lam
    B = []
    def op(*t): B.append(t); return N + 2 + len(B)
    t, p, v = 11, 12, 13; one = op('cst', 1, 0); two = op('cst', 2, 0); t2 = op('mul', t, t); w = op('add', one, t2); p3 = op('mul', op('mul', p, p), p); g = op('add', one, op('kmul', p3, 4, 0)); f = op('add', two, op('kmul', t2, 3, 0)); gw = op('mul', g, w); M2 = op('mul', gw, gw); M = [op('mul', op('mul', t2, t), g), op('mul', t2, M2), M2]; M.append(op('mul', op('mul', t2, op('mul', p, v)), f)); mu = lambda i, r: op('mul', M[i], r)
    S = op('add', mu(0, op('add', op('add', M[1], M[2]), M[3])), op('add', mu(1, op('add', M[2], M[3])), mu(2, M[3])))
    a = op('add', mu(0, op('add', mu(1, 4), mu(2, 5))), mu(1, mu(2, 6))); q = op('add', op('add', mu(0, 7), mu(1, 8)), mu(2, 9)); T = op('add', op('mul', op('mul', 3, 3), a), mu(3, q))
    ps = op('mul', 10, 10); S, T = op('mul', S, ps), op('mul', T, ps); s = op('kmul', S, 128, 0); return B, [op('sub', S, T), op('add', s, op('kmul', T, 64, 112)), op('add', s, op('kmul', T, 64, -112))]
