#!/usr/bin/env python3
"""tri_lib_v1.py: Python mirror of the Lean functions of T1PK1.TRI.ProgV1 (triBody, triOut): MUST stay identical to the Lean definitions (Lean checks the equality of the lists by decide).
Needs pk2_gen_v7 (kit/pk2fast) and pair_lib_v1 (replay) on sys.path."""

MULMO = [('mul', 0, 3), ('mul', 0, 4), ('mul', 1, 3), ('mul', 0, 5), ('mul', 2, 3), ('mul', 1, 4), ('mul', 1, 5), ('mul', 2, 4), ('mul', 2, 5), ('add', 14, 15), ('add', 9, 10), ('add', 11, 12), ('add', 19, 13),
         ('mul', 7, 17), ('sub', 8, 21), ('mul', 6, 17), ('sub', 18, 23), ('mul', 7, 16), ('sub', 24, 25), ('mul', 6, 16), ('sub', 20, 27)]


def mstep(n, st, m):
    o = m[0]; a = st[m[1]] if m[1] < len(st) else None
    if o == 'neg': return ([('neg', a)], n) if a is not None else ([], None)
    if o == 'kmul': return ([('kmul', a, m[2], m[3])], n) if a is not None else ([], None)
    b = st[m[2]] if m[2] < len(st) else None
    if a is not None and b is not None: return [(o, a, b)], n
    if o == 'mul': return [], None
    if o == 'add': return [], (b if a is None else a)
    if o == 'sub': return ([], a) if b is None else ([('neg', b)], n)
    raise ValueError(m)


def mrun(n, st, ms):
    st, out = list(st), []
    for m in ms:
        l, o = mstep(n, st, m); out += l; st.append(o); n += len(l)
    return out, st


def tr_m(n, sl, ms, a, b, c):
    l, s = mrun(n, sl, ms); return l, (s[a], s[b], s[c])


def tr_i3(rp, rq, n, st, t):
    o = t[0]
    if o in ('cst', 'cstD'): return [t], (n, None, None)
    if o == 'neg': return tr_m(n, st[t[1]], [('neg', 0), ('neg', 1), ('neg', 2)], 3, 4, 5)
    if o == 'kmul': return tr_m(n, st[t[1]], [('kmul', k, t[2], t[3]) for k in range(3)], 3, 4, 5)
    if o in ('add', 'sub'): return tr_m(n, st[t[1]] + st[t[2]], [(o, 0, 3), (o, 1, 4), (o, 2, 5)], 6, 7, 8)
    if o == 'mul': return tr_m(n, st[t[1]] + st[t[2]] + (rp, rq), MULMO, 22, 26, 28)
    raise ValueError(t)


def un(J, a): return a if a < J else a - 1


def ent3(N, J, a):
    if a < N: return (a, 3 * N + 3, None) if a == J else (a, N + un(J, a), 2 * N - 1 + un(J, a))
    return (a + 2 * N, None, None)


def tri_t(N, J, body):
    n = 3 * N + 4; st = [ent3(N, J, a) for a in range(N + 3)]; out = []
    for t in body:
        l, s = tr_i3(3 * N - 2, 3 * N - 1, n, st, tuple(t)); out += l; st.append(s); n += len(l)
    return out, st


def tri_body(N, J, body): return [('cst', 1, 0)] + tri_t(N, J, body)[0]


def tri_out(N, J, body, outB):
    st = tri_t(N, J, body)[1]; assert all(v is not None for o in outB for v in st[o]), 'a coefficient is identically 0'
    return [st[o][k] for k in range(3) for o in outB]
