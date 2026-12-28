NONE_ENT = (None, None)

class LSt:

    def __init__(self, out, ents, nr):
        self.out = out
        self.ents = ents
        self.nr = nr

    @property
    def len(self):
        return len(self.out)

    def br(self, p):
        return max(self.len - p, 0)

def l_emit(st, t):
    p = st.len
    st.out.append(t)
    return p

def l_emit_rcp(st, p):
    q = st.len
    st.out.append(('rcp', st.br(p), st.nr))
    st.nr += 1
    return q

def lent_b(st, x):
    i = x - 1 if x >= 1 else 0
    return st.ents[i] if i < len(st.ents) else NONE_ENT

def q_mul_s(pO, st, p, q):
    if p == pO:
        return q
    if q == pO:
        return p
    return l_emit(st, ('mul', st.br(p), st.br(q)))

def q_mul(pO, st, a, b):
    if a is not None and b is not None:
        return q_mul_s(pO, st, a, b)
    return None

def q_add(st, a, b):
    if a is None and b is None:
        return None
    if b is None:
        return a
    if a is None:
        return b
    return l_emit(st, ('add', st.br(a), st.br(b)))

def q_add_s(st, a, q):
    if a is None:
        return q
    return l_emit(st, ('add', st.br(a), st.br(q)))

def q_sub(st, a, b):
    if a is None and b is None:
        return None
    if b is None:
        return a
    if a is None:
        return l_emit(st, ('neg', st.br(b)))
    return l_emit(st, ('sub', st.br(a), st.br(b)))

def q_neg(st, a):
    return None if a is None else l_emit(st, ('neg', st.br(a)))

def q_smul(st, k, a):
    return None if a is None else l_emit(st, ('smul', k, st.br(a)))

def q_norm(st, a):
    return None if a is None else l_emit(st, ('norm', st.br(a)))

def l_add(st, ex, ey):
    r0 = q_add(st, ex[0], ey[0])
    r1 = q_add(st, ex[1], ey[1])
    return (r0, r1)

def l_sub(st, ex, ey):
    r0 = q_sub(st, ex[0], ey[0])
    r1 = q_sub(st, ex[1], ey[1])
    return (r0, r1)

def l_neg(st, ex):
    r0 = q_neg(st, ex[0])
    r1 = q_neg(st, ex[1])
    return (r0, r1)

def l_smul(st, k, ex):
    r0 = q_smul(st, k, ex[0])
    r1 = q_smul(st, k, ex[1])
    return (r0, r1)

def l_norm(st, ex):
    r0 = q_norm(st, ex[0])
    r1 = q_norm(st, ex[1])
    return (r0, r1)

def l_mul(pO, pS, pP, st, ex, ey):
    p11 = q_mul(pO, st, ex[1], ey[1])
    p00 = q_mul(pO, st, ex[0], ey[0])
    t0 = q_mul(pO, st, pP, p11)
    c0 = q_sub(st, p00, t0)
    p01 = q_mul(pO, st, ex[0], ey[1])
    p10 = q_mul(pO, st, ex[1], ey[0])
    s1 = q_add(st, p01, p10)
    t1 = q_mul(pO, st, pS, p11)
    c1 = q_add(st, s1, t1)
    return (c0, c1)

def l_rcp(pO, pS, pP, st, ex):
    a0, a1 = ex
    if a1 is None:
        if a0 is None:
            return NONE_ENT
        return (l_emit_rcp(st, a0), None)
    q = a1
    p00 = q_mul(pO, st, a0, a0)
    p01 = q_mul(pO, st, a0, q)
    sp = q_mul(pO, st, pS, p01)
    s1 = q_add(st, p00, sp)
    p11 = q_mul_s(pO, st, q, q)
    pp = q_mul_s(pO, st, pP, p11)
    nm = q_add_s(st, s1, pp)
    inv = l_emit_rcp(st, nm)
    a_s = q_mul_s(pO, st, q, pS)
    u = q_add_s(st, a0, a_s)
    c0 = q_mul_s(pO, st, u, inv)
    m1 = q_mul_s(pO, st, q, inv)
    c1 = l_emit(st, ('neg', st.br(m1)))
    return (c0, c1)

def l_step(pO, pS, pP, tab, st, nd):
    op = nd[0]
    if op == 'fv':
        e = tab[nd[1]] if nd[1] < len(tab) else NONE_ENT
    elif op in ('bv', 'pv'):
        e = (l_emit(st, (op, nd[1])), None)
    elif op == 'cst':
        e = (l_emit(st, ('cst', nd[1], nd[2])), None)
    elif op == 'add':
        e = l_add(st, lent_b(st, nd[1]), lent_b(st, nd[2]))
    elif op == 'sub':
        e = l_sub(st, lent_b(st, nd[1]), lent_b(st, nd[2]))
    elif op == 'neg':
        e = l_neg(st, lent_b(st, nd[1]))
    elif op == 'mul':
        e = l_mul(pO, pS, pP, st, lent_b(st, nd[1]), lent_b(st, nd[2]))
    elif op == 'smul':
        e = l_smul(st, nd[1], lent_b(st, nd[2]))
    elif op == 'rcp':
        e = l_rcp(pO, pS, pP, st, lent_b(st, nd[1]))
    elif op == 'norm':
        e = l_norm(st, lent_b(st, nd[1]))
    else:
        raise ValueError(op)
    st.ents.insert(0, e)

def lift_q(pO, pS, pP, pre, tab, prog):
    st = LSt(list(pre), [], 0)
    for nd in prog:
        l_step(pO, pS, pP, tab, st, nd)
    return (st.out, st.ents[::-1], st.nr)

def lift_out(pZ, ents, fo):
    rows = []
    for k in fo:
        e = ents[k] if k < len(ents) else NONE_ENT
        rows.append(pZ if e[0] is None else e[0])
        rows.append(pZ if e[1] is None else e[1])
    return rows

def pre_plain(one, n):
    return [('cst', 0, 0), ('cst', one, 0)] + [('fv', t) for t in range(2 * n)]

def tab_plain(n, sep):
    tab = []
    for j in range(n):
        if j == sep:
            tab.append((None, 1))
        else:
            k = j if j < sep else j - 1
            tab.append((4 + 2 * k, 5 + 2 * k))
    return tab

def lift_plain(prog, fo, n, sep, one=1 << 60):
    out, ents, nr = lift_q(1, 2, 3, pre_plain(one, n), tab_plain(n, sep), prog)
    return (out, lift_out(0, ents, fo), ents, nr)
