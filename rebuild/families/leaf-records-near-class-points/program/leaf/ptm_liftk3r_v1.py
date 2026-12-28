import os
import sys
S = os.environ['LEAF_TREE']
sys.path.insert(0, S + '/d3lean/ptm')
sys.path.insert(1, S + '/d3lean/d3bulk/kq')
import ptm_liftq_lean_v1 as LQ
import ptm_liftk_lean_v1 as LK

def gd(e, i):
    return e[i] if i < len(e) else None

def q_det2(pO, st, x, y, z, w):
    p = LQ.q_mul(pO, st, x, y)
    q = LQ.q_mul(pO, st, z, w)
    return LQ.q_sub(st, p, q)

def k_cols3(pO, pR, st, a):
    b = LK.k_shift(pO, pR, 3, st, list(a))
    c = LK.k_shift(pO, pR, 3, st, b)
    return (b, c)

def k_cof3(pO, st, a, b, c):
    c00 = q_det2(pO, st, gd(b, 1), gd(c, 2), gd(c, 1), gd(b, 2))
    d01 = q_det2(pO, st, gd(a, 1), gd(c, 2), gd(c, 1), gd(a, 2))
    c01 = LQ.q_neg(st, d01)
    c02 = q_det2(pO, st, gd(a, 1), gd(b, 2), gd(b, 1), gd(a, 2))
    t0 = LQ.q_mul(pO, st, gd(a, 0), c00)
    t1 = LQ.q_mul(pO, st, gd(b, 0), c01)
    t2 = LQ.q_mul(pO, st, gd(c, 0), c02)
    s1 = LQ.q_add(st, t0, t1)
    n = LQ.q_add(st, s1, t2)
    return ([c00, c01, c02], n)

def k_rcp3(pZ, pO, pR, st, a):
    if gd(a, 1) is None and gd(a, 2) is None:
        p = gd(a, 0)
        if p is None:
            return LK.k_zero(3)
        return [LQ.l_emit_rcp(st, p), None, None]
    b, c = k_cols3(pO, pR, st, a)
    cof, n = k_cof3(pO, st, a, b, c)
    r = LQ.l_emit_rcp(st, pZ if n is None else n)
    e0 = LQ.q_mul(pO, st, cof[0], r)
    e1 = LQ.q_mul(pO, st, cof[1], r)
    e2 = LQ.q_mul(pO, st, cof[2], r)
    return [e0, e1, e2]

def l_step_k3r(pZ, pO, pR, tab, st, ents, nd):
    if nd[0] == 'rcp':
        ents.insert(0, k_rcp3(pZ, pO, pR, st, LK.kent_b(3, ents, nd[1])))
    else:
        LK.l_step_k(3, pO, pR, tab, st, ents, nd)

def lift_k3r_st(pZ, pO, pR, pre, tab, prog):
    st = LQ.LSt(list(pre), [], 0)
    ents = []
    for nd in prog:
        l_step_k3r(pZ, pO, pR, tab, st, ents, nd)
    return (st, ents)

def lift_k3r(pZ, pO, pR, pre, tab, prog):
    st, ents = lift_k3r_st(pZ, pO, pR, pre, tab, prog)
    return (st.out, ents[::-1])

def k_char3(pO, pR, st, K):
    b, c = k_cols3(pO, pR, st, K)
    cof, n = k_cof3(pO, st, K, b, c)
    s1 = LQ.q_add(st, gd(K, 0), gd(b, 1))
    e1 = LQ.q_add(st, s1, gd(c, 2))
    m01 = q_det2(pO, st, gd(K, 0), gd(b, 1), gd(b, 0), gd(K, 1))
    m02 = q_det2(pO, st, gd(K, 0), gd(c, 2), gd(c, 0), gd(K, 2))
    s2 = LQ.q_add(st, m01, m02)
    e2 = LQ.q_add(st, s2, cof[0])
    return (e1, e2, n)

def q_graeffe(pO, st, a, b, c):
    b2 = LQ.q_smul(st, 2, b)
    aa = LQ.q_mul(pO, st, a, a)
    a1 = LQ.q_sub(st, b2, aa)
    bb = LQ.q_mul(pO, st, b, b)
    ac = LQ.q_mul(pO, st, a, c)
    ac2 = LQ.q_smul(st, 2, ac)
    b1 = LQ.q_sub(st, bb, ac2)
    cc = LQ.q_mul(pO, st, c, c)
    c1 = LQ.q_neg(st, cc)
    return (a1, b1, c1)

def q_graeffe_n(pO, g, st, a, b, c):
    levels = [(a, b, c)]
    for _ in range(g):
        a, b, c = q_graeffe(pO, st, a, b, c)
        levels.append((a, b, c))
    return levels

def k_target3(pO, pR, g, st, ents, t):
    m, s = t
    e = ents[m] if m < len(ents) else LK.k_zero(3)
    K = [LQ.q_smul(st, 2 ** s, o) for o in e]
    e1, e2, e3 = k_char3(pO, pR, st, K)
    a = LQ.q_neg(st, e1)
    c = LQ.q_neg(st, e3)
    return q_graeffe_n(pO, g, st, a, e2, c)

def kill_k3r(pZ, pO, pR, pre, tab, prog, targets, guards, g):
    st, ents_rev = lift_k3r_st(pZ, pO, pR, pre, tab, prog)
    ents = ents_rev[::-1]
    levels = [k_target3(pO, pR, g, st, ents, t) for t in targets]
    norms = []
    for m in guards:
        e = ents[m] if m < len(ents) else LK.k_zero(3)
        norms.append(k_char3(pO, pR, st, e)[2])
    return (st.out, ents, levels, norms)

def kill_plain_k3r(prog, n, sep, targets, guards, g, one=1 << 60):
    return kill_k3r(0, 1, 2, LK.pre_plain_k(one, 3, n), LK.tab_plain_k(3, n, sep), prog, targets, guards, g)

def lean_opt(o):
    return 'none' if o is None else '(some %d)' % o

def lean_levels(levels):
    return '[' + ', '.join(('[' + ', '.join(('(%s, %s, %s)' % (lean_opt(a), lean_opt(b), lean_opt(c)) for a, b, c in lv)) + ']' for lv in levels)) + ']'

def lean_norms(norms):
    return '[' + ', '.join((lean_opt(o) for o in norms)) + ']'
