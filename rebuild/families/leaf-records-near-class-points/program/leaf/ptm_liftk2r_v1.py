import os
import sys
S = os.environ['LEAF_TREE']
sys.path.insert(0, S + '/d3lean/ptm')
sys.path.insert(1, S + '/d3lean/d3bulk/kq')
import ptm_liftq_lean_v1 as LQ
import ptm_liftk_lean_v1 as LK

def gd(e, i):
    return e[i] if i < len(e) else None

def k_rcp2(pZ, pO, pR, st, a):
    if gd(a, 1) is None:
        p = gd(a, 0)
        if p is None:
            return LK.k_zero(2)
        return [LQ.l_emit_rcp(st, p), None]
    b = LK.k_shift(pO, pR, 2, st, list(a))
    c01 = LQ.q_neg(st, gd(a, 1))
    t0 = LQ.q_mul(pO, st, gd(a, 0), gd(b, 1))
    t1 = LQ.q_mul(pO, st, gd(b, 0), c01)
    n = LQ.q_add(st, t0, t1)
    r = LQ.l_emit_rcp(st, pZ if n is None else n)
    return [LQ.q_mul(pO, st, gd(b, 1), r), LQ.q_mul(pO, st, c01, r)]

def l_step_k2r(pZ, pO, pR, tab, st, ents, nd):
    if nd[0] == 'rcp':
        ents.insert(0, k_rcp2(pZ, pO, pR, st, LK.kent_b(2, ents, nd[1])))
    else:
        LK.l_step_k(2, pO, pR, tab, st, ents, nd)

def lift_k2r_st(pZ, pO, pR, pre, tab, prog):
    st = LQ.LSt(list(pre), [], 0)
    ents = []
    for nd in prog:
        l_step_k2r(pZ, pO, pR, tab, st, ents, nd)
    return (st, ents)

def lift_k2r(pZ, pO, pR, pre, tab, prog):
    st, ents = lift_k2r_st(pZ, pO, pR, pre, tab, prog)
    return (st.out, ents[::-1])

def kill_plain_k2r(prog, n, sep, one=1 << 60):
    return lift_k2r(0, 1, 2, LK.pre_plain_k(one, 2, n), LK.tab_plain_k(2, n, sep), prog)

def level_prog(sg, m):
    assert sg >= 0 and m >= 0
    k = 1 << sg
    prog = [('fv', 0), ('fv', 1), ('fv', 2), ('fv', 3), ('smul', k, 4), ('smul', k, 4), ('mul', 1, 4), ('mul', 2, 4), ('add', 4, 1), ('add', 5, 1), ('mul', 6, 2), ('mul', 5, 6), ('sub', 2, 1), ('neg', 4)]
    pa, pb = (13, 12)
    for _ in range(m):
        L = len(prog)
        prog.append(('smul', 2, L - pb))
        prog.append(('mul', L + 1 - pa, L + 1 - pa))
        prog.append(('sub', 2, 1))
        prog.append(('mul', L + 3 - pb, L + 3 - pb))
        pa, pb = (L + 2, L + 3)
    return (prog, (pa, pb))

def lean_opt(o):
    return 'none' if o is None else '(some %d)' % o

def lean_ent(e):
    return '[' + ', '.join((lean_opt(o) for o in e)) + ']'
