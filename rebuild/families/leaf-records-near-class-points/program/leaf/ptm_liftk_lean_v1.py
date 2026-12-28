import os
import sys
S = os.environ['LEAF_TREE']
sys.path.insert(0, S + '/d3lean/ptm')
import ptm_liftq_lean_v1 as LQ

def k_zero(k):
    return [None] * k

def k_scal(k, p):
    return [p] + [None] * (k - 1)

def k_rvec(k, pR):
    return [pR + i for i in range(k)]

def k_zip2(f, st, xs, ys):
    return [f(st, a, c) for a, c in zip(xs, ys)]

def k_map1(f, st, xs):
    return [f(st, a) for a in xs]

def k_axpy(pO, st, c, xs, ts):
    res = []
    for a, t in zip(xs, ts):
        p = LQ.q_mul(pO, st, c, t)
        res.append(LQ.q_add(st, a, p))
    return res

def k_shift(pO, pR, k, st, t):
    last = t[-1] if t else None
    return k_axpy(pO, st, last, [None] + t[:-1], k_rvec(k, pR))

def k_horner(pO, pR, k, a, st, acc, bs):
    for bj in bs:
        s1 = k_shift(pO, pR, k, st, acc)
        acc = k_axpy(pO, st, bj, s1, a)
    return acc

def k_mul(pO, pR, k, st, a, b):
    br = b[::-1]
    if not br:
        return k_zero(k)
    s0 = k_axpy(pO, st, br[0], k_zero(k), a)
    return k_horner(pO, pR, k, a, st, s0, br[1:])

def kent_b(k, ents, x):
    i = x - 1 if x >= 1 else 0
    return ents[i] if i < len(ents) else k_zero(k)

def l_step_k(k, pO, pR, tab, st, ents, nd):
    op = nd[0]
    if op == 'fv':
        e = list(tab[nd[1]]) if nd[1] < len(tab) else k_zero(k)
    elif op in ('bv', 'pv'):
        e = k_scal(k, LQ.l_emit(st, (op, nd[1])))
    elif op == 'cst':
        e = k_scal(k, LQ.l_emit(st, ('cst', nd[1], nd[2])))
    elif op == 'add':
        e = k_zip2(LQ.q_add, st, kent_b(k, ents, nd[1]), kent_b(k, ents, nd[2]))
    elif op == 'sub':
        e = k_zip2(LQ.q_sub, st, kent_b(k, ents, nd[1]), kent_b(k, ents, nd[2]))
    elif op == 'neg':
        e = k_map1(LQ.q_neg, st, kent_b(k, ents, nd[1]))
    elif op == 'mul':
        e = k_mul(pO, pR, k, st, kent_b(k, ents, nd[1]), kent_b(k, ents, nd[2]))
    elif op == 'smul':
        c = nd[1]
        e = k_map1(lambda s, a: LQ.q_smul(s, c, a), st, kent_b(k, ents, nd[2]))
    elif op == 'rcp':
        e = k_zero(k)
    elif op == 'norm':
        e = k_map1(LQ.q_norm, st, kent_b(k, ents, nd[1]))
    else:
        raise ValueError(op)
    ents.insert(0, e)

def lift_k(k, pO, pR, pre, tab, prog):
    st = LQ.LSt(list(pre), [], 0)
    ents = []
    for nd in prog:
        l_step_k(k, pO, pR, tab, st, ents, nd)
    return (st.out, ents[::-1])

def lift_out_k(k, pZ, ents, fo):
    rows = []
    for m in fo:
        e = ents[m] if m < len(ents) else k_zero(k)
        for j in range(k):
            o = e[j] if j < len(e) else None
            rows.append(pZ if o is None else o)
    return rows

def pre_plain_k(one, k, n):
    return [('cst', 0, 0), ('cst', one, 0)] + [('fv', t) for t in range(k * n)]

def tab_plain_k(k, n, sep):
    tab = []
    for j in range(n):
        if j == sep:
            tab.append([None, 1] + [None] * (k - 2))
        else:
            m = j if j < sep else j - 1
            tab.append([2 + k * (m + 1) + i for i in range(k)])
    return tab

def lift_plain_k(prog, fo, k, n, sep, one=1 << 60):
    out, ents = lift_k(k, 1, 2, pre_plain_k(one, k, n), tab_plain_k(k, n, sep), prog)
    return (out, lift_out_k(k, 0, ents, fo), ents)

def chart_wf(cs):
    L = len(cs['prog'])
    named = [cs[key] for key in ('py', 'n12', 'd12', 'n13', 'd13', 'n23', 'd23')]
    return cs['sep'] < cs['n'] and len(cs['rows']) == cs['n'] and all((nd[0] != 'rcp' for nd in cs['prog'])) and all((m < L for m in cs['rows'])) and all((j < L for j in named)) and all((j < L for j in cs['units']))

def lift_chart(k, cs, one=1 << 60):
    return lift_plain_k(cs['prog'], cs['rows'], k, cs['n'], cs['sep'], one)

def node_entry(k, ents, j):
    return ents[j] if j < len(ents) else k_zero(k)

def lean_ent(e):
    return '[' + ', '.join(('none' if o is None else '(some %d)' % o for o in e)) + ']'

def lean_ents(ents):
    return '([' + ', '.join((lean_ent(e) for e in ents)) + '] : List PTM.KQ.KEnt)'
