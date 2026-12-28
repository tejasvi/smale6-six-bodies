pass
import mono_opt_v1 as MO

def join(FU, OU, FF, OF, mU):
    new, key = [], {}
    def put(q):
        if q[0] in ('add', 'mul') and q[1] > q[2]: q = (q[0], q[2], q[1])
        if q not in key: key[q] = len(new); new.append(q)
        return key[q]
    def run(P, ren):
        pos = []
        for m, nd in enumerate(P):
            t = nd[0]; a = lambda x: pos[m - x]
            if t in ('add', 'sub', 'mul'): k = put((t, a(nd[1]), a(nd[2])))
            elif t == 'smul': k = put((t, nd[1], a(nd[2])))
            elif t in ('neg', 'conj'): k = put((t, a(nd[1])))
            elif t == 'norm': k = a(nd[1])
            elif t in ('fv', 'pv'): k = put(ren(nd))
            elif t == 'cst': k = put(('cst', nd[1], nd[2] if len(nd) > 2 else 0))
            else: raise ValueError(nd)
            pos.append(k)
        return pos
    u = run(FU, lambda n: n); f = run(FF, lambda n: ('fv', mU + n[1]) if n[0] == 'fv' else ('fv', n[1] - 3) if n[1] >= 3 else n)
    rel = []
    for m, q in enumerate(new): rel.append((q[0], m - q[1], m - q[2]) if q[0] in ('add', 'sub', 'mul') else ('smul', q[1], m - q[2]) if q[0] == 'smul' else (q[0], m - q[1]) if q[0] in ('neg', 'conj') else q)
    return rel, [u[o] for o in OU] + [f[o] for o in OF]

def comp(P, O, least=12):
    pass
    import same_twin_v2 as T
    s = T.singles(P); f = T.finals(P, O, [x is not None for x in s]); D, out = {}, {}
    for m, nd in enumerate(P):
        if s[m] is None: continue
        t = nd[0]
        if t == 'pv': d = {('p', nd[1]): 1}
        elif t == 'cst': d = {}
        elif t == 'norm': d = dict(D[m - nd[1]])
        else:
            d = dict(D[m - nd[1]])
            for k, v in D[m - nd[2]].items(): d[k] = d.get(k, 0) + v
        key = (s[m].get(0, 0), s[m].get(1, 0)); D[m] = d
        if m in f and sum(s[m].values()) >= least and set(s[m]) <= {0, 1}:
            if d and all(k[0] != 'p' for k in d): out[key] = [k for k, v in d.items() for _ in range(v)]
            D[m] = {key: 1}
    return out

def rows(FU, OU, FF, OF, mU, chart): P, O = join(FU, OU, FF, OF, mU); return MO.opt(P, O, chart, comp=comp(FU, OU))
