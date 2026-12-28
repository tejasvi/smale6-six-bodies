import sys
import l2fast_bw_v1 as L2F

STAT = dict(calls=0, old=0, checked=0)


def make(G, old, check=False):
    norm = G._norm_cst

    def pw(n, e):
        if n == 0: return e
        q, r = divmod(n, 60)
        if r: e = ['mul', ['cst', 1 << (80 - r), 0], e]
        for _ in range(q): e = ['mul', ['cst', 1048576, 0], e]
        return e

    def new(steps, n0, ref, ix):
        ix = dict(ix or {}); l2 = G.l2; ex = {}; used = []; ixg = ix.get

        def inp(i):
            v = ref.get(i); q = None if v is None else l2(v); e = ex[i] = 0 if q is None else -int(round(q)); used.append(i); return e

        def tr(x):
            op = x[0]
            if op == 'var':
                i = x[1]
                if i >= n0: return ex[i], ['var', i]
                e = ex[i] if i in ex else inp(i); k = e - ixg(i, 0)
                return e, (['var', i] if k == 0 else ['mul', ['cst', 1 << (80 + k), 0], ['var', i]] if k > 0 else pw(-k, ['var', i]))
            if op == 'cst': return 0, norm(x)
            if op == 'neg' or op == 'conj':
                e, y = tr(x[1]); return e, [op, y]
            a, y = tr(x[1]); b, z = tr(x[2])
            if op == 'mul': return a + b, ['mul', y, z]
            if a == b: return a, [op, y, z]
            return (a, [op, y, pw(b - a, z)]) if a < b else (b, [op, pw(a - b, y), z])

        gsteps, shs, slots = [], [], []
        for st in steps:
            k = st['slot']
            if k < n0 or k in ex: return None
            if st['kind'] == 'ce':
                e, y = tr(st['x']); v = ref.get(k); q = None if v is None else l2(v); sh = 0 if q is None else max(0, int(round(q + e)))
                ex[k] = e - sh; shs.append(sh); gsteps.append(dict(slot=k, kind='ce', x=pw(sh, y), name=st.get('name', '')))
            elif st['kind'] == 'rcp':
                i = st['x']
                if i < n0:
                    if i not in ex: inp(i)
                    ex[k] = -ixg(i, 0)
                else: ex[k] = -ex[i]
                shs.append(0); gsteps.append(dict(slot=k, kind='rcp', x=i, name=st.get('name', '')))
            else: return None
            slots.append(k)
        o = {i: ex[i] for i in sorted(used)}
        for k in slots: o[k] = ex[k]
        return dict(ex=o, shs=shs, gsteps=gsteps, exlist=[o.get(k, 0) for k in range(n0 + len(steps))])

    def grade_lean(steps, n0, ref, ix=None, ties=()):
        STAT['calls'] += 1; r = None if ties else new(steps, n0, ref, ix)
        if r is None:
            STAT['old'] += 1; return old(steps, n0, ref, ix, ties)
        if check:
            f, G.l2 = G.l2, getattr(G.l2, 'old', G.l2)
            try: q = old(steps, n0, ref, ix, ties)
            finally: G.l2 = f
            assert repr(q) == repr(r), 'gradefast_bw_v1: another result'
            STAT['checked'] += 1
        return r
    grade_lean.old = old
    return grade_lean


def on(G=None, check=False):
    G = G or sys.modules.get('gr_emit_v1')
    if G is None: return False
    old = getattr(G.grade_lean, 'old', G.grade_lean)
    if getattr(old, '__globals__', None) is not G.__dict__: return False
    if not hasattr(G.l2, 'old'):
        if getattr(G.l2, '__globals__', None) is not G.__dict__: return False
        L2F.on(G)
    G.grade_lean = make(G, old, check); return True
