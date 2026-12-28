import contextlib
import mpmath as mp

STATE = {'T': 48, 'T0': 48, 'old': None, 'fallback': 0}


def _mk(GR, T, T0):
    l2, exCE, trCE, pw, reads_of = GR.l2, GR.exCE, GR.trCE, GR.pw, GR.reads_of

    def grade(steps, n0, ref, ix=None, ties=()):
        assert not ties
        ix = dict(ix or {})
        rd, rarg = set(), set()
        for st in steps:
            if st['kind'] == 'ce':
                reads_of(st['x'], rd)
            elif st['kind'] == 'rcp':
                rd.add(st['x'])
                rarg.add(st['x'])
            else:
                raise ValueError(st['kind'])
        ex = {}
        for i in sorted(v for v in rd if v < n0):
            v = ref.get(i)
            ex[i] = -int(round(l2(v))) + T0 if (v is not None and l2(v) is not None) else 0
        gsteps, shs = [], []
        for st in steps:
            k = st['slot']
            if st['kind'] == 'ce':
                e = exCE(st['x'], ex)
                v = ref.get(k)
                tk = 0 if k in rarg else T
                sh = max(0, int(round(l2(v) + e)) - tk) if (v is not None and l2(v) is not None) else 0
                ex[k] = e - sh
                shs.append(sh)
                gsteps.append(dict(slot=k, kind='ce', x=pw(sh, trCE(st['x'], ex, ix, n0)), name=st.get('name', '')))
            else:
                i = st['x']
                ex[k] = -(ix.get(i, 0) if i < n0 else ex[i])
                shs.append(0)
                gsteps.append(dict(slot=k, kind='rcp', x=i, name=st.get('name', '')))
        hi = n0 + len(steps)
        return dict(ex=ex, shs=shs, gsteps=gsteps, exlist=[ex.get(k, 0) for k in range(hi)])
    return grade


def on(G, T=None, T0=None):
    if STATE['old'] is None:
        STATE['old'] = G.GR.grade_lean
    if mp.mp.dps < 120:
        mp.mp.dps = 120
    G.GR.grade_lean = _mk(G.GR, STATE['T'] if T is None else T, STATE['T0'] if T0 is None else T0)


def off(G):
    if STATE['old'] is not None:
        G.GR.grade_lean = STATE['old']


@contextlib.contextmanager
def high(G, T=None, T0=None):
    on(G, T, T0)
    try:
        yield
    finally:
        off(G)
