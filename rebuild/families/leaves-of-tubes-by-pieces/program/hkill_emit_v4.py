import sys, os, time
sys.dont_write_bytecode = True
import numpy as np
import hkill_emit_v3 as V3
from hkill_emit_v3 import *


class KillB(KillF):
    NB = 'n123'
    def base13(o):
        b = NAMES[o.NB]; q = o.run2(list(o.s.env), list(o.s.val), [m_((1, []), (1, [0, b[1]])), m_((1, []), (1, [0, b[2]]))])
        if q is None: raise ValueError('steps 1 + d0 dk')
        e, v, st, mx = q; o.pre = dict(st=st, mx=mx); pk = pickn(b); return [e[i] for i in pk], [v[i] for i in pk]
    def floats13(o, xs, PM):
        f = Kill1.floats13(o, xs, PM); b = NAMES[o.NB]; f = f + [1 + f[0] * f[b[1]], 1 + f[0] * f[b[2]]]; return [f[i] for i in pickn(b)]


CB = {n: type('KillB_' + n, (KillB,), dict(NB=n)) for n in NAMES}
def compose(n0, n): a, b = NAMES[n0], NAMES[n]; t = tuple(a[k - 1] for k in b); return next(q for q, v in NAMES.items() if v == t)


class SubB(V3.Sub):

    def __init__(o, m, n, rf):
        for a in ('c', 's', 'A', 'T', 'P', 'a', 'b', 'dg', 'xs', 'lz'): setattr(o, a, getattr(m, a))
        o.Q = {}; o.why = ''; o.m, o.n, o.rf = m, n, rf; b = o.bb = NAMES[compose(m.NB, n)]; k, l, d = QN[n, rf]; f = m.raw; f = f + [1 + f[0] * f[b[1]], 1 + f[0] * f[b[2]]]; pk = o.pk = pickn(b); o.ex = None
        o.v = [f[i] for i in pk] + [k * np.prod([m.v[i] for i in l], axis=0) / (np.prod([m.v[i] for i in d], axis=0) if d else 1)]
        for t in BASEP: o.v.append(fval(o.v, t))
        o.bt = {M1: (0, 0, 0, 0, m.s.env[9 + b[0]][2])}; o.ok = all(np.isfinite(x).all() for x in o.v)
    def exact_(o):
        m, b, pk = o.m, o.bb, o.pk; k, l, d = QN[o.n, o.rf]; q = m.quo(k, l, d)
        if q is None: o.why = 'start quotient'; return False
        r = m.run2(list(m.s.env), list(m.s.val), [m_((1, []), (1, [0, b[1]])), m_((1, []), (1, [0, b[2]]))])
        if r is None: o.why = 'steps 1 + d0 dk'; return False
        e, v, st, mx = r; o.pre = dict(st=st, mx=mx); ez = m.ent(*q['g'], q['rd'])
        if not flg(ez): o.why = 'start entry'; return False
        r = o.run([e[i] for i in pk] + [ez], [v[i] for i in pk] + [m.gval(q['g'])], BASEP)
        if r is None: o.why = 'base steps'; return False
        o.env, o.val, o.st, o.mx = r; o.bt = [o.bnd(x) for x in o.env]; o.q = q
        if o.bt[0][3] == 0: o.why = 'base bounds'; return False
        return True


def starts(c):

    k = Kill1.__new__(Kill1); H1.Tw.__init__(k, c); f = Kill1.floats13(k, np.maximum(k.a + k.b * NODE, 1e-300), PMA); R = lambda i, j: f[RIX[min(i, j), max(i, j)]]; o = []
    for n in ('n123', 'n213', 'n312'):
        _, b2, b3 = NAMES[n]; A, B, C = R(b2, b3), R(b2, b3) + R(0, b2) - R(0, b3), R(0, b2); s = np.abs(np.sqrt(B * B - 4 * A * C)) / (np.abs(R(b2, b3)) + np.abs(R(0, b2)) + np.abs(R(0, b3))); o.append((float(s.min()), n))
    return sorted(o, reverse=True)


def solve(c, cls=None):
    t0 = time.time(); o = dict(kill=False, why='', X='', W=''); m = None
    for s_, n0 in starts(c):
        try: m = CB[n0](c)
        except ValueError as x: o['why'] += ' %s: %s' % (n0, x); continue
        if m.ok: break
        o['why'] += ' %s: %s' % (n0, m.why)
    if m is None or not m.ok: return o
    m.raw = Kill1.floats13(m, m.xs, PMA); o['rd'] = m.rd; o['k'] = m; o['n0'] = m.NB; subs = {}; names = os.environ.get('NAMES', 'n132,n213,n231,n312,n321,n123').split(',')
    def sub(n, rf):
        if (n, rf) not in subs: subs[n, rf] = SubB(m, n, rf)
        return subs[n, rf]
    for s, w in (('W', 1), ('X', 0)):
        low = {}
        for kind in os.environ.get('ORDER', 'T,mod,tri').split(','):
            for nm, rf, k, sd in [(None, 0, m, s)] + [(nm, rf, sub(nm, rf), 'X' if rf == w else 'W') for nm in names for rf in (w, 1 - w) if (nm, rf) != ('n123', 0)]:
                if not k.ok: continue
                try: u, d, n = V3.tests(k, sd, kind)
                except ValueError: continue
                if u: o[s] = u if nm is None else '%s%d:%s' % (nm, rf, u); o['d' + s] = d if nm is None else dict(kind='ren', n=nm, rf=rf, q=k.q, pre=k.pre, mx=k.mx, st=k.st, bt=k.bt, S=d); break
                low[kind] = n if kind not in low else (max if kind == 'tri' else min)(low[kind], n)
            if o[s]: break
        o['low' + s] = low
        if not o[s] and not os.environ.get('BOTH'): break
    o['kill'] = bool(o['X'] and o['W']); o['sec'] = time.time() - t0; return o


V3.exact = lambda k: k.exact() if isinstance(k, V3.Sub) else True
V3.solve = solve


def lean_dat(o, cert, name='hdat'):

    t = V3.lean_dat(o, cert, name).replace('NKDSharp3.HRen.Sd7', 'NKDSharp3.HStart.Sd8'); i = t.index('noncomputable def %s : NKDSharp3.HRen.Dat7' % name)
    return t[:i] + 'noncomputable def %s : NKDSharp3.HStart.Dat8 := ⟨.%s, %spre, %sB, %sX, %sW⟩\n' % (name, o['n0'], name, name, name, name)


work = V3.work
if __name__ == '__main__':
    A = sys.argv; from multiprocessing import get_context; L = open(A[2]).read().splitlines(); dp = int(A[5]) if len(A) > 5 else 0; s = [0, 0, 0, 0]
    with get_context('fork').Pool(int(A[4])) as p, open(A[3], 'w') as f:
        for tg, nd, n, op, w, sec in p.imap_unordered(work, [(l, dp) for l in L]): print(tg, nd, 'pieces %d' % n, 'open %d' % op, '%.0f s' % sec, ' | '.join(x if isinstance(x, str) else 'X %s W %s' % x for x in w), sep='\t', file=f, flush=True); s[0] += 1; s[1] += n; s[2] += op == 0; s[3] += n == 1 and op == 0
    print(A[2].split('/')[-1], 'tubes %d, pieces %d, closed completely %d, of these whole %d' % tuple(s))
