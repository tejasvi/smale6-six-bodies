import sys, math, json, os, time
sys.dont_write_bytecode = True; sys.set_int_max_str_digits(0)
import numpy as np
import hkill_emit_v1 as H1, hkill_emit_v2 as S2
from hkill_emit_v2 import *
from hkill_emit_v2 import Kill as Kill2
NAMES = dict(n123=(1, 2, 3), n132=(1, 3, 2), n213=(2, 1, 3), n231=(2, 3, 1), n312=(3, 1, 2), n321=(3, 2, 1)); RIX = {(0, 1): 4, (0, 2): 5, (0, 3): 6, (1, 2): 7, (1, 3): 8, (2, 3): 9}
QN = {('n123', 0): (1, [13], []), ('n132', 0): (-1, [18], []), ('n213', 0): (1, [4, 19, 19], [22, 21]), ('n231', 0): (-1, [18, 19], [21]), ('n312', 0): (1, [4, 19, 19], [22, 20]), ('n321', 0): (-1, [13, 19], [20]),
      ('n123', 1): (1, [16], [9]), ('n132', 1): (-1, [17], [9]), ('n213', 1): (1, [22, 21], [8, 19, 19]), ('n231', 1): (-1, [17, 21], [8, 19]), ('n312', 1): (1, [22, 20], [7, 19, 19]), ('n321', 1): (-1, [16, 20], [7, 19])}


def pickn(b):
    R = lambda i, j: RIX[min(i, j), max(i, j)]; return [0, b[0], 13, 14, R(0, b[0]), R(0, b[1]), R(0, b[2]), R(b[0], b[1]), R(b[0], b[2]), R(b[1], b[2]), 9 + b[0], 9 + b[1], 9 + b[2]]


_p0 = H1.packp; SCALE = [False]
def packp_s(g, EE, xs):
    p = _p0(g, EE, xs)
    if p is not None or not SCALE[0]: return p
    cf = PIN @ (g / monom(xs, EE))[:-1]
    if not np.isfinite(cf).all(): return None
    c0 = abs(complex(cf[0])); return None if c0 == 0 or c0 >= 2.0 ** -40 or c0 < 1e-250 else _p0(g * 2.0 ** int(math.ceil(-math.log2(c0))), EE, xs)
H1.packp = packp_s; S2.packp = packp_s


class KillF(S2.CLS[()]):
    def hmod(o, s, mode=0):
        for i in range(3): o.rb(s, 'R', i)
        SCALE[0] = True
        try: return S2.CLS[()].hmod(o, s, mode)
        finally: SCALE[0] = False
    def sidegs(o, s, f, wc, mode):
        SCALE[0] = True
        try: return S2.CLS[()].sidegs(o, s, f, wc, mode)
        finally: SCALE[0] = False


    def fT(o, s, b):

        return float(sum(np.sqrt(np.abs(k * np.prod([o.v[j] for j in l], axis=0) / np.prod([o.v[j] for j in d], axis=0))) for k, l, d in QU[s]['Y%d' % b]).max())
    def frat(o, s):
        if (s, 'fr') not in o.Q: o.Q[s, 'fr'] = [k * np.prod([o.v[i] for i in l], axis=0) / np.prod([o.v[i] for i in d], axis=0) for k, l, d in QU[s]['R'] + [Q32[s]]]
        return o.Q[s, 'fr']
    def fmod(o, s):

        r0, r2, r3 = [np.sqrt(np.abs(x)) for x in o.frat(s)[:3]]; m1, m2, m3 = [o.v[i].real for i in (M1, M2, M3)]; G = (m1 + r0 ** 3 + m2 * r2 ** 3 + m3 * r3 ** 3) / (1 + m1 + m2 + m3)
        if G.max() >= .97: return 9.
        r = ((r0 ** 3 + G) / (1 - G)).max(); A = o.matA(s); Aa = np.abs(A); N0 = np.zeros((8, 8))
        for l, u in enumerate(PV[s]): N0[u] = Aa[CEN, l] / Aa[CEN, l, u]; N0[u, u] = 0
        N0[1, 0] = N0[6, 7] = r / m1[CEN]; e1 = o.bt[M1][4]; sl = tuple(-x for x in e1); f, wc = o.flat(Aa, N0, [(1, 0, sl), (6, 7, sl)]); mu = np.array([monom(o.xs, f[j]) * wc[j] for j in range(8)]); As = A * mu.T[:, None, :]
        ac = np.einsum('nlj,lj->nl', As.conj(), As[CEN]) / np.einsum('nlj,nlj->nl', As.conj(), As).real; B = As * ac[:, :, None]
        try: Di = np.linalg.inv(B[CEN][:, PIV])
        except np.linalg.LinAlgError: return 9.
        E_ = np.abs(np.eye(8)[PIV][None] - np.einsum('il,nlj->nij', Di, B)); N = np.zeros((len(NODE), 8, 8)); N[:, PIV] = E_; N[:, 1, 0] = r * np.abs(mu[0] / mu[1]) / m1; N[:, 6, 7] = r * np.abs(mu[7] / mu[6]) / m1; return float(np.abs(np.linalg.eigvals(N)).max()) if np.isfinite(N).all() else 9.
    def ftri(o, s):

        A = o.matA(s); f, wc = o.shape6(s); mu = np.array([monom(o.xs, f[j]) * wc[j] for j in range(8)])
        try: sol = -np.linalg.solve(A[:, :, BL], np.stack([A[:, :, 0] * mu[0][:, None], A[:, :, 1] * mu[1][:, None]], axis=2)) / mu[BL].T[:, :, None]
        except np.linalg.LinAlgError: return -1.
        return o.formfloat(s, sol, mu, o.frat(s))['sep']


class Sub(KillF):

    def __init__(o, m, n, rf):
        for a in ('c', 's', 'A', 'T', 'P', 'a', 'b', 'dg', 'xs', 'lz'): setattr(o, a, getattr(m, a))
        o.Q = {}; o.why = ''; o.m, o.n, o.rf, b = m, n, rf, NAMES[n]; k, l, d = QN[n, rf]; f = m.raw; f = f + [1 + f[0] * f[b[1]], 1 + f[0] * f[b[2]]]; pk = o.pk = pickn(b); o.ex = None
        o.v = [f[i] for i in pk] + [k * np.prod([m.v[i] for i in l], axis=0) / (np.prod([m.v[i] for i in d], axis=0) if d else 1)]
        for t in BASEP: o.v.append(fval(o.v, t))
        o.bt = {M1: (0, 0, 0, 0, m.s.env[9 + b[0]][2])}; o.ok = all(np.isfinite(x).all() for x in o.v)
    def exact(o):
        if o.ex is None: o.ex = o.exact_()
        return o.ex
    def exact_(o):
        m, b, pk = o.m, NAMES[o.n], o.pk; k, l, d = QN[o.n, o.rf]; q = m.quo(k, l, d)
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


exact = lambda k: k.exact() if isinstance(k, Sub) else True


def tests(k, s, kind):

    if kind == 'T':
        low = 9.
        for b in (3, 1):
            n = k.fT(s, b); low = min(low, n)
            if n < .999 and exact(k):
                n, d = k.t1(s, b)
                if d: return 'T%d' % b, d, n
        return None, None, low
    if kind == 'mod':
        n = k.fmod(s)
        if n < .97 and exact(k) and None not in [k.rb(s, 'R', i) for i in range(3)]:
            for mode in (0, 1):
                q = k.hmod(s, mode)
                if q['kill']: return kind, q['dat'], n
        return None, None, n
    n = k.ftri(s)
    if n > SEP and exact(k) and all(r is not None and r['rd'] < .35 * 2 ** 64 for r in k.ratios(s)[0]):
        for mode in (1, 0):
            q = k.tri(s, mode)
            if q['kill']: return kind, q['dat'], n
    return None, None, n


SEP = float(os.environ.get('SEP', '.12'))


def solve(c, cls=None):
    t0 = time.time(); m = KillF(c); o = dict(kill=False, why='', X='', W='')
    if not m.ok: o['why'] = m.why; return o
    m.raw = Kill1.floats13(m, m.xs, PMA); o['rd'] = m.rd; o['k'] = m; subs = {}; names = [n for n in os.environ.get('NAMES', 'n132,n213,n231,n312,n321,n123').split(',')]
    def sub(n, rf):
        if (n, rf) not in subs:
            try: subs[n, rf] = Sub(m, n, rf)
            except Exception as x: z = Sub.__new__(Sub); z.ok = False; z.why = repr(x)[:60]; subs[n, rf] = z
        return subs[n, rf]
    for s, w in (('W', 1), ('X', 0)):
        low = {}
        for kind in os.environ.get('ORDER', 'T,mod,tri').split(','):
            L = [(None, 0, m, s)] + [(nm, rf, sub(nm, rf), 'X' if rf == w else 'W') for nm in names for rf in (w, 1 - w) if (nm, rf) != ('n123', 0)]
            for nm, rf, k, sd in L:
                if not k.ok: continue
                try: u, d, n = tests(k, sd, kind)
                except ValueError: continue
                if u: o[s] = u if nm is None else '%s%d:%s' % (nm, rf, u); o['d' + s] = d if nm is None else dict(kind='ren', n=nm, rf=rf, q=k.q, pre=k.pre, mx=k.mx, st=k.st, bt=k.bt, S=d); break
                low[kind] = n if kind not in low else (max if kind == 'tri' else min)(low[kind], n)
            if o[s]: break
        o['low' + s] = low
        if not o[s] and not os.environ.get('BOTH'): break
    o['kill'] = bool(o['X'] and o['W']); o['sec'] = time.time() - t0; return o


def sdT7(d):
    if d['kind'] != 'ren': return '.same (%s)' % sdT6(d)
    return '.ren ' + rec([('n', '.' + d['n']), ('rf', 'true' if d['rf'] else 'false'), ('q', QdT(d['q'])), ('pre', '⟨%s, %s⟩' % (I3(d['pre']['mx']), Sts(d['pre']['st']))), ('mx', I3(d['mx'])), ('st', Sts(d['st'])), ('bt', Bs(d['bt'])), ('S', sdT6(d['S']))], '    ')


def lean_dat(o, cert, name='hdat'):

    k = dict(o); k['dX'] = k['dW'] = dict(kind='t3', r=[(0, None)] * 3); T = o['k'].T; T.ul = [0 if r == 0 else u for u, r in zip(T.ul, T.D['rl'])]; t = H1.lean_dat(k, cert, name); t = t[:t.index('\ndef %sX :' % name)]; p = o['k'].pre
    return t + '\ndef %sX : NKDSharp3.HRen.Sd7 := %s\n\ndef %sW : NKDSharp3.HRen.Sd7 := %s\n\ndef %spre : NKDSharp3.HQV6.Pre := ⟨%s, %s⟩\n\nnoncomputable def %s : NKDSharp3.HRen.Dat7 := ⟨%spre, %sB, %sX, %sW⟩\n' % (name, sdT7(o['dX']), name, sdT7(o['dW']), name, I3(p['mx']), Sts(p['st']), name, name, name, name, name)


def load(l):
    c = json.loads(l)
    for k in ('xA', 'xB', 'uPolys', 'rhoC', 'ucR', 'ucI', 'lam', 'rd', 'ell', 'G', 'E'):
        if k in c: c[k] = [int(v) for v in c[k]]
    return c


def trouble(o):

    q = 0
    for s in 'WX':
        if o.get(s): continue
        l = o.get('low' + s) or {}
        if not l: q += 60; continue
        q += min(40 * max(0, min(l.get('T', 9.), 9.) - .9), 40 * max(0, min(l.get('mod', 9.), 9.) - .8), 60 * max(0, .9 - l.get('tri', -1.)))
    return q


def cut(c, dp):
    o = solve(c)
    if o['kill']: return 1, 0, [(o['X'], o['W'])]
    if dp == 0: return 1, 1, [(o['X'] or '-', o['W'] or '-')]
    best = None
    for ax in range(3):
        L = [SB.half(c, ax, s) for s in (0, 1)]; q = [solve(x) for x in L]; r = (-sum(z['kill'] for z in q), sum(trouble(z) for z in q))
        if best is None or r < best[0]: best = (r, ax, L, q)
    n = op = 0; w = ['wsn'[best[1]]] if False else ['axis%d' % best[1]]
    for x, z in zip(best[2], best[3]): a = (1, 0, [(z['X'], z['W'])]) if z['kill'] else cut(x, dp - 1); n += a[0]; op += a[1]; w += a[2]
    return n, op, w


SB = None
def work(a):
    global SB
    l, dp = a; c = load(l); t = time.time()
    if dp and SB is None: av = sys.argv; sys.argv = ['x', 'hkill_emit_v2']; import subtube_v2; sys.argv = av; SB = subtube_v2
    os.environ['BOTH'] = '1'
    try: n, op, w = cut(c, dp)
    except Exception as e:
        import traceback; n, op, w = 0, 1, ['EXC ' + repr(e)[:90] + traceback.format_exc()[-200:].replace('\n', ' ')]
    return c.get('tag'), c.get('node'), n, op, w, time.time() - t


if __name__ == '__main__':
    A = sys.argv; from multiprocessing import get_context; L = open(A[2]).read().splitlines(); dp = int(A[5]) if len(A) > 5 else 0; s = [0, 0, 0, 0]
    with get_context('fork').Pool(int(A[4])) as p, open(A[3], 'w') as f:
        for tg, nd, n, op, w, sec in p.imap_unordered(work, [(l, dp) for l in L]): print(tg, nd, 'pieces %d' % n, 'open %d' % op, '%.0f s' % sec, ' | '.join(x if isinstance(x, str) else 'X %s W %s' % x for x in w), sep='\t', file=f, flush=True); s[0] += 1; s[1] += n; s[2] += op == 0; s[3] += n == 1 and op == 0
    print(A[2].split('/')[-1], 'tubes %d, pieces %d, closed completely %d, of these whole %d' % tuple(s))
