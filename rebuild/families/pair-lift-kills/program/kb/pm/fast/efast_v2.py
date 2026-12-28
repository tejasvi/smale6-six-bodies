""
import ctypes, os, sys, inspect
import numpy as np
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__)); L = ctypes.CDLL(os.path.join(HERE, 'ecov_v1.so')); I = ctypes.c_int; P = ctypes.c_void_p; DB = ctypes.c_double
CHECK = os.environ.get('EFAST_CHECK') == '1'; stat = dict(pre=0, pre_old=0, rows=0, rows_old=0, leaves=0, leaf_bad=0, differ=0)
E = D = VF = None


class Lazy:
    """a cover found by the C code, not yet tested in exact fractions"""
    __slots__ = ('nseg', 'kd', 'kk', 'bm', 'be', 'tail')

    def __init__(s, *a): s.nseg, s.kd, s.kk, s.bm, s.be, s.tail = a

    def segs(s): return [(Fr(m) * Fr(2) ** e if e >= 0 else Fr(m, 1 << -e), k, q) for m, e, k, q in zip(s.bm, s.be, s.kd, s.kk)]


def crow(s, H, ex, n0h, j, e, n, d, of):
    ns = I(); kd, kk, be, tail = (I * 30)(), (I * 30)(), (I * 30)(), (I * 2)(); bm = ctypes.create_string_buffer(480); a = DB(0.); S = (I * 6)(n, E.TH, d['FS'], E.H_, of, d['Gp'])
    rc = L.ec_row(I(j), I(e), S, H, ex, I(n0h), ctypes.byref(ns), kd, kk, bm, be, tail, ctypes.byref(a))
    if rc != 1: return rc, a.value, None
    m = ns.value; b = bm.raw; return 1, a.value, Lazy(m, list(kd[:m]), list(kk[:m]), [int.from_bytes(b[16 * i:16 * i + 16], 'little', signed=True) for i in range(m)], list(be[:m]), (tail[0], tail[1]))


def erow(s, j, e, n, d, sg, light):
    """the row of eleaf_v9 in exact numbers; light: without the float hints"""
    S_ = (6, 7, 8) if j == 0 else (4, 5, 6); W, uB = s.W, E.uB; a = (j, e, [W(n + q) for q in ((9, 10, 10) if j == 0 else (7, 9, 10))] + [W(n + q) for q in (12, 13, 14, 15)], W(n + 16), W(n + 17), [W(n + q) for q in S_], 3 * uB(W(E.TH)) * uB(W(d['FS'])) * uB(W(n + 11)), uB(W(E.H_)), uB(W(n + 1)) if j else None, s.o5r(n, j, sg, d) if j == 0 else None)
    if not light: return E.ERow(*a)
    R = E.ERow.__new__(E.ERow); j, e, B, P4, FH, S, C, uH, uA, O5 = a; R.j, R.e, R.B, R.P4, R.S, R.C, R.uA, R.O5 = j, e, B, P4, S, C, uA, O5; R.uW = uB(FH) * uH ** 2; R.l3 = E.lBn(FH) ** 3; R.uS = [uB(x) for x in S]; R.uQ = uB(B[1]) if j == 0 else (uB(B[1]), uB(B[2])); return R


def exact(s, j, e, n, d, sg, c):
    """the cover c tested with the exact tests of eleaf_v9, or None"""
    R = erow(s, j, e, n, d, sg, True); a = Fr(0); out = []
    for b, kd, k in c.segs():
        if not (b > a and R.seg(kd, E.VT[k], a, b)): return None
        out.append((b, kd, k, R.u)); a = b
    return (out, c.tail) if R.tl(c.tail[0], E.VT[c.tail[1]], a) else None


def tryrows(s, pg, n0, c0, pvs, todo, rows, old):
    r = s.rgs
    if not isinstance(r, VF.Regs): stat['rows_old'] += 1; return old(pvs, todo)
    r.hull(); H = r.H; ex = s.gr.get('exc')
    if ex is None: ex = s.gr['exc'] = (I * len(s.exl))(*s.exl)
    for i, (j, sg, d) in enumerate(pg.RWS):
        if (j, sg) not in todo: continue
        n = n0 + E.NT * i; e = c0 * sg if j == 0 else 0; of = E.OFS[(j, sg)]; stat['rows'] += 1
        if min(d['FS'], d['Gp'], of) < VF.N0 or n + E.NT - VF.N0 > r.done: rc = 3
        else: rc, a, c = crow(s, H, ex, VF.N0, j, e, n, d, of)
        if rc == 3:
            stat['rows_old'] += 1
            if j == 0 and s.W(n + 3)[0] <= 0: s.why = 'tz'; continue
            c, a = erow(s, j, e, n, d, sg, False).cover()
        elif rc == 2: s.why = 'tz'; continue
        if CHECK:
            if j == 0 and s.W(n + 3)[0] <= 0: c1, a1 = 'tz', 0.
            else: c1, a1 = erow(s, j, e, n, d, sg, False).cover()
            c2 = exact(s, j, e, n, d, sg, c) if isinstance(c, Lazy) else c
            if c1 != c2 or (c1 is None and abs(a - a1) > 1e-9 * abs(a1)): stat['differ'] += 1; print('EFAST ROW DIFFERS', (j, sg), a, a1, None if c2 is None else [(float(q[0]), q[1], q[2]) for q in c2[0]], None if c1 is None else [(float(q[0]), q[1], q[2]) for q in c1[0]], file=sys.stderr)
        if c: rows[(j, sg)] = (pvs[(j, sg)], c)
        else: s.reach[(j, sg)] = max(a, s.reach.get((j, sg), 0.))


def fin_(s, rows, c0, sgn):
    """every row of the leaf once more in exact fractions, then as before"""
    n0 = s.pg.N0; stat['leaves'] += 1
    for i, (j, sg, d) in enumerate(s.pg.RWS):
        pv, c = rows[(j, sg)]
        if isinstance(c, Lazy):
            x = exact(s, j, c0 * sg if j == 0 else 0, n0 + E.NT * i, d, sg, c)
            if x is None:
                stat['leaf_bad'] += 1; x, _ = erow(s, j, c0 * sg if j == 0 else 0, n0 + E.NT * i, d, sg, False).cover()
                if x is None: s.why = 'E exact'; s.sc = 45.; s.share = np.array([.34, .33, .33]); return
            rows[(j, sg)] = (pv, x)
    return s._fin0(rows, c0, sgn)


def pre(s, pg, n0, c0, al, m, want=None):
    M125, NT = E.M125, E.NT; k = (id(pg), c0); stat['pre'] += 1
    if k not in E._CD:
        st = list(pg.st)
        for i, (j, sg, d) in enumerate(pg.RWS): st += E.etail(j, sg, d, n0 + NT * i, 6, c0)
        E._CD[k] = E._code(st)
    r = {i: M125 @ D.poly(z)[0] for i, z in enumerate(s.e14)}; A = np.empty((23, 125), complex); g = (I * 2)(); ng = I(); far = DB(0.)
    with np.errstate(all='ignore'): E._CD[k](r)
    s.gr_ = r; op, reach = [], {}
    for i, (j, sg, d) in enumerate(pg.RWS):
        n = n0 + NT * i
        for q in range(NT): A[q] = r[n + q]
        A[18] = r[E.OFS[(j, sg)]]; A[19] = r[E.H_]; A[20] = r[E.TH]; A[21] = r[d['FS']]; A[22] = r[d['Gp']]
        rc = L.ec_pre(I(j), I(c0 * sg if j == 0 else 0), P(A.ctypes.data), DB(m), DB(E.MW), I(1 if want else 0), g, ctypes.byref(ng), ctypes.byref(far))
        if rc == 3: raise ValueError('not finite')
        if rc == 4:
            stat['pre_old'] += 1
            if want is not None: [want.pop(q) for q in list(want) if q != 'x']
            return s._pre0(pg, n0, c0, al, m, want)
        if rc == 2: op.append((j, sg)); reach[(j, sg)] = 0.; continue
        if want: want[(j, sg)] = list(g[:ng.value])
        if rc == 0: op.append((j, sg)); reach[(j, sg)] = far.value; break
    if CHECK:
        w1 = {'x': 1} if want else None; o = s._pre0(pg, n0, c0, al, m, w1); w0 = dict(want) if want else None; same = (o is None) == (not op) and (w1 or {}) == (w0 or {}) and (o is None or (o[0] == op and all(abs(o[1][q] - reach[q]) <= 1e-9 * abs(reach[q]) for q in op)))
        if not same: stat['differ'] += 1; print('EFAST PRE DIFFERS', op, reach, w0, None if o is None else o[:2], w1, file=sys.stderr)
    if not op: return None
    with np.errstate(all='ignore'): return op, reach, s.gridshare(pg, n0, op, reach, r)


def on(E_, D_, VF_):
    global E, D, VF
    E, D, VF = E_, D_, VF_
    if hasattr(E, '_efast'): return
    C0 = E.ERow.cover; E.ERow._cover0 = C0

    def cover(s, nmax=30):      
        try: return C0(s, nmax)
        except OverflowError: stat['overflow'] = stat.get('overflow', 0) + 1; return None, 0.
    E.ERow.cover = cover
    vt = (I * 128)(*[int(x) for q in E.VT for x in q]); L.ec_init(vt); E._efast = sys.modules[__name__]; B = E.EBox; src = inspect.getsource(B.core); a = src.index('        def tryrows(pvs, todo):\n'); b = src.index('        s.reach = {}; al = ')
    t = src[:a] + src[a:b].replace('def tryrows(', 'def tryrows_old(', 1) + '        def tryrows(pvs, todo): return _efast.tryrows(s, pg, n0, c0, pvs, todo, rows, tryrows_old)\n' + src[b:]; lines = t.split('\n'); ind = len(lines[0]) - len(lines[0].lstrip()); ns = {}
    exec(compile('\n'.join(q[ind:] for q in lines), 'eleaf_v9.core (efast_v1)', 'exec'), E.__dict__, ns); B.core = ns['core']; B._fin0 = B.fin_; B.fin_ = fin_; B._pre0 = B.pre; B.pre = pre
