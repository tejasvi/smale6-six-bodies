"""tracker.py: the solutions along a path of boxes, by Newton steps in C (tracker.c): the equations of a kind and their derivatives become one straight-line program with shared parts"""
import ctypes
import os
import numpy as np
_L, _P, _I = ctypes.CDLL(os.environ['TRACKER']), ctypes.c_void_p, ctypes.c_int
_L.ng_track.argtypes = [_P, _I, _P, _I, _P, _I, _I, _P, _P]
_KP = {}


class _Prog(ctypes.Structure):
    _fields_ = [(n, _I) for n in ("nslot", "nin", "nw", "np", "nconst", "nins")] + [(n, _P) for n in ("op", "d", "a", "b", "r", "con", "fo", "jo")]


class Dag:
    def __init__(s): s.n = []; s.ix = {}
    def _mk(s, k):
        i = s.ix.get(k)
        if i is None: i = s.ix[k] = len(s.n); s.n.append(k)
        return i
    def inp(s, i): return s._mk(("i", i, -1, 0.0))
    def con(s, c): return s._mk(("c", -1, -1, complex(c)))
    def isc(s, i): return s.n[i][0] == "c"
    def add(s, a, b):
        if a is None: return b
        if b is None: return a
        if s.isc(a) and s.isc(b): return s.con(s.n[a][3] + s.n[b][3])
        if s.isc(a) and s.n[a][3] == 0: return b
        if s.isc(b) and s.n[b][3] == 0: return a
        return s._mk((0, min(a, b), max(a, b), 0.0))
    def neg(s, a): return None if a is None else (s.con(-s.n[a][3]) if s.isc(a) else s._mk((2, a, -1, 0.0)))
    def sub(s, a, b):
        if b is None: return a
        if a is None: return s.neg(b)
        if s.isc(a) and s.isc(b): return s.con(s.n[a][3] - s.n[b][3])
        if s.isc(b) and s.n[b][3] == 0: return a
        return s._mk((1, a, b, 0.0))
    def mul(s, a, b):
        if a is None or b is None: return None
        if s.isc(b): a, b = b, a
        if s.isc(a):
            c = s.n[a][3]
            if s.isc(b): return s.con(c * s.n[b][3])
            if c == 1: return b
            if c == -1: return s.neg(b)
            if c.imag == 0: return s._mk((5, b, -1, c.real))
            return s._mk((3, a, b, 0.0))
        return s._mk((3, min(a, b), max(a, b), 0.0))


class Prog:
    def __init__(s, g, nw, np_, F, J):
        """F: nw node ids, J: nw x nw node ids (None = 0)"""
        outs = [x for x in F if x is not None] + [x for r in J for x in r if x is not None]; use = set(); st = list(outs)
        while st:
            i = st.pop()
            if i in use: continue
            use.add(i); k = g.n[i]
            if k[0] not in ("i", "c"): st += [x for x in k[1:3] if x >= 0]
        order = sorted(use); nin = nw + np_; cons = [i for i in order if g.n[i][0] == "c"]; ops = [i for i in order if g.n[i][0] not in ("i", "c")]; sl = {i: g.n[i][1] for i in order if g.n[i][0] == "i"}
        for j, i in enumerate(cons): sl[i] = nin + j
        last = {i: i for i in ops}
        for i in ops:
            for x in g.n[i][1:3]:
                if x in last: last[x] = max(last[x], i)
        keep = set(outs); free = []; top = nin + len(cons); dead = {}
        for i in ops:
            if i not in keep: dead.setdefault(last[i], []).append(i)
        O, D, A, B_, R = [], [], [], [], []
        for i in ops:
            k = g.n[i]; a = sl[k[1]]; b = sl[k[2]] if k[2] >= 0 else 0
            if free: d = free.pop()
            else: d = top; top += 1
            for x in dead.get(i, ()):
                if x != i: free.append(sl[x])
            sl[i] = d; O.append(4 if k[0] == 3 and k[1] == k[2] else k[0]); D.append(d); A.append(a); B_.append(b); R.append(k[3] if k[0] == 5 else 0.0)
        i4 = lambda v: np.array(v if len(v) else [0], dtype=np.int32); s.keep = [i4(O), i4(D), i4(A), i4(B_), np.array(R if R else [0.0], dtype=float), np.array([v for i in cons for v in (g.n[i][3].real, g.n[i][3].imag)] or [0.0], dtype=float), i4([-1 if x is None else sl[x] for x in F]), i4([-1 if x is None else sl[x] for r in J for x in r])]
        s.nw, s.np, s.nin, s.nins, s.nslot = nw, np_, nin, len(ops), top; s.c = _Prog(top, nin, nw, np_, len(cons), len(ops), *[a.ctypes.data for a in s.keep]); s.p = ctypes.addressof(s.c)


def kind_prog(K, SC, npin):
    key = (id(K), npin); r = _KP.get(key)
    if r is None or r[0] is not K:
        g = Dag(); m = K["m"]; one = 2.0 ** SC; Z = g.con(0.0)
        def conv(prog):
            v = []
            def ref(x): i = len(v) - 1 - (x - 1 if x >= 1 else 0); return v[i] if 0 <= i < len(v) else Z
            for nd in prog:
                t = nd[0]
                if t == "fv": v.append(g.inp(nd[1]))
                elif t == "pv": v.append(g.inp(m + nd[1]) if nd[1] < npin else Z)
                elif t == "cst": v.append(g.con(complex(nd[1] / one, nd[2] / one)))
                elif t == "add": v.append(g.add(ref(nd[1]), ref(nd[2])))
                elif t == "sub": v.append(g.sub(ref(nd[1]), ref(nd[2])))
                elif t == "neg": v.append(g.neg(ref(nd[1])))
                elif t == "mul": v.append(g.mul(ref(nd[1]), ref(nd[2])))
                elif t == "smul": v.append(g.mul(g.con(float(nd[1])), ref(nd[2])))
                else: raise ValueError(nd)
            return v
        a, b = conv(K["FP"]), conv(K["JP"]); r = _KP[key] = (K, Prog(g, m, npin, [a[k] for k in K["FO"]], [[b[k] for k in row] for row in K["JO"]]))
    return r[1]


def install(G, steps):
    """the function track of G in C; steps[0] = number of steps from the centre to the whole box"""
    old = G.track

    def track(fs, seed, c, h, Z, nsteps=None):
        nsteps = nsteps or steps[0]
        K = fs.K
        m, N = K['m'], len(Z[0])
        ps = [list(G.base_arrays(c, h, Z, sig)) for sig in np.linspace(0.0, 1.0, nsteps + 1)[1:]]
        n = len(ps[0])
        A = np.empty((nsteps, n, N), dtype=complex)
        for t, q in enumerate(ps):
            for j, a in enumerate(q):
                A[t, j] = a
        pr = kind_prog(K, fs.SC, n)
        z, e = np.empty((m, N), dtype=complex), np.empty(nsteps + 1)
        s = np.array([complex(v) for v in seed], dtype=complex)
        if len(s) != m or _L.ng_track(pr.p, N, s.ctypes.data, nsteps, A.ctypes.data, 4, 3, z.ctypes.data, e.ctypes.data):
            return old(fs, seed, c, h, Z)
        ok = bool(np.isfinite(e[:-1]).all() and (e[:-1] <= 1e-3).all())
        return [z[k].copy() for k in range(m)], bool(ok and np.isfinite(e[-1]) and e[-1] < 1e-9), float(e[-1])
    G.track = track
