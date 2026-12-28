"""input 33b): the box test of the cover makers (pk2fast_v3 / v4 Kernel) with compiled parts (cellf_core_v1.so beside this file).
on(F, F4, K4): F = pk2fast_v3, F4 = pk2fast_v4, K4 = the maker's class. Changes: FJ, newton, nodes in C (the same Newton steps, 8 nodes at a time); cell without a certificate = floating point twin of the exact test (same terms), cell and cellw with a certificate = the old exact code (its node zeros from C).
CELLF=0 in the environment: nothing changes. CELLF_CHECK=1: every call of cell is compared with the old code (value, answer), results on stderr."""
import ctypes, os, sys, time
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); I = ctypes.c_int; P = ctypes.c_void_p; D = ctypes.c_double; CHECK = os.environ.get('CELLF_CHECK') == '1'; stat = dict(cell=0, old=0, fj=0, newton=0, differ=0, tnew=0., told=0.)
OPC = dict(var=0, cst=1, add=2, sub=3, mul=4, neg=5, kmul=6)


def _i(a): return np.asarray(a, np.int32).ravel().ctypes.data_as(P), np.asarray(a, np.int32).ravel()


def _ops(prog):
    op, a, b, kr, ki = [], [], [], [], []
    for t in prog:
        o = t[0]
        if o == 'cstD': op.append(1); a.append(0); b.append(0); kr.append(t[1] / 2. ** t[3]); ki.append(t[2] / 2. ** t[3]); continue
        if o not in OPC: return None
        op.append(OPC[o]); q = (t[1], 0, 0, 0) if o in ('var', 'neg') else (0, 0, t[1], t[2]) if o == 'cst' else (t[1], 0, t[2], t[3]) if o == 'kmul' else (t[1], t[2], 0, 0); a.append(q[0]); b.append(q[1]); kr.append(float(q[2])); ki.append(float(q[3]))
    return [np.array(x, np.int32) for x in (op, a, b)] + [np.array(x, float) for x in (kr, ki)]


_hd = [None]


def late(g):
    """g = the globals of the maker, called before its main part: the way of one zero (newton, twindist, path of mono_make_v5tw) in C, the points of the flat charts by arrays; same steps, same limits"""
    if _hd[0] is None or os.environ.get('CELLF') == '0': return
    L, hd = _hd[0]; L.cf_new1.restype = D; L.cf_twin.restype = D; n0, t0, p0 = g['newton'], g['twindist'], g['path']; d_ = lambda v: P(v.ctypes.data)

    def typ():
        T = g['TYP']
        if g.get('_typ_of') is not T: g['_typ_of'] = T; g['_typ_c'] = np.ascontiguousarray(T, float)
        return g['_typ_c']

    def newton(l, x, it=14):
        h = hd(g['KB'])
        if not h: return n0(l, x, it)
        y = np.array(x, complex); a = np.array(l, float); e = L.cf_new1(P(h), d_(typ()), d_(a), d_(y), I(it)); return y, e

    def twindist(l, x):
        h = hd(g['KB'])
        if not h: return t0(l, x)
        y = np.array(x, complex); a = np.array(l, float); return L.cf_twin(P(h), d_(typ()), d_(a), d_(y))

    def path(l0, l1, x, tol=.01, hmin=2e-4):
        h = hd(g['KB'])
        if not h: return p0(l0, l1, x, tol, hmin)
        y = np.array(x, complex); a, b = np.array(l0, float), np.array(l1, float); stat['path'] = stat.get('path', 0) + 1; r = L.cf_path(P(h), d_(typ()), d_(a), d_(b), d_(y), D(tol), D(hmin))
        if CHECK:
            z = p0(l0, l1, x, tol, hmin)
            if (z is None) != (not r) or r and np.max(np.abs(z - y)) > 1e-7 * max(1., np.max(np.abs(z))): stat['differ'] += 1; print('CELLF PATH DIFFERS', bool(r), z is not None, None if z is None or not r else float(np.max(np.abs(z - y))), file=sys.stderr)
        return y if r else None
    g['newton'], g['twindist'], g['path'] = newton, twindist, path
    if g.get('FLAT') and 'RF_' in g:
        import itertools
        ins0, mid0, trim, RF, ESC = g['inside'], g['mid'], g['trim'], g['RF_'], g['ESC']; KS = np.array(list(itertools.product(range(7), repeat=3)), float); CR = list(itertools.product((0, 1), repeat=3))

        def insV(Q, eps=1e-9):
            t = Q[:, 0]; lt, l1, l2 = np.log(t), np.log(Q[:, 1]), np.log(Q[:, 2]); u = np.log1p(t * t) if ESC else np.log(1 - t); ok = np.ones(len(Q), bool)
            for q in RF: ok &= (q[0] * u + q[1] * lt if ESC else -2 * (q[0] * u + q[1] * lt)) - 2 * q[2] * l1 + q[3] * l2 <= q[4] + eps
            return ok

        def mid(lo, hi):
            q = trim(lo, hi, True)
            if q is None: return None
            lo, hi = np.array(q[0], float), np.array(q[1], float); c = .5 * (lo + hi)
            if ins0(c): return c
            Q = lo * (hi / lo) ** ((KS + .5) / 7); Q = Q[insV(Q)]
            if not len(Q): Q = np.array([[(lo, hi)[k][a] for a, k in enumerate(ks)] for ks in CR]); Q = Q[insV(Q)]
            if not len(Q): return None
            c = Q.mean(0); r = c if ins0(c) else Q[int(np.argmin(np.abs(np.log(Q / c)).max(1)))]
            if CHECK:
                z = mid0(list(lo), list(hi))
                if (z is None) != (r is None) or z is not None and np.max(np.abs(np.log(z / r))) > 1e-9: stat['differ'] += 1; print('CELLF MID DIFFERS', r, z, file=sys.stderr)
            return r
        g['mid'] = mid


def on(F, F4, K4):
    if os.environ.get('CELLF') == '0' or getattr(F.Kernel, '_cellf', None): return False
    try: L = ctypes.CDLL(os.path.join(HERE, 'cellf_core_v1.so'))
    except OSError as q: print('CELLF not loaded:', q, file=sys.stderr); return False
    L.cf_new.restype = P; F.Kernel._cellf = L; FJ0, NW0, cell0 = F.Kernel.FJ, F.Kernel.newton, F.Kernel.cell; NWK = K4.newton; nodes4 = F4.Kernel.nodes

    _g2 = {}; L.cf_grid2.restype = None; L.cf_grid1.restype = None

    def hd(s):
        h = s.__dict__.get('_h')
        if h is None:
            p, c = _ops(s.prog), _ops(s.cprog); h = 0
            if p and c and s.N <= 32:
                A = p + [np.array(s.out, np.int32)] + c + [np.array(s.outB, np.int32)] + [np.ascontiguousarray(x, float) for x in (s.PC, s.PY, s.U, s.P27, s.Q, s.U27)] + [np.array([list(m) for m in s.msC], np.int32), np.array([list(m) for m in s.msY], np.int32)]; s._ha = A; d = [x.ctypes.data_as(P) for x in A]
                h = L.cf_new(I(s.N), I(len(p[0])), *d[:6], I(len(c[0])), *d[6:12], I(s.DC), I(s.DY), I(s.LR), I(s.LM), I(len(s.U)), *d[12:]) or 0
                if h:
                    k = (s.DC, s.DY)
                    if k not in _g2: gs = np.cos(np.pi * (np.arange(6) + .5) / 6); U6 = np.array([[u, v, w] for u in gs for v in gs for w in gs]); mon = lambda ms: np.prod(U6[:, None, :] ** np.array([list(m) for m in ms])[None], axis=2); _g2[k] = U6, np.ascontiguousarray(np.linalg.pinv(mon(s.msY))), np.ascontiguousarray(mon(s.msC))
                    n1 = s.DC + 3; u1 = np.cos(np.pi * (np.arange(n1) + .5) / n1); v1 = np.cos(np.pi * (np.arange(6) + .5) / 6); vd = lambda u, d: u[:, None] ** np.arange(d + 1)[None]; g1 = [np.ascontiguousarray(z) for z in (u1, np.linalg.pinv(vd(u1, s.DC)), vd(u1, 2) @ np.linalg.inv(vd(np.array([-.9, 0., .9]), 2)), v1, np.linalg.pinv(vd(v1, s.DY)), vd(v1, s.DC))]; q = [z.ctypes.data_as(P) for z in g1]; L.cf_grid1(P(h), I(n1), q[0], q[1], q[2], I(6), q[3], q[4], q[5])
                    U6, PY6, M6 = _g2[k]; L.cf_grid2(P(h), I(len(U6)), U6.ctypes.data_as(P), PY6.ctypes.data_as(P), M6.ctypes.data_as(P))
            s._h = h
        return h

    _hd[0] = (L, hd)

    def FJ(s, Xb, Pm):
        h = hd(s)
        if not h: return FJ0(s, Xb, Pm)
        X = np.ascontiguousarray(Xb, complex); Q = np.ascontiguousarray(Pm, complex); B, N = X.shape; f = np.empty((B, N), complex); J = np.empty((B, N, N), complex); L.cf_fj(P(h), I(B), P(X.ctypes.data), P(Q.ctypes.data), P(f.ctypes.data), P(J.ctypes.data)); stat['fj'] += 1; return f, J

    def nw(s, Xb, Pm, its, tol, mode, old):
        h = hd(s); Q = np.asarray(Pm)
        if not h or np.iscomplexobj(Q): return old(s, Xb, Pm, its, tol)
        X = np.array(Xb, complex, order='C'); Q = np.ascontiguousarray(Q, float); B, N = X.shape; r = np.empty(B); J = np.empty((B, N, N), complex); stat['newton'] += 1
        if L.cf_newton(P(h), I(B), X.ctypes.data_as(P), Q.ctypes.data_as(P), I(its), D(tol), I(mode), r.ctypes.data_as(P), J.ctypes.data_as(P)): raise np.linalg.LinAlgError('singular')
        return X, r, J

    X, XT, G = F.X, F.XT, F.G; T64 = 2.0 ** 64; cw0 = K4.cellw

    def words(v):
        """real array v -> round(v 2^64) as (low, high) words of signed 128 bit numbers"""
        x = np.rint(v * T64); hi = np.floor(x / 4294967296.); lo = (x - hi * 4294967296.).astype(np.int64); hi = hi.astype(np.int64); return ((hi.astype(np.uint64) << np.uint64(32)) + lo.astype(np.uint64)), (hi >> np.int64(32)).astype(np.uint64)

    def fields(lo, hi):
        """last axis = monomials: number streams of 96 bits a field (magnitude, sign last), as integers"""
        neg = (hi >> np.uint64(63)).astype(bool); a = np.where(neg, ~lo + np.uint64(1), lo); b = np.where(neg, ~hi + (lo == 0).astype(np.uint64), hi)
        if (b >> np.uint64(30)).any(): raise AssertionError('field overflow')
        b2 = (b << np.uint64(1)) | (a >> np.uint64(63)); a2 = (a << np.uint64(1)) | neg.astype(np.uint64); q = np.empty(a.shape + (3,), np.uint32); q[..., 0] = a2 & np.uint64(0xffffffff); q[..., 1] = a2 >> np.uint64(32); q[..., 2] = b2; n = 12 * a.shape[-1]; t = q.tobytes(); return [int.from_bytes(t[n * i:n * i + n], 'little') for i in range(a.size // a.shape[-1])]

    def cert(s, p0, H, x0, facs, its, allf, old):
        """a certificate: fits and radii (best of all factors) in floating point, then the exact test once, with the old exact kernel"""
        h = hd(s)
        if not h or s.LR < s.DC: return old(s, p0, H, x0, facs=facs, certout=True, its=its)
        N = s.N; nC, nY = len(s.msC), len(s.msY); x = np.array(x0, complex); a, b, fa = (np.array(v, float) for v in (p0, H, facs)); sc = np.empty((nC, N), complex); sy = np.empty((nY, N * N), complex); rad = np.empty(N); res = np.empty(2); d_ = lambda v: v.ctypes.data_as(P); stat['cert'] = stat.get('cert', 0) + 1
        rc = L.cf_cell(P(h), d_(a), d_(b), d_(x), d_(fa), I(len(fa)), I(its), I(1 if isinstance(s, K4) else 0), I(1 if allf else 0), d_(sc), d_(sy), d_(rad), d_(res))
        if rc == 5: raise np.linalg.LinAlgError('singular')
        if rc in (2, 4): return dict(rc=rc, worst=np.inf, why='centre or nodes', x0=x)
        q = [max(1, int(np.ceil(v * T64)) + 1) for v in rad]; radN = q + q; base = dict(rc=3, worst=float(res[0]), x0=x, Amax=float(res[1]), rho=0., tr=[], sc=sc, radN=radN)
        if rc == 3: return base
        if not hasattr(s, '_px'): i6 = {t: i for i, t in enumerate(s.msC)}; iy = {t: i for i, t in enumerate(s.msY)}; s._px = np.array([i6[t] for t in s.ts6]), np.array([iy[t] for t in s.tsY])
        px, py = s._px; C = sc[px]; Yv = sy[py]; cr, ci, yr, yi = words(C.real.T), words(C.imag.T), words(Yv.real.T), words(Yv.imag.T); n6 = len(s.ts6)
        pdy = [G.dy_poly({(0, 0, 0): complex(p0[k]), tuple(1 if i == k else 0 for i in range(3)): complex(H[k])}) for k in range(3)]; E = np.zeros((3 + 2 * N, 2, n6, 2), np.uint64)
        for k in range(3):
            for t, v in pdy[k][0].items(): w = int(v) & ((1 << 128) - 1); E[k, 0, s.ts6.index(t)] = (w & (2 ** 64 - 1), w >> 64)
        for j, (r_, i_) in enumerate(zip(cr, ci)): E[3 + N:, 0, :, j] = r_; E[3 + N:, 1, :, j] = i_
        Yw = np.empty((N * N, 2, len(s.tsY), 2), np.uint64)
        for j, (r_, i_) in enumerate(zip(yr, yi)): Yw[:, 0, :, j] = r_; Yw[:, 1, :, j] = i_
        d = F.i32([1] * 3 + [0] * N + [1] * N), E.tobytes(), Yw.tobytes(); A = s.normA(d); B = s.normB(d, radN) if A is not None else None
        if B is None: stat['cert_old'] = stat.get('cert_old', 0) + 1; return old(s, p0, H, x0, facs=facs, certout=True, its=its)
        ok, w, rin = s.test(A, B, radN)
        if not ok: stat['cert_old'] = stat.get('cert_old', 0) + 1; return old(s, p0, H, x0, facs=facs, certout=True, its=its)
        r = dict(base, rc=0, worst=w, d=d); fr, fi, gr, gi = fields(*cr), fields(*ci), fields(*yr), fields(*yi)
        r['cert'] = dict(rows=s.rows, point='', N=N, p0=[float(v) for v in p0], H=[float(v) for v in H], DC=s.DC, DY=s.DY, radN=radN, row_ok=True, worst=w, float_rho=0., float_rmax=0., rinN=rin, RADMUL=1.0, engine='mixtm5', builder='XGSingleV1.buildProg1', params='ppoly', gen='pk2fast_v2', prog=s.prog, out=s.out, body=s.body, outB=s.outB,
                         pcs=[[[list(t), int(c)] for t, c in sorted(pdy[k][0].items())] for k in range(3)], par_st=[[] for _ in range(N)], lam_st=[], cen_st=[[[fr[l], fi[l]]] for l in range(N)], Y_st=[[[[gr[a_ * N + j], gi[a_ * N + j]]] for j in range(N)] for a_ in range(N)], LR=s.LR, LM=s.LM, SDATA=64, wd=96, WD=96)
        if CHECK:
            o = old(s, p0, H, x0, facs=facs, certout=True, its=its); c, e = r['cert'], o.get('cert'); dec = lambda z, n: [(-(f >> 1) if f & 1 else f >> 1) for f in [(z >> (96 * i)) & ((1 << 96) - 1) for i in range(n)]]; ok = e is not None and c['pcs'] == e['pcs'] and abs(w - o['worst']) < 1e-3 * o['worst'] + 1e-6 and all(abs(p - q_) <= 2e-9 * T64 for l in range(N) for m in (0, 1) for p, q_ in zip(dec(c['cen_st'][l][0][m], n6), dec(e['cen_st'][l][0][m], n6))) and F.twin(c)[2] if N <= 10 and stat['cert'] % 10 == 1 else e is not None and abs(w - o['worst']) < 1e-3 * o['worst'] + 1e-6
            if not ok: stat['differ'] += 1; print('CELLF CERT DIFFERS N %d worst %r %r' % (N, w, o['worst']), file=sys.stderr)
        return r

    def cellw(s, p0, H, x0, facs=(1.3, 1.7), certout=False, its=5): return cert(s, p0, H, x0, facs, its, True, cw0) if certout else cw0(s, p0, H, x0, facs=facs, certout=False, its=its)

    def cell(s, p0, H, x0, facs=(1.3, 1.7), certout=False, its=5):
        h = hd(s)
        if certout and h: return cert(s, p0, H, x0, facs, its, False, cell0)
        if certout or not h: return cell0(s, p0, H, x0, facs, certout, its)
        t0 = time.perf_counter(); N = s.N; x = np.array(x0, complex); a, b, fa = (np.array(v, float) for v in (p0, H, facs)); sc = np.empty((len(s.msC), N), complex); rad = np.empty(N); res = np.empty(2)
        rc = L.cf_cell(P(h), a.ctypes.data_as(P), b.ctypes.data_as(P), x.ctypes.data_as(P), fa.ctypes.data_as(P), I(len(fa)), I(its), I(1 if isinstance(s, K4) else 0), I(0), sc.ctypes.data_as(P), None, rad.ctypes.data_as(P), res.ctypes.data_as(P)); stat['cell'] += 1
        if rc == 5: raise np.linalg.LinAlgError('singular')
        if rc in (2, 4) or not res[0] < 1e15: r = dict(rc=4 if rc == 3 else rc, worst=np.inf, why='centre or nodes', x0=x)
        else: q = [max(1, int(np.ceil(v * 2.0 ** 64)) + 1) for v in rad]; r = dict(rc=rc, worst=float(res[0]), x0=x, Amax=float(res[1]), rho=0., tr=[], sc=sc, radN=q + q)
        if CHECK:
            t1 = time.perf_counter()
            try: o = cell0(s, p0, H, x0, facs, False, its)
            except np.linalg.LinAlgError: o = dict(rc=5, worst=np.inf)
            t2 = time.perf_counter(); stat['tnew'] += t1 - t0; stat['told'] += t2 - t1; u, v = r['worst'], o['worst']; ok = (r['rc'] == o['rc'] or r['rc'] in (2, 4) and o['rc'] in (2, 4)) and (u == v or abs(u - v) <= 1e-4 * abs(v) or min(u, v) > 1e6)
            if ok and 'sc' in r and 'sc' in o: ok = np.max(np.abs(r['sc'] - o['sc'])) < 1e-9 * max(1., np.max(np.abs(o['sc']))) and all(abs(i - j) <= 1e-3 * j + 40 or max(i, j) < 1e8 for i, j in zip(r['radN'], o['radN']))
            if not ok: stat['differ'] += 1; print('CELLF DIFFERS N %d rc %s %s worst %r %r H %s' % (N, r['rc'], o['rc'], u, v, list(b)), file=sys.stderr)
        return r
    K4.cellw = cellw; _grid = {}

    def init(s, rows, DC=6, DY=3, LR=8, LM=6, nn=None):
        """as before; the matrices of the nodes depend on the degrees alone and are made once"""
        s.rows, s.DC, s.DY, s.LR, s.LM = os.path.abspath(rows), DC, DY, LR, LM; s.RM = G.load_rows(rows); s.N = N = s.RM.NX; s.body, s.outB = G.chart_body(s.RM, N); s.prog, s.out = F.P1.buildProg1(N, s.body), F.P1.buildOut1(N, s.outB); s.cprog = F.P1.varsP(N + 3) + s.body
        A = s.prog; assert all(t[0] in F.OPC for t in A); a, b, kr, ki = [], [], [], []
        for t in A:
            o = t[0]; q = (t[1], 0, 0, 0) if o in ('var', 'neg') else (0, 0, t[1], t[2]) if o == 'cst' else (t[3], 0, t[1], t[2]) if o == 'cstD' else (t[1], 0, t[2], t[3]) if o == 'kmul' else (t[1], t[2], 0, 0); a.append(q[0]); b.append(q[1]); kr.append(q[2]); ki.append(q[3])
        s.cop, s.ca, s.cb, s.ckr, s.cki, s.cout, s.np = F.i32([F.OPC[t[0]] for t in A]), F.i32(a), F.i32(b), F.i64(kr), F.i64(ki), F.i32(s.out), len(A); assert DC <= LR and DY <= LM; nn = nn or DC + 3; k = (DC, DY, nn)
        if k not in _grid:
            gs = np.cos(np.pi * (np.arange(nn) + .5) / nn); U = np.array([[u, v, w] for u in gs for v in gs for w in gs]); mC, mY = G.monos3(DC), G.monos3(DY); mon = lambda ms, U_: np.prod(U_[:, None, :] ** np.array(ms)[None], axis=2); U27 = np.array([[u, v, w] for u in (-.9, 0, .9) for v in (-.9, 0, .9) for w in (-.9, 0, .9)]); q = G.monos3(2)
            _grid[k] = dict(U=U, msC=mC, msY=mY, ts6=F.MT.monos(DC), tsY=F.MT.monos(DY), PC=np.linalg.pinv(mon(mC, U)), PY=np.linalg.pinv(mon(mY, U)), nn=nn, U27=U27, P27=np.linalg.pinv(mon(q, U27)), Q=mon(q, U))
        s.__dict__.update(_grid[k]); s.calls = [0, 0]
    F.Kernel.__init__ = init; F.Kernel.FJ, F.Kernel.cell = FJ, cell; F.Kernel.newton = lambda s, Xb, Pm, its=30, tol=1e-15: nw(s, Xb, Pm, its, tol, 0, NW0); K4.newton = lambda s, Xb, Pm, its=30, tol=1e-15: nw(s, Xb, Pm, its, tol, 1, NWK); return True
