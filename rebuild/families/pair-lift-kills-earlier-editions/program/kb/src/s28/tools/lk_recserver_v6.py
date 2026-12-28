#!/usr/bin/env python3
""
import json, math, os, sys
os.environ.setdefault('CSC_EXE', '@KIT@/kb/src/s03/bin/cscore_v5_bundle.sh')
sys.path.insert(0, '@KIT@/kb/src/s03/py')
out = os.fdopen(os.dup(1), 'w'); os.dup2(2, 1)                 # whatever the imported tools print goes to stderr
import csgen_c_v2 as CS  # noqa: E402
CS.install()
TV = CS.CG.TV
sys.path.insert(0, '@KIT@/kb/src/s17/mixk/py')
import leanprog_v1 as LP  # noqa: E402
import mixcore_twin_v4 as C_  # noqa: E402
import mixtm4_twin_v1 as T_  # noqa: E402
sys.path.insert(0, '@KIT@/kb/src/s28/tools')
import tmfast_v5 as FT_  # noqa: E402  (compiled Taylor products, same integers)
FT_.on()
_M = '@KIT@/kb/src/s22/lean/MixHoTM/'
PRG = {n: LP.read_prog(_M + n + '.lean') for n in ('RowsFM1', 'RowsHM1')}
_K = {}


def centre(r):
    o = r['orders']; W = int(r['kit']['W'])
    if W not in _K: _K[W] = [T_.mk_kit(g, 64, W) for g in range(max(o.values()) + 1)]
    Ks = _K[W]; pr, ou = PRG['RowsHM1' if r['chart'].startswith('huge') else 'RowsFM1']
    iv = lambda q: [int(v) for v in q]  # noqa: E731
    X, _ = C_.newton(Ks, 3, 6, o['cdeg'], o['ydeg'], iv(r['box']['pc']), iv(r['box']['h']), [tuple(iv(v)) for v in r['seed']['x0']], [[tuple(iv(v)) for v in y] for y in r['seed']['Y0']], pr, ou)
    K = Ks[o['cdeg']]; ms = T_.monos(o['cdeg'])

    def dg(x):
        d = T_.digits(K, x)
        return [int(v) for v in d] if isinstance(d, (list, tuple)) else [int(d.get(m, 0)) for m in ms]
    return [[dg(z[0]), dg(z[1])] for z in X[:6]]


S2, G, H, CE, mp, np = TV.S2, TV.G, TV.H, TV.CE, TV.mp, TV.np


def to_fac(par, path):
    sp = S2.subPar([(int(a), bool(u)) for a, u in path], par.pc, par.h)
    if sp is None: return None
    pcs, hs = sp; uc = [(pcs[t] - par.pc[t]) / par.h[t] for t in range(3)]; X0 = []
    for z in par.rec['centre'][:6]:
        X0.append(complex(*[sum(d * uc[0] ** m[0] * uc[1] ** m[1] * uc[2] ** m[2] for d, m in zip(z[i], par.monos)) / S2.ONE for i in (0, 1)]))
    pm = [mp.mpf(v) / S2.ONE for v in pcs]
    a2, w, sd, d12, d13, tq = [complex(z) for z in G.refine(par.ch, np.array(X0, dtype=complex), pm)]
    xf = np.array([a2, 1 / w, sd / w, d12 * w, d13 * w / sd, tq * w / sd], dtype=complex); y = np.array([complex(z) for z in G.refine(par.cs.get('factored')[0], xf, pm)], dtype=complex)
    res = S2.twin64(par.cs, 'factored', par.rec['cls'], y, pcs, hs, par.cfg, par.KW)
    if not res.get('ok'):
        q = patient(par, 'factored', y, pcs, hs) if float(res.get('worst') or 0) >= 8 and res.get('worst') != float('inf') else None
        if q is None: return dict(fail='twin', worst=str(res.get('worst')), move=float(np.max(np.abs(y - xf) / np.abs(xf))))
        return dict(box=dict(pc=pcs, h=hs), seed=dict(x0=[list(v) for v in q['x0']], Y0=[[list(v) for v in row] for row in q['y0']]), radii=dict(rR=q['rad'][:6], rI=q['rad'][6:]), relaxed=q['n'], move=float(np.max(np.abs(y - xf) / np.abs(xf))), w=[abs(w), abs(sd)])
    return dict(box=dict(pc=pcs, h=hs), seed=dict(x0=[list(v) for v in res['x0']], Y0=[[list(v) for v in row] for row in res['y0']]), radii=dict(rR=res['rR'], rI=res['rI']), move=float(np.max(np.abs(y - xf) / np.abs(xf))), w=[abs(w), abs(sd)])


def wide(r, rad):
    o = r['orders']; prg, out_, k, _ = H.prog(r.get('chart', 'factored_mix1').split('_')[0], r.get('cls', 'mix1'), 'rows'); Ks = H.kits(max(o.values()), int(r['kit']['W'])); iv = lambda v: [int(x) for x in v]  # noqa: E731
    pc, h = iv(r['box']['pc']), iv(r['box']['h']); X, Y = S2.C.newton(Ks, k, 6, o['cdeg'], o['ydeg'], pc, h, [tuple(iv(v)) for v in r['seed']['x0']], [[tuple(iv(v)) for v in w] for w in r['seed']['Y0']], prg, out_)
    rad = [max(1, int(v)) for v in rad]; ok, wr = False, None
    for _ in range(14):
        ok, wr, A, M, _e = CE.checkE(Ks[o['gR']], Ks[o['gM']], Ks[o['cdeg']], Ks[o['ydeg']], k, 6, prg, out_, pc, h, rad[:6], rad[6:], X, Y, detail=True)
        if ok: break
        nd = [A[a] + sum(M[a][b] * rad[b] for b in range(12)) // S2.ONE + 1 for a in range(12)]
        if max(nd[a] / rad[a] for a in range(12)) > 1e7: break
        rad = [max(rad[a], (105 * nd[a]) // 100 + 2) for a in range(12)]
    return dict(ok=bool(ok), wide=rad, worst=str(wr)[:40])


def patient(par, cid, xb, pcs, hs):
    """seeds, centre polynomials and radii of the root next to xb on the box, chart cid; same seeds, Newton steps and checkE as stage2_twin_v3.twin64, but the radii are iterated r <- 1.25 (A + B r) up to 14 times; None when that does not close"""
    ONE = S2.ONE; ch = par.cs.get(cid)[0]; cd, yd, gR, gM = par.cfg; prg, ou, k, _ = H.prog(cid, par.rec['cls'], 'rows'); Yf = np.linalg.inv(G._cmat(ch.fJn(*[v / ONE for v in pcs], *xb), (6, 6))); Ks = H.kits(max(par.cfg), par.KW)
    x0 = [(int(round(z.real * ONE)), int(round(z.imag * ONE))) for z in xb]; y0 = [[(H.rnd20(Yf[i, j].real), H.rnd20(Yf[i, j].imag)) for j in range(6)] for i in range(6)]; X, Y = S2.C.newton(Ks, k, 6, cd, yd, pcs, hs, x0, y0, prg, ou)
    chk = lambda r: CE.checkE(Ks[gR], Ks[gM], Ks[cd], Ks[yd], k, 6, prg, ou, pcs, hs, r[:6], r[6:], X, Y, detail=True)[:4]  # noqa: E731
    img = lambda A, B, r: [A[i] + sum(B[i][j] * r[j] for j in range(12)) // ONE + 1 for i in range(12)]  # noqa: E731
    ok, wr, A, B = chk([1] * 12); rad = [max(1, 3 * a) for a in A]; ok, wr, A, B = chk(rad); n = 0; hist = [wr]
    while not ok and n < 14:
        rad = [max(1, (5 * v) // 4) for v in img(A, B, rad)]; ok, wr, A, B = chk(rad); n += 1; hist.append(wr)
        if not math.isfinite(wr) or wr > 1e6 or (n > 5 and wr > 1.5 * min(hist)): return None
    if not ok: return None
    r2 = [max(1, (5 * a) // 4) for a in A]
    for _ in range(8):
        if any(a > b for a, b in zip(r2, rad)): break
        o2, w2, A2, B2 = chk(r2)
        if o2: rad = r2; break
        r2 = [max(1, (5 * v) // 4) for v in img(A2, B2, r2)]
    return dict(x0=x0, y0=y0, X=X, Ks=Ks, rad=rad, n=n)


def relax(par, path):
    """fresh record of the sub-box in the chart of the parent, patient radii; field nc when the tube is not inside the parent's tube on the sub-box (same test as Parent.node)"""
    sp = S2.subPar(path, par.pc, par.h)
    if sp is None: return None
    pcs, hs = sp; uc = [(pcs[t] - par.pc[t]) / par.h[t] for t in range(3)]; X0 = []
    for z in par.rec['centre'][:6]: X0.append(complex(*[sum(d * uc[0] ** m[0] * uc[1] ** m[1] * uc[2] ** m[2] for d, m in zip(z[i], par.monos)) / S2.ONE for i in (0, 1)]))
    xb = np.array([complex(z) for z in G.refine(par.ch, np.array(X0, dtype=complex), [mp.mpf(v) / S2.ONE for v in pcs])], dtype=complex); q = patient(par, par.cid, xb, pcs, hs)
    if q is None: return None
    rad = q['rad']; Q = CE.xR(par.KR, q['Ks'][par.cfg[0]], q['X']); okc = True
    for j in range(6):
        z = par.PR[j]
        for a, hi in path: z = TV.RT.cres(par.KR, a, hi, z)
        D = T_.csub(par.KR, z, Q[j])
        if not (T_.mag1(par.KR, D[0]) + rad[j] <= par.rRp[j] and T_.mag1(par.KR, D[1]) + rad[6 + j] <= par.rIp[j]): okc = False; break
    return dict(box=dict(pc=pcs, h=hs), seed=dict(x0=[list(v) for v in q['x0']], Y0=[[list(v) for v in row] for row in q['y0']]), radii=dict(rR=rad[:6], rI=rad[6:]), relaxed=q['n'], **({} if okc else dict(nc=True)))


last, par = None, None
for ln in sys.stdin:
    q = json.loads(ln); r = q['rec']; k = (r['id'], r.get('part'), str(r['box']['pc']), str(r['box']['h'])); ans = []
    if q.get('op') == 'wide':
        try: ans = wide(r, q['wide'])
        except Exception as ex: ans = dict(ok=False, error=repr(ex)[:300])  # noqa: BLE001
        out.write(json.dumps(ans) + '\n'); out.flush(); continue
    try:
        if k != last:
            if 'centre' not in r: r['centre'] = centre(r)
            par, last = TV.Parent(r), k
    except Exception as ex:  # noqa: BLE001
        last = None; out.write(json.dumps(dict(error=repr(ex)[:300])) + '\n'); out.flush(); continue
    if q.get('op') == 'fac':
        try: ans = to_fac(par, q['path'])
        except Exception as ex: ans = dict(fail=repr(ex)[:300])  # noqa: BLE001
        out.write(json.dumps(ans) + '\n'); out.flush(); continue
    for p in q['paths']:
        try:
            nd = par.node([(int(a), bool(u)) for a, u in p]); x = nd.get('record')
            ok = x and nd.get('twin_ok') is True
            if not ok and nd.get('parB') and float(nd.get('worst') or 0) >= 8 and q.get('relax', 1):
                y = relax(par, [(int(a), bool(u)) for a, u in p]); ans.append(None if y is None or (y.get('nc') and not q.get('nc')) else y); continue
            ans.append(None if not ok or (nd.get('contB') is not True and not q.get('nc')) else dict(box=x['box'], seed=x['seed'], radii=x['radii'], **({} if nd.get('contB') is True else dict(nc=True))))
        except Exception:  # noqa: BLE001
            ans.append(None)
    out.write(json.dumps(ans) + '\n'); out.flush()
