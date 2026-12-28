import json
import multiprocessing as mp
import os
import sys
import time
_a = list(sys.argv)
sys.argv = [sys.argv[0], 'x', 'x', 'x', '0', '0', '0', '0']
sys.path.insert(0, '@ROOT@/p09/py')
import ds_pole_sup_v1 as SU
import ds_thin_search_v3 as ST
sys.argv = _a
PCMIN = int(os.environ.get("PP_PCMIN", "0"))
F2, PP, G, PC, T, C, E, IT = SU.F2, SU.PP, SU.G, SU.PC, SU.T, SU.C, SU.E, SU.IT
np, Q, PF, KI, I3, W4, G5, RT = PP.np, PP.Q, PP.PF, PP.KI, PP.I3, PP.W4, PP.G5, PP.RT
Z = 2. ** 64


FLOOR = int(os.environ.get("PP_FLOOR", "8"))


def radii_low(Ks, o, pc, h, x0, y0, prR, ouR):
    X, Y = C.newton(Ks, 3, 6, o["cdeg"], o["ydeg"], pc, h, x0, y0, prR, ouR)
    KR, KM, KC, KY = Ks[o["gR"]], Ks[o["gM"]], Ks[o["cdeg"]], Ks[o["ydeg"]]
    rad, ok, A, it = [1 << FLOOR] * 12, False, None, 0
    for it in range(20):
        ok, _w, A, M, _e = E.checkE(KR, KM, KC, KY, 3, 6, prR, ouR, pc, h, rad[:6], rad[6:], X, Y, detail=True)
        if ok:
            break
        need = [A[a] + sum(M[a][b] * rad[b] for b in range(12)) // 2 ** KR.S for a in range(12)]
        rad = [max(rad[a], int(1.05 * need[a]) + 2) for a in range(12)]
    return ok, rad, A, it


def try_deg(P, path, cd, gR=12):
    b = PP.sub_box(P['pc3'], P['h3'], path)
    if b is None:
        return None, 'odd', None
    pcs, hs = b
    u, par = PP.centre_of(path), [v / Z for v in b[0]]
    z = [sum(complex(a[t], c[t]) / Z * u[0] ** t[0] * u[1] ** t[1] * u[2] ** t[2] for t in a) for a, c in P['D']]
    a2, d25, d35, d12, d13, d23 = PF.plain(par[0], par[1], par[2], P['te'], P['sg'], z)
    x = np.array([a2, d25, d35, d12 / d25, d13 / d35, d23 / (d25 * d35)])
    for _ in range(8):
        f, J = Q.fval(par + list(x), PP.prR, PP.ouR)
        x = x - np.linalg.solve(J, f)
    f, J = Q.fval(par + list(x), PP.prR, PP.ouR)
    Yi = np.linalg.inv(J)
    x0 = [(int(round(v.real * Z)), int(round(v.imag * Z))) for v in x]
    y0 = [[(int(round(v.real * Z)), int(round(v.imag * Z))) for v in w] for w in Yi]
    Ks = P['Ks']
    KR, KM, KC, KY, KI_ = Ks[gR], Ks[7], Ks[cd], Ks[4], Ks[12]
    X, Y = C.newton(Ks, 3, 6, cd, 4, pcs, hs, x0, y0, PP.prR, PP.ouR)
    ch = [0., 0., 0.]
    for j in range(6):
        dr, di = T.digits(KC, X[j][0]), T.digits(KC, X[j][1])
        c0 = abs(complex(dr[(0, 0, 0)], di[(0, 0, 0)])) or 1.
        for a in range(3):
            e = tuple(1 if k == a else 0 for k in range(3))
            ch[a] = max(ch[a], abs(complex(dr[e], di[e])) / c0)
    O = dict(cdeg=cd, ydeg=4, gR=gR, gM=7)
    try:
        ok, rad, _A, _it = radii_low(Ks, O, pcs, hs, x0, y0, PP.prR, PP.ouR)
    except (OverflowError, ZeroDivisionError, ValueError) as ex:
        return None, 'tight ' + type(ex).__name__, ch
    if not ok:
        return None, 'tight', ch
    env = list(P['envP'])
    for a, hi in path:
        env = RT.envRestr(KI_, a, hi, env)
    xF = E.xR(KR, KC, X)
    env = list(env) + [T.ccast(KR, KI_, xF[j]) for j in range(6)]
    regs, flag = KI.kvalues(KI_, env, I3.PROG3)
    if not flag:
        return None, 'flag', ch
    d = W4.leaf_bounds(KI_, regs, env)
    if d is None:
        return None, 'bounds', ch
    wide, ok = [max(rad[a], int(1.25 * d[a % 6]) + 2) for a in range(12)], False
    try:
        for _it in range(12):
            ok, worst, A, M, _e = E.checkE(KR, KM, KC, KY, 3, 6, IT.PRF, IT.OUF, pcs, hs, wide[:6], wide[6:], X, Y, detail=True)
            if ok:
                break
            nd = [A[a] + sum(M[a][b_] * wide[b_] for b_ in range(12)) // 2 ** KR.S for a in range(12)]
            if max(nd[a] / wide[a] for a in range(12)) > 50:
                break
            wide = [max(wide[a], int(1.05 * nd[a]) + 2) for a in range(12)]
    except (OverflowError, ZeroDivisionError) as ex:
        return None, 'wide ' + type(ex).__name__, ch
    if not ok:
        return None, 'wide', ch
    try:
        iw = G5.witnesses(KI_, regs, env, wide[:6], wide[6:])
    except ValueError as ex:
        return None, 'iw ' + str(ex)[:20], ch
    return dict(path=[[a, int(bool(hi))] for a, hi in path], box=dict(pc=pcs, h=hs), seed=dict(x0=[list(v) for v in x0], Y0=[[list(v) for v in w] for w in y0]),
                radii=dict(rR=rad[:6], rI=rad[6:]), radii_wide=dict(rR=wide[:6], rI=wide[6:]), iw=[int(v) for v in iw], orders=O, kit=dict(S=64, W=192)), 'ok', ch


def root_env_deg(c, Ks, cd, gR=12, km=7):
    pc, h = [int(v) for v in c['pc']], [int(v) for v in c['h']]
    x0, y0 = [tuple(int(u) for u in v) for v in c['x0']], [[tuple(int(u) for u in w) for w in row] for row in c['y0']]
    rR, rI = [int(v) for v in c['rR']], [int(v) for v in c['rI']]
    rprog, rout = G.X5.rows('factored')
    X, _ = G.C.newton(Ks, 3, 6, cd, 4, pc, h, x0, y0, rprog, rout)
    KM = Ks[km]
    env = G.E.envMof(Ks[gR], KM, 6, pc, h, rR, rI, G.E.xR(Ks[gR], Ks[cd], X))
    return KM, G.C.rops(KM), [G.C.getD(env, i, G.T.czero) for i in range(9)]


def pair(KM, env, path, sgn):
    K7 = G.kits(64, 192)[7]
    e7 = env if KM.L.D == 7 else [T.ccast(KM, K7, z) for z in env]
    return ST.tryk("pc", K7, None, e7, path, sgn, {})


def mix(KM, O, env, sgn, order, st, end, path=(), tx0=None):
    st["n"] += 1
    if st["n"] > F2.NODES or time.time() > end:
        raise F2.Stop("budget")
    p = [list(x) for x in path]
    tx = G.try_m(KM, O, env, p, sgn) if tx0 is None else tx0
    if tx:
        st["m"] += 1
        return ".leaf", [tx]
    if len(path) >= PCMIN:
        tx = pair(KM, env, path, sgn)
        if tx:
            st["pc"] += 1
            return ".leaf", [tx]
    if len(path) >= F2.MD3:
        raise F2.Stop("depth")
    best = None
    for k in range(3):
        ax = order[(len(path) + k) % 3]
        hv = F2.halves(KM, env, ax)
        t = [G.try_m(KM, O, e, p + [[ax, h]], sgn) or "" for e, h in zip(hv, (False, True))]
        c = sum(1 for x in t if x)
        if best is None or c > best[0]:
            best = (c, ax, hv, t)
        if c == 2:
            break
    _c, ax, hv, t = best
    r = [mix(KM, O, hv[i], sgn, order, st, end, path + ((ax, bool(i)),), t[i]) for i in (0, 1)]
    return "(.node %d %s %s)" % (ax, r[0][0], r[1][0]), r[0][1] + r[1][1]


def mtree(KM, O, env, sgn, order, st, end, path=(), tx0=None):
    st["n"] += 1
    if st["n"] > F2.NODES or time.time() > end:
        raise F2.Stop("budget")
    p = [list(x) for x in path]
    tx = G.try_m(KM, O, env, p, sgn) if tx0 is None else tx0
    if tx:
        st["m"] += 1
        return ".leaf", [tx]
    if len(path) >= F2.MD3:
        raise F2.Stop("depth")
    best = None
    for k in range(3):
        ax = order[(len(path) + k) % 3]
        hv = F2.halves(KM, env, ax)
        t = [G.try_m(KM, O, e, p + [[ax, h]], sgn) or "" for e, h in zip(hv, (False, True))]
        c = sum(1 for x in t if x)
        if best is None or c > best[0]:
            best = (c, ax, hv, t)
        if c == 2:
            break
    _c, ax, hv, t = best
    r = [mtree(KM, O, hv[i], sgn, order, st, end, path + ((ax, bool(i)),), t[i]) for i in (0, 1)]
    return "(.node %d %s %s)" % (ax, r[0][0], r[1][0]), r[0][1] + r[1][1]


def rrel(r):
    return max(max(int(a), int(b)) / abs(complex(int(c[0]), int(c[1]))) for a, b, c in zip(r['radii']['rR'], r['radii']['rI'], r['seed']['x0']))


def one(t):
    path, (cd, gR, km), secs = t
    t0 = time.time()
    r, w, ch = try_deg(P0, path, cd, gR)
    t1 = time.time() - t0
    s = 'P %s depth %d cdeg %d gR %d gM %d' % ('.'.join('%d%s' % (a, '-+'[h]) for a, h in path), len(path), cd, gR, km)
    if r is None:
        return '%s NO RECORD %s secs %.1f' % (s, w, t1)
    order = sorted(range(3), key=lambda q: -ch[q])
    KM, O, env = root_env_deg(PC.rec_of(r), P0["Ks"], cd, gR, km)
    out = []
    for lf in 'BA':
        st = dict(n=0, m=0, pc=0, top=True)
        t2 = time.time()
        try:
            mix(KM, O, env, 1 if lf == 'A' else -1, order, st, t2 + secs)
            q = 'closed'
        except F2.Stop as ex:
            q = str(ex)
        out.append('%s %s m %d pc %d nodes %d secs %.0f' % (lf, q, st['m'], st['pc'], st['n'], time.time() - t2))
    return '%s rrel %.1e wide/tight %.1f record secs %.1f | %s' % (s, rrel(r), max(a / b for a, b in zip(r['radii_wide']['rR'] + r['radii_wide']['rI'], r['radii']['rR'] + r['radii']['rI'])), t1, ' | '.join(out))


if __name__ == '__main__':
    P0 = SU.root(json.loads(open(_a[1]).read().split('\n')[int(_a[2])]))
    T.WEIGHTS.update({14: (287, 331), 16: (376, 426)})
    P0["Ks"] = [T.mk_kit(g, 64, 192) if g in T.WEIGHTS else None for g in range(17)]
    paths = [tuple((a, b) for a, b in q) for q in json.load(open(_a[3]))]
    tasks = [(q, tuple(int(x) for x in c.split(".")), float(_a[6])) for q in paths for c in _a[4].split(",")]
    ctx, n = mp.get_context("fork"), int(_a[5])
    todo, res = ctx.SimpleQueue(), ctx.SimpleQueue()

    def work():
        while True:
            t = todo.get()
            if t is None:
                return
            try:
                res.put(one(t))
            except Exception as ex:
                res.put("ERROR %s %s %s" % (type(ex).__name__, ex, t[1]))
    W = [ctx.Process(target=work, daemon=True) for _ in range(n)]
    for w in W:
        w.start()
    for t in tasks + [None] * n:
        todo.put(t)
    for _ in tasks:
        print(res.get(), flush=True)
