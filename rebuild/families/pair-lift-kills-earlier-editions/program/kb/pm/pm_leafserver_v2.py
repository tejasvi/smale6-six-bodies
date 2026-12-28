#!/usr/bin/env python3
""
import sys, os, json, ast, time
sys.set_int_max_str_digits(0)
_out = os.fdopen(os.dup(1), 'w')
os.dup2(2, 1)
AR = sys.argv[:]
sys.argv = ['x']
sys.path.insert(0, '@KIT@/kb/src/s02/py')
import hugeleaf_v7 as HL  # noqa: E402
sys.path.insert(0, '@KIT@/kb/src/s28/tools')
_stdin = sys.stdin
sys.stdin = open(os.devnull)
import lk_recserver_v6 as RS  # noqa: E402  (its own request loop ends at once on /dev/null)
sys.stdin = _stdin
os.dup2(2, 1)
sys.argv = AR
D, T, G, SZ, GR = HL.D, HL.T, HL.G, HL.SZ, HL.GR
MT = sys.modules['mixtm4_twin_v1']
PK, PL, PM = MT.PK, MT.PL, MT.PM
np, mp = RS.np, RS.mp
CFG = (8, 4, 12, 7)
import dz_x23_v1 as X23  # noqa: E402  (twin of CFX23.x23 / x23OK)
CS = RS.G.ChartSet('mix1')
CH = CS.get('factored')[0]


def kit(k):
    ol = k[2] if isinstance(k[2], int) else ast.literal_eval(k[2])
    return PK(PL(*k[0]), k[1], ol)


def models(e):
    return [tuple(PM(*q) for q in z) for z in e]


def _box(K, e9):
    pc, h = [], []
    for i in range(3):
        v = (D.M125 @ D.poly(e9[i])[0]).real
        lo, hi = float(v.min()), float(v.max())
        pc.append((lo + hi) / 2)
        h.append(max((hi - lo) / 2, 1e-300))
    return pc, h


def _e_leaf(b):
    Z = D.Z
    o, oc = Z.P4, Z._pc
    Z.P4, Z._pc = HL.NPROG
    try:
        return HL.FB_.base(HL.EL, b)
    finally:
        Z.P4, Z._pc = o, oc


def leafD(KM, OM, env9, lift, W=160, swap=False):
    """my leaf on nine given models of the kit KM (OM not used): ('a' | 'dz' | 'e', text) or (None, why)"""
    sgn = 1 if lift == 'A' else -1
    D.setw(int(W))
    K, O = D.K, D.O
    e9 = [T.ccast(KM, K, z) for z in env9]
    if swap:
        e9 = X23.x23(K, O, e9)
        if e9 is None:
            return None, 'x23'
    b = D.Box.__new__(D.Box)
    b.__dict__.update(lim=99, md=(1, 1), path=[], kind=None, why='', ax=None, sgn=sgn, up=0, sc=0., e14=None, share=None, rel=[], rec=None, bx=_box(K, e9))
    b.e9 = e9
    mt = G.try_m(K, O, e9, [], sgn)
    if mt:
        return 'a', '.a (%s)' % mt
    rg = SZ.regs(K, O, e9)
    if rg is None:
        return None, 'registers'
    b.e14 = e9 + rg[0]
    b.rtx = rg[1]
    b.core(D.JS, False)

    def again(md):
        b.kind = None
        b.why = ''
        b.sc = 0.
        [b.__dict__.pop(q, None) for q in ('fs', 'l1', 'tl', 'wd')]
        b.core(D.JS, True)
    b.more(again)
    if b.kind == 'z':
        return 'dz', b.tx
    if b.kind == 'm':
        return 'a', b.tx
    if HL.NEW and b.e14 is not None:
        e = _e_leaf(b)
        if e.kind:
            return 'e', e.tx
        return None, (b.why or '?').split(' ')[0] + '/' + (e.why or '?').split(' ')[0]
    return None, b.why


def near5(KM, env9):
    """the order to try first: True = exchanged, when body 3 is the one near body 5 (|d35| < |d25|, registers 5 and 4)"""
    c = centres(KM, env9)
    return abs(c[2]) < abs(c[1])


def leaf_both(KM, env9, lift, W, order):
    """order "2" plain, "3" exchanged, "both" the better one first; (kind, text, exchanged?)"""
    s = near5(KM, env9)
    whys = []
    for sw in ([False] if order == '2' else [True] if order == '3' else [s, not s]):
        k, tx = leafD(KM, None, env9, lift, W, sw)
        if k:
            return k, tx, sw
        whys.append(('x:' if sw else 'p:') + str(tx))
    return None, ' '.join(whys), None


def coeffs(KM, x):
    d = MT.digits(KM, x)
    ms = [tuple(m) for m in MT.monos(KM.L.D)]
    return ([int(v) for v in d] if isinstance(d, (list, tuple)) else [int(d.get(m, 0)) for m in ms]), ms


def box_of(KM, env):
    """pc, h (integers, scale 2^64) of the node box: registers 0, 1, 2 are pc + h u_i (error at most 2^20)"""
    pcs, hs = [], []
    for i in range(3):
        c, ms = coeffs(KM, env[i][0])
        e = [0, 0, 0]
        e[i] = 1
        pcs.append(c[ms.index((0, 0, 0))])
        hs.append(c[ms.index(tuple(e))])
        if any(v for v, m in zip(c, ms) if m not in ((0, 0, 0), tuple(e))) or env[i][0].e > 2 ** 20 or any(coeffs(KM, env[i][1])[0]):
            raise ValueError('register %d is not pc + h u' % i)
    return pcs, hs


def centres(KM, env):
    out = []
    for z in env[3:9]:
        a, ms = coeffs(KM, z[0])
        b, _ = coeffs(KM, z[1])
        k = ms.index((0, 0, 0))
        out.append(complex(a[k] / 2.0 ** KM.S, b[k] / 2.0 ** KM.S))
    return out


def fresh_rec(KM, env9, W):
    pcs, hs = box_of(KM, env9)
    X0 = centres(KM, env9)
    pm = [mp.mpf(v) / RS.S2.ONE for v in pcs]
    xb = np.array([complex(z) for z in RS.G.refine(CH, np.array(X0, dtype=complex), pm)], dtype=complex)
    res = RS.S2.twin64(CS, 'factored', 'mix1', xb, pcs, hs, CFG, int(W))
    rec = None
    if res.get('ok'):
        rec = dict(box=dict(pc=[int(v) for v in pcs], h=[int(v) for v in hs]), seed=dict(x0=[[int(u) for u in v] for v in res['x0']], Y0=[[[int(u) for u in v] for v in row] for row in res['y0']]),
                   radii=dict(rR=[int(v) for v in res['rR']], rI=[int(v) for v in res['rI']]))
    return rec, xb, X0, ('' if rec else 'twin %s' % res.get('worst'))


def leaf_on_rec(rec, lift, W, dm):
    sgn = 1 if lift == 'A' else -1
    D.setw(int(W))
    R = GR.Rec.__new__(GR.Rec)
    R.p = []
    R.ok = True
    R.n = 0
    R.c = dict(pc=rec['box']['pc'], h=rec['box']['h'], x0=rec['seed']['x0'], y0=rec['seed']['Y0'], rR=rec['radii']['rR'], rI=rec['radii']['rI'])
    R.KM, _, R.env = G.root_env(R.c, D.KS)
    b = R.box([], sgn)
    if b.kind:
        return dict(kind={'m': 'a', 'z': 'dz'}[b.kind], text=b.tx, n=1)
    why = b.why
    if HL.NEW and b.e14 is not None:
        e = _e_leaf(b)
        if e.kind:
            return dict(kind='e', text=e.tx, n=1)
        why = (why or '?').split(' ')[0] + '/' + (e.why or '?').split(' ')[0]
    if dm > 0:
        L = R.close([], sgn, dm)
        if L:
            return dict(kind='tree:' + ''.join(sorted(q.kind for q in L)), n=len(L), texts=[dict(rel=q.rel, kind={'m': 'a', 'z': 'dz'}.get(q.kind, q.kind), tx=q.tx) for q in L])
    return dict(kind=None, why=why, n=0)


def serve(q):
    op = q.get('op')
    if op == 'leaf':
        k, tx, sw = leaf_both(kit(q['K']), models(q['env9']), q['lift'], q.get('W', 160), str(q.get('order', '2')))
        return dict(kind=k, text=tx if k else None, why=None if k else tx, swap=sw)
    if op == 'fresh':
        KM = kit(q['K'])
        env = models(q['env9'])
        rec, xb, X0, why = fresh_rec(KM, env, q.get('W', 160))
        a = dict(rec=rec, why=why)
        rel = lambda x, y: float(max(abs(x[i] - y[i]) / (abs(y[i]) + 1e-300) for i in range(6)))  # noqa: E731
        a['move'] = float('%.3g' % rel(xb, X0))
        if q.get('other'):
            Xo = centres(KM, models(q['other']))
            a['sep'] = float('%.3g' % rel(X0, Xo))
            a['same'] = bool(rel(xb, X0) < rel(xb, Xo))
        if rec is not None:
            a.update(leaf_on_rec(rec, q['lift'], q.get('W', 160), int(q.get('dm', 2))))
        return a
    return dict(error='unknown op %r' % op)


if __name__ == '__main__':
    for ln in sys.stdin:
        if not ln.strip():
            continue
        t0 = time.time()
        try:
            q = json.loads(ln)
            if q.get('op') == 'quit':
                break
            a = serve(q)
        except Exception as ex:  # noqa: BLE001
            a = dict(error='%s %s' % (type(ex).__name__, str(ex)[:300]))
        a['secs'] = round(time.time() - t0, 2)
        _out.write(json.dumps(a) + '\n')
        _out.flush()
