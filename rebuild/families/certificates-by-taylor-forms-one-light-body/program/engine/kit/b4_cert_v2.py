#!/usr/bin/env python3

import sys, json, math, cmath, itertools, importlib.util, os
import numpy as np
import mpmath as mp

HERE = __import__('os').path.dirname(__import__('os').path.abspath(__file__))
spec = importlib.util.spec_from_file_location('gk', HERE + '/gk_aa_v1_copy.py')
gk = importlib.util.module_from_spec(spec)
spec.loader.exec_module(gk)
SC = gk.SC
HALF = SC // 2
mp.mp.dps = 60
S3C = int(mp.nint(mp.sqrt(3) * SC))
S3H = 1

def cst(a, b): return ('cst', a, b)
def var(i): return ('var', i)
def add(a, b): return ('add', a, b)
def sub(a, b): return ('sub', a, b)
def mul(a, b): return ('mul', a, b)
def conj(a): return ('conj', a)

cOne = cst(SC, 0)
cOm = add(cst(-HALF, 0), mul(cst(0, HALF), var(3)))
cOm2 = add(cst(-HALF, 0), mul(cst(0, -HALF), var(3)))

def yv(j): return var(4 + j)
def mv(t): return var(t)

def sysF(A, B):
    return [sub(mul(yv(0), yv(0)), add(add(mul(mv(0), yv(1)), mul(mv(1), yv(2))), mul(mv(2), yv(3)))),
            sub(mul(yv(1), yv(1)), add(add(yv(0), mul(mv(1), yv(2))), mul(mul(A, mv(2)), yv(3)))),
            sub(mul(yv(2), yv(2)), add(add(yv(0), mul(mv(0), yv(1))), mul(mul(B, mv(2)), yv(3)))),
            sub(mul(yv(3), yv(3)), add(add(yv(0), mul(mul(A, mv(0)), yv(1))), mul(mul(B, mv(1)), yv(2))))]

def cube(e): return mul(e, mul(e, e))

gCE = add(add(add(cube(yv(0)), mul(mv(0), cube(yv(1)))), mul(mv(1), cube(yv(2)))), mul(mv(2), cube(yv(3))))

def nsq(j): return mul(yv(j), conj(yv(j)))
def regCE(i, j): return sub(cube(nsq(j)), mul(cst(256 * SC, 0), cube(nsq(i))))

CLASSES = {
    '11': (cOne, cOne, 'cOne', 'cOne', '1', '1', False),
    '1w': (cOne, cOm, 'cOne', 'cOm', '1', 'om', False),
    'w1': (cOm, cOne, 'cOm', 'cOne', 'om', '1', False),
    'ww': (cOm, cOm, 'cOm', 'cOm', 'om', 'om', False),
    'ww2': (cOm, cOm2, 'cOm', 'cOm2', 'om', 'om ^ 2', True),
}

def coef_values(name, s):
    w = mp.mpc(-0.5, s / 2)
    w2 = mp.mpc(-0.5, -s / 2)
    return {'11': (1, 1), '1w': (1, w), 'w1': (w, 1), 'ww': (w, w), 'ww2': (w, w2)}[name]

def amat(m, a, b):

    z = {(0, 1): 1, (0, 2): 1, (0, 3): 1, (1, 2): 1, (1, 3): a, (2, 3): b}
    mh = [mp.mpf(1), m[0], m[1], m[2]]
    A = mp.matrix(4, 4)
    for i in range(4):
        for j in range(4):
            if i != j:
                A[i, j] = z[(min(i, j), max(i, j))] * mh[j]
    return A

def track(A, start, gam):
    x = np.array(start, dtype=complex)
    t, dt = 0.0, 0.02
    while t < 1.0:
        t1 = min(1.0, t + dt)
        Hx = lambda x, t: (1 - t) * gam * np.diag(2 * x) + t * (np.diag(2 * x) - A)
        Ht = lambda x, t: -gam * (x * x - 1) + (x * x - A @ x)
        H = lambda x, t: (1 - t) * gam * (x * x - 1) + t * (x * x - A @ x)
        try:
            dx = np.linalg.solve(Hx(x, t), -Ht(x, t))
        except np.linalg.LinAlgError:
            return None
        xp = x + dx * (t1 - t)
        ok = False
        for it in range(10):
            try:
                st = np.linalg.solve(Hx(xp, t1), -H(xp, t1))
            except np.linalg.LinAlgError:
                break
            xp = xp + st
            if np.max(np.abs(st)) < 1e-13 * (1 + np.max(np.abs(xp))):
                ok = True
                break
        if ok and np.max(np.abs(xp - x)) < 0.25 * (1 + np.max(np.abs(x))):
            x, t = xp, t1
            dt = min(0.05, dt * 1.6)
        else:
            dt *= 0.5
            if dt < 1e-12:
                return None
    return x

def newton_mp(Am, y0, iters=80):
    y = mp.matrix([mp.mpc(c) for c in y0])
    for it in range(iters):
        F = mp.matrix(4, 1)
        J = mp.matrix(4, 4)
        Ay = Am * y
        for i in range(4):
            F[i] = y[i] ** 2 - Ay[i]
            for j in range(4):
                J[i, j] = (2 * y[i] if i == j else 0) - Am[i, j]
        st = mp.lu_solve(J, -F)
        y = y + st
        if mp.norm(st) < mp.mpf(10) ** (-50) * (1 + mp.norm(y)):
            break
    return y

def solve_all(m, a, b, want):
    Am = amat(m, a, b)
    A = np.array([[complex(Am[i, j]) for j in range(4)] for i in range(4)])
    sols = []
    for gam in (complex(0.8, 0.6), complex(-0.3, 0.95), complex(0.6, -0.8), complex(0.28, 0.96), complex(-0.96, -0.28)):
        for s in itertools.product([1, -1], repeat=4):
            x = track(A, s, gam)
            if x is None or np.max(np.abs(x)) < 1e-9 * (1 + np.max(np.abs(A))):
                continue
            y = newton_mp(Am, x)
            if mp.norm(y) < mp.mpf(10) ** (-30):
                continue
            if all(mp.norm(y - z) > mp.mpf(10) ** (-20) * (1 + mp.norm(y)) for z in sols):
                sols.append(y)
        if len(sols) >= want:
            break
    return Am, sols

def realify(Jc):
    n = Jc.rows
    M = mp.matrix(2 * n, 2 * n)
    for i in range(n):
        for j in range(n):
            M[i, j] = mp.re(Jc[i, j])
            M[i, n + j] = -mp.im(Jc[i, j])
            M[n + i, j] = mp.im(Jc[i, j])
            M[n + i, n + j] = mp.re(Jc[i, j])
    return M

def sepA(a, b, h):
    d = gk.asub(a, b)
    return gk.arad(d, h) < abs(a[0] - b[0])

def form(D, j, im):
    n, k = D['n'], D['k']
    if not im:
        return (D['cR'][j], list(D['V'][j][:k]), D['rR'][j])
    return (D['cI'][j], list(D['V'][n + j][:k]), D['rI'][j])

def disjA(D, E):
    h = D['h']
    return any(sepA(form(D, j, im), form(E, j, im), h) for j in range(4) for im in (False, True))

def nzA(D, j):
    h = D['h']
    z = (0, [0] * D['k'], 0)
    return sepA(form(D, j, False), z, h) or sepA(form(D, j, True), z, h)

def lean_li(xs):
    return '[' + ', '.join('(%d)' % x for x in xs) + ']'

def lean_lli(rows):
    return '[' + ', '.join(lean_li(r) for r in rows) + ']'

def build_class(cname, pc, h, verbose=True):
    A_ce, B_ce, lA, lB, la, lb, singular = CLASSES[cname]
    F = sysF(A_ce, B_ce)
    m = [mp.mpf(pc[t]) / SC for t in range(3)]
    s = mp.mpf(pc[3]) / SC
    a, b = coef_values(cname, s)
    want = 14 if singular else 15
    Am, sols = solve_all(m, a, b, want)
    info = {'class': cname, 'nsol': len(sols), 'want': want, 'recs': [], 'ok': True, 'msg': []}
    if len(sols) != want:
        info['ok'] = False
        info['msg'].append('found %d nonzero solutions, want %d' % (len(sols), want))
    slopes = [[gk.slope3(F[i], 4 + j, 8) for j in range(4)] for i in range(4)]
    Ds = []
    mh = [mp.mpf(1)] + m
    for y in sols:
        J = mp.matrix(4, 4)
        for i in range(4):
            for j in range(4):
                J[i, j] = (2 * y[i] if i == j else 0) - Am[i, j]

        dA = mp.mpc(0, 0.5) if cname in ('w1', 'ww', 'ww2') else 0
        dB = {'11': 0, '1w': mp.mpc(0, 0.5), 'w1': 0, 'ww': mp.mpc(0, 0.5), 'ww2': mp.mpc(0, -0.5)}[cname]
        Fp = mp.matrix(4, 4)
        Fp[0, 0], Fp[0, 1], Fp[0, 2] = -y[1], -y[2], -y[3]
        Fp[1, 1], Fp[1, 2], Fp[1, 3] = -y[2], -a * y[3], -dA * m[2] * y[3]
        Fp[2, 0], Fp[2, 2], Fp[2, 3] = -y[1], -b * y[3], -dB * m[2] * y[3]
        Fp[3, 0], Fp[3, 1], Fp[3, 3] = -a * y[1], -b * y[2], -(dA * m[0] * y[1] + dB * m[1] * y[2])
        Ji = mp.inverse(J)
        dy = -(Ji * Fp)
        V = [[int(mp.nint(SC * mp.re(dy[j, t]))) for t in range(4)] for j in range(4)] + \
            [[int(mp.nint(SC * mp.im(dy[j, t]))) for t in range(4)] for j in range(4)]
        Mi = mp.inverse(realify(J))
        Y = [[int(mp.nint(SC * Mi[a_, c_])) for c_ in range(8)] for a_ in range(8)]
        D = {'k': 4, 'n': 4, 'F': F, 'pc': list(pc), 'h': list(h),
             'cR': [int(mp.nint(SC * mp.re(y[j]))) for j in range(4)],
             'cI': [int(mp.nint(SC * mp.im(y[j]))) for j in range(4)],
             'V': V, 'rR': [1] * 4, 'rI': [1] * 4, 'Y': Y}
        okt, worst, r = gk.tune(D, slopes=slopes)
        D['rR'], D['rI'] = r[:4], r[4:]
        okk, wk, _ = gk.kcheckA(D, slopes=slopes)
        Z = gk.zinv(D)
        okz, wz = gk.zinvOK(D, Z)
        ay = [abs(complex(y[j])) for j in range(4)]
        jn = max(range(4), key=lambda j: ay[j])
        oknz = nzA(D, jn)
        g = y[0] ** 3 + m[0] * y[1] ** 3 + m[1] * y[2] ** 3 + m[2] * y[3] ** 3
        gnorm = sum(mh[j] * abs(y[j]) ** 3 for j in range(4))
        gn = float(abs(g) / gnorm)
        e3 = [x ** 3 for x in ay]
        emin = min(e3) / max(e3)
        imin = min(range(4), key=lambda j: ay[j])
        imax = max(range(4), key=lambda j: ay[j])
        kill = None
        kmargin = None
        tries = []
        tries.append(('g',))
        tries.append(('r', imin, imax))
        for tk in tries:
            if tk[0] == 'r':
                okp, mg = gk.posA(D, regCE(tk[1], tk[2]))
                if okp:
                    kill, kmargin = ('r', tk[1], tk[2]), mg
                    break
            else:
                if abs(g) == 0:
                    continue
                c = mp.conj(g) / abs(g)
                cr, ci = int(mp.nint(SC * mp.re(c))), int(mp.nint(SC * mp.im(c)))
                okp, mg = gk.posA(D, mul(cst(cr, ci), gCE))
                if okp:
                    kill, kmargin = ('g', cr, ci), mg
                    break
        realsol = all(abs(complex(y[j]).imag) < 1e-30 for j in range(4))
        rec = {'y': [[float(mp.re(y[j])), float(mp.im(y[j]))] for j in range(4)], 'gn': gn,
               'garg': float(mp.arg(g)) if abs(g) > 0 else 0.0, 'emin': emin, 'real': realsol,
               'tune_ok': okt, 'kcheckA': okk, 'kworst': wk, 'zinvOK': okz, 'nzA': oknz, 'jn': jn,
               'kill': kill, 'kmargin': kmargin, 'rmax': max(r)}
        if not (okk and okz and oknz and kill is not None):
            info['ok'] = False
            info['msg'].append('record fails: %s' % json.dumps({k_: rec[k_] for k_ in ('kcheckA', 'zinvOK', 'nzA', 'kill', 'emin', 'gn')}))
        D['Z'] = Z
        D['jn'] = jn
        D['kill'] = kill
        info['recs'].append(rec)
        Ds.append(D)

    nd = 0
    for i1 in range(len(Ds)):
        for i2 in range(i1 + 1, len(Ds)):
            if not disjA(Ds[i1], Ds[i2]):
                nd += 1
                info['ok'] = False
                info['msg'].append('disjA fails %d %d' % (i1, i2))
    info['disj_fail'] = nd
    return info, Ds

def lean_class(modname, cname, pc, h, Ds):
    A_ce, B_ce, lA, lB, la, lb, singular = CLASSES[cname]
    L = []
    L.append('import P1CN.B4.Cert')
    L.append('')
    L.append('set_option autoImplicit false')
    L.append('set_option maxRecDepth 100000')
    L.append('')
    L.append('/-! # %s (b4_cert_v1): census certificate, class %s, mass box pc = %s, h = %s (scale 2^80). -/' %
             (modname, cname, pc[:3], h[:3]))
    L.append('')
    L.append('namespace %s' % modname)
    L.append('')
    L.append('open P1CN.B4 P1CN.B4.Cert HA1.GK')
    L.append('')
    L.append('def pc : List Int := %s' % lean_li(pc))
    L.append('def h : List Int := %s' % lean_li(h))
    L.append('')
    L.append('def recs : List Rec := [')
    items = []
    for D in Ds:
        kill = D['kill']
        ks = '.g (%d) (%d)' % (kill[1], kill[2]) if kill[0] == 'g' else '.r %d %d' % (kill[1], kill[2])
        items.append('  { cR := %s, cI := %s,\n    V := %s,\n    rR := %s, rI := %s,\n    Y := %s,\n    Z := %s,\n    jn := %d, kill := %s }' %
                     (lean_li(D['cR']), lean_li(D['cI']), lean_lli([row[:4] for row in D['V']]), lean_li(D['rR']),
                      lean_li(D['rI']), lean_lli(D['Y']), lean_lli(D['Z']), D['jn'], ks))
    L.append(',\n'.join(items))
    L.append('  ]')
    L.append('')
    L.append('theorem ok : certOK %s %s pc h recs = true := by decide +kernel' % (lA, lB))
    L.append('')
    L.append('end %s' % modname)
    L.append('')
    L.append('#print axioms %s.ok' % modname)
    return '\n'.join(L) + '\n'

def main():
    name = sys.argv[1]
    p = [int(x) for x in sys.argv[2:5]]
    hh = [int(x) for x in sys.argv[5:8]]
    outdir = sys.argv[8]
    cls = sys.argv[9].split(',') if len(sys.argv) > 9 else list(CLASSES)
    assert outdir.startswith('elsewhere/') or outdir.startswith('elsewhere/')
    os.makedirs(outdir, exist_ok=True)
    pc = p + [S3C]
    h = hh + [S3H]
    summary = {'name': name, 'pc': pc, 'h': h, 'S3C': S3C, 'classes': {}}
    for c in cls:
        info, Ds = build_class(c, pc, h)
        summary['classes'][c] = info
        mod = '%s_%s' % (name, c)
        with open(os.path.join(outdir, mod + '.lean'), 'w') as f:
            f.write(lean_class('P1CN.B4.CD.' + mod, c, pc, h, Ds))
        print('class %s: nsol %d ok %s messages %d' % (c, info['nsol'], info['ok'], len(info['msg'])), flush=True)
        for mm in info['msg'][:6]:
            print('   ', mm, flush=True)
    with open(os.path.join(outdir, name + '_summary.json'), 'w') as f:
        json.dump(summary, f, indent=1)

if __name__ == '__main__':
    main()
