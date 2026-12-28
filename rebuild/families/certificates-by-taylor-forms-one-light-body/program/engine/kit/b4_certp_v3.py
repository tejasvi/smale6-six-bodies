#!/usr/bin/env python3

import sys, json, os, importlib.util
import mpmath as mp

HERE = __import__('os').path.dirname(__import__('os').path.abspath(__file__))
spec = importlib.util.spec_from_file_location('gk', HERE + '/gk_aa_v1_copy.py')
gk = importlib.util.module_from_spec(spec)
spec.loader.exec_module(gk)
spec1 = importlib.util.spec_from_file_location('c1', HERE + '/b4_cert_v2.py')
c1 = importlib.util.module_from_spec(spec1)
spec1.loader.exec_module(c1)
SC = gk.SC
mp.mp.dps = 60
K = 16
cst, var, add, sub, mul, conj = c1.cst, c1.var, c1.add, c1.sub, c1.mul, c1.conj
cOne, cOm, cOm2 = c1.cOne, c1.cOm, c1.cOm2

def yv(j): return var(K + j)
def mv(t): return var(t)
def pq(q): return add(var(4 + 2 * q), mul(cst(0, SC), var(5 + 2 * q)))
def onep(q): return add(cst(SC, 0), pq(q))

def sysFP(A, B):
    c01, c02, c03, c12 = onep(0), onep(1), onep(2), onep(3)
    c13, c23 = mul(A, onep(4)), mul(B, onep(5))
    return [sub(mul(yv(0), yv(0)), add(add(mul(mul(c01, mv(0)), yv(1)), mul(mul(c02, mv(1)), yv(2))), mul(mul(c03, mv(2)), yv(3)))),
            sub(mul(yv(1), yv(1)), add(add(mul(c01, yv(0)), mul(mul(c12, mv(1)), yv(2))), mul(mul(c13, mv(2)), yv(3)))),
            sub(mul(yv(2), yv(2)), add(add(mul(c02, yv(0)), mul(mul(c12, mv(0)), yv(1))), mul(mul(c23, mv(2)), yv(3)))),
            sub(mul(yv(3), yv(3)), add(add(mul(c03, yv(0)), mul(mul(c13, mv(0)), yv(1))), mul(mul(c23, mv(1)), yv(2))))]

def cube(e): return mul(e, mul(e, e))

gCE = add(add(add(cube(yv(0)), mul(mv(0), cube(yv(1)))), mul(mv(1), cube(yv(2)))), mul(mv(2), cube(yv(3))))

def nsq(j): return mul(yv(j), conj(yv(j)))
def regCE(i, j): return sub(cube(nsq(j)), mul(cst(256 * SC, 0), cube(nsq(i))))

CLASSES = {
    '11': (cOne, cOne, 'cOne', 'cOne', False),
    '1w': (cOne, cOm, 'cOne', 'cOm', False),
    'w1': (cOm, cOne, 'cOm', 'cOne', False),
    'ww': (cOm, cOm, 'cOm', 'cOm', False),
    'ww2': (cOm, cOm2, 'cOm', 'cOm2', True),
}

def ce_eval(e, env, memo=None):
    if memo is None:
        memo = {}
    key = id(e)
    if key in memo:
        return memo[key][1]
    t = e[0]
    if t == 'cst':
        r = mp.mpc(mp.mpf(e[1]) / SC, mp.mpf(e[2]) / SC)
    elif t == 'var':
        r = env[e[1]]
    elif t == 'add':
        r = ce_eval(e[1], env, memo) + ce_eval(e[2], env, memo)
    elif t == 'sub':
        r = ce_eval(e[1], env, memo) - ce_eval(e[2], env, memo)
    elif t == 'mul':
        r = ce_eval(e[1], env, memo) * ce_eval(e[2], env, memo)
    elif t == 'neg':
        r = -ce_eval(e[1], env, memo)
    elif t == 'conj':
        r = mp.conj(ce_eval(e[1], env, memo))
    memo[key] = (e, r)
    return r

def posA_safe(D, e):
    try:
        return gk.posA(D, e)
    except OverflowError:
        return False, -1.0

def build_class(cname, pc, h, verbose=False):
    A_ce, B_ce, lA, lB, singular = CLASSES[cname]
    F = sysFP(A_ce, B_ce)
    m = [mp.mpf(pc[t]) / SC for t in range(3)]
    s = mp.mpf(pc[3]) / SC
    a, b = c1.coef_values(cname, s)
    want = 14 if singular else 15
    Am, sols = c1.solve_all(m, a, b, want)
    info = {'class': cname, 'nsol': len(sols), 'want': want, 'recs': [], 'ok': True, 'msg': []}
    if len(sols) != want:
        info['ok'] = False
        info['msg'].append('found %d nonzero solutions, want %d' % (len(sols), want))
    N = K + 4
    slopes = [[gk.slope3(F[i], K + j, N) for j in range(4)] for i in range(4)]
    Ds = []
    mh = [mp.mpf(1)] + m
    env0 = [mp.mpc(mp.mpf(pc[t]) / SC, 0) for t in range(K)] + [mp.mpc(0)] * 4
    hstep = mp.mpf(10) ** (-25)
    for y in sols:
        env = list(env0)
        for j in range(4):
            env[K + j] = y[j]
        J = mp.matrix(4, 4)
        Fp = mp.matrix(4, K)
        for i in range(4):
            for j in range(4):
                J[i, j] = (2 * y[i] if i == j else 0) - Am[i, j]
        for t in range(K):
            e1 = list(env)
            e2 = list(env)
            e1[t] = env[t] + hstep
            e2[t] = env[t] - hstep
            for i in range(4):
                Fp[i, t] = (ce_eval(F[i], e1) - ce_eval(F[i], e2)) / (2 * hstep)
        Ji = mp.inverse(J)
        dy = -(Ji * Fp)
        V = [[int(mp.nint(SC * mp.re(dy[j, t]))) for t in range(K)] for j in range(4)] + \
            [[int(mp.nint(SC * mp.im(dy[j, t]))) for t in range(K)] for j in range(4)]
        Mi = mp.inverse(c1.realify(J))
        Y = [[int(mp.nint(SC * Mi[a_, c_])) for c_ in range(8)] for a_ in range(8)]
        D = {'k': K, 'n': 4, 'F': F, 'pc': list(pc), 'h': list(h),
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
        oknz = c1.nzA(D, jn)
        g = y[0] ** 3 + m[0] * y[1] ** 3 + m[1] * y[2] ** 3 + m[2] * y[3] ** 3
        gnorm = sum(mh[j] * abs(y[j]) ** 3 for j in range(4))
        gn = float(abs(g) / gnorm)
        e3 = [x ** 3 for x in ay]
        emin = min(e3) / max(e3)
        imin = min(range(4), key=lambda j: ay[j])
        imax = max(range(4), key=lambda j: ay[j])
        kill, kmargin = None, None
        tries = [('g',), ('r', imin, imax)]
        for tk in tries:
            if tk[0] == 'r':
                okp, mg = posA_safe(D, regCE(tk[1], tk[2]))
                if okp:
                    kill, kmargin = ('r', tk[1], tk[2]), mg
                    break
            else:
                if abs(g) == 0:
                    continue
                cc = mp.conj(g) / abs(g)
                cr, ci = int(mp.nint(SC * mp.re(cc))), int(mp.nint(SC * mp.im(cc)))
                okp, mg = posA_safe(D, mul(cst(cr, ci), gCE))
                if okp:
                    kill, kmargin = ('g', cr, ci), mg
                    break
        rec = {'y': [[float(mp.re(y[j])), float(mp.im(y[j]))] for j in range(4)], 'gn': gn, 'emin': emin,
               'tune_ok': okt, 'tune_worst': worst, 'kcheckA': okk, 'kworst': wk, 'zinvOK': okz, 'nzA': oknz, 'jn': jn,
               'kill': kill, 'kmargin': kmargin, 'rmax': max(r), 'ymax': max(ay)}
        if not (okk and okz and oknz and kill is not None):
            info['ok'] = False
            info['msg'].append('record fails: %s' % json.dumps({k_: rec[k_] for k_ in ('kcheckA', 'kworst', 'zinvOK', 'nzA', 'kill', 'emin', 'gn', 'rmax', 'ymax')}))
        D['Z'], D['jn'], D['kill'] = Z, jn, kill
        info['recs'].append(rec)
        Ds.append(D)
    nd = 0
    for i1 in range(len(Ds)):
        for i2 in range(i1 + 1, len(Ds)):
            if not c1.disjA(Ds[i1], Ds[i2]):
                nd += 1
                info['ok'] = False
                if nd <= 5:
                    info['msg'].append('disjA fails %d %d' % (i1, i2))
    info['disj_fail'] = nd
    return info, Ds

def main():
    name = sys.argv[1]
    p = [int(x) for x in sys.argv[2:5]]
    hh = [int(x) for x in sys.argv[5:8]]
    HP = int(sys.argv[8])
    outdir = sys.argv[9]
    cls = sys.argv[10].split(',') if len(sys.argv) > 10 else list(CLASSES)
    assert outdir.startswith('elsewhere/') or outdir.startswith('elsewhere/')
    os.makedirs(outdir, exist_ok=True)
    pc = p + [c1.S3C] + [0] * 12
    h = hh + [c1.S3H] + [HP] * 12
    summary = {'name': name, 'pc': pc, 'h': h, 'classes': {}}
    for c in cls:
        info, Ds = build_class(c, pc, h)
        summary['classes'][c] = info
        rmx = max((r['rmax'] for r in info['recs']), default=0)
        print('class %s: nsol %d ok %s messages %d  max radius %.3g (SC units)  disj_fail %d' %
              (c, info['nsol'], info['ok'], len(info['msg']), rmx, info.get('disj_fail', -1)), flush=True)
        for mm in info['msg'][:4]:
            print('   ', mm[:300], flush=True)
        with open(os.path.join(outdir, '%s_%s_records.json' % (name, c)), 'w') as f:
            json.dump([{k_: D[k_] for k_ in ('cR', 'cI', 'V', 'rR', 'rI', 'Y', 'Z', 'jn', 'kill')} for D in Ds], f)
    with open(os.path.join(outdir, name + '_summary.json'), 'w') as f:
        json.dump(summary, f, indent=1)

if __name__ == '__main__':
    main()
