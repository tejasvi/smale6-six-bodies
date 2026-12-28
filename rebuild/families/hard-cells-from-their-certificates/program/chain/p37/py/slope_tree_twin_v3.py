import json, os, sys, time
G = '@ROOT@/'
sys.path[:0] = [G + 'p19/nopos', G + 'p19/e0r', G + 'p35/py']
import diag_e0r_v1 as D1
P = D1.P
T, C, E, F = P.T, P.C, P.E, P.F
import restr_twin_v1 as RT
import restr_aff_twin_v1 as RA

MH = G + 'p24/lean/MixHoTM/'
ROWS = D1.ROWS['factored_mix1']
KILL = P.LP.read_prog(MH + 'KillFM1.lean')
NU = 7



def nonev(nu):
    return [None] * nu


def unitv(O, nu, j):
    return [O.cst(1, 0) if i == j else None for i in range(nu)]


def powT(O, A, m):
    acc = O.cst(1, 0)
    for _ in range(m):
        acc = O.mul(acc, A)
    return acc


def gsumT(O, A, B, m):
    acc = O.zero
    for i in range(m):
        acc = O.add(acc, O.mul(powT(O, A, i), powT(O, B, m - 1 - i)))
    return acc


def sAddSub(O, isadd, x, y):
    if x is None and y is None:
        return None
    if y is None:
        return x
    if x is None:
        return y if isadd else O.neg(y)
    return O.add(x, y) if isadd else O.sub(x, y)


def sMul(O, A, B, sa, sb):
    if sa is None and sb is None:
        return None
    if sa is None:
        return O.mul(A, sb)
    if sb is None:
        return O.mul(sa, B)
    return O.add(O.mul(A, sb), O.mul(sa, B))


def gd(l, i, d):
    return l[i] if 0 <= i < len(l) else d


def tslopes2(O, k, nu, envZ, envW, prog):
    R = []
    for ins in prog:
        t = ins[0]
        if t == 'v':
            i = ins[1]
            R.append((gd(envZ, i, O.zero), gd(envW, i, O.zero), unitv(O, nu, i - k) if k <= i else nonev(nu)))
        elif t == 'c':
            c = O.cst(ins[1], ins[2])
            R.append((c, c, nonev(nu)))
        elif t == 'd':
            c = O.cstD(ins[1], ins[2], ins[3])
            R.append((c, c, nonev(nu)))
        elif t in ('a', 's'):
            a, b = R[ins[1]], R[ins[2]]
            ad = t == 'a'
            f = O.add if ad else O.sub
            R.append((f(a[0], b[0]), f(a[1], b[1]), [sAddSub(O, ad, x, y) for x, y in zip(a[2], b[2])]))
        elif t == 'm':
            a, b = R[ins[1]], R[ins[2]]
            R.append((O.mul(a[0], b[0]), O.mul(a[1], b[1]), [sMul(O, a[0], b[1], x, y) for x, y in zip(a[2], b[2])]))
        elif t == 'n':
            a = R[ins[1]]
            R.append((O.neg(a[0]), O.neg(a[1]), [O.neg(x) if x is not None else None for x in a[2]]))
        elif t == 'k':
            a = R[ins[1]]
            kr, ki = ins[2], ins[3]
            R.append((O.kmul(a[0], kr, ki), O.kmul(a[1], kr, ki), [O.kmul(x, kr, ki) if x is not None else None for x in a[2]]))
        elif t == 'p':
            a = R[ins[1]]
            m = ins[2]
            gs = gsumT(O, a[0], a[1], m)
            R.append((powT(O, a[0], m), powT(O, a[1], m), [O.mul(gs, x) if x is not None else None for x in a[2]]))
        else:
            raise ValueError(ins)
    return R


def treg(O, R, i):
    return R[i] if 0 <= i < len(R) else (O.zero, O.zero, nonev(NU))



def oT(x):
    return T.czero if x is None else x


def sum6(O, f):
    acc = T.czero
    for b in range(6):
        acc = O.add(acc, f(b))
    return acc


def magN(K, z):
    return T.mag1(K, z[0]) + T.mag1(K, z[1])


def leaf_parts(K, O, Y, Ev, E1):
    rs = tslopes2(O, 2, NU, Ev, E1, ROWS[0])
    ks = tslopes2(O, 2, NU, Ev, E1, KILL[0])
    rowR = [treg(O, rs, gd(ROWS[1], i, 0)) for i in range(6)]
    kN = treg(O, ks, gd(KILL[1], 0, 0))
    kD = treg(O, ks, gd(KILL[1], 1, 0))
    Sm = [rowR[i][2][1:] for i in range(6)]
    bv = [oT(gd(rowR[i][2], 0, None)) for i in range(6)]
    Cm = [[C.mT(O, Y, Sm, 6, a, b) for b in range(6)] for a in range(6)]
    tv = [T.cneg(C.yfT(O, Y, bv, 6, a)) for a in range(6)]
    return Cm, tv, kN, kD


def leaf_eval(K, O, Ev, Cm, tv, kN, kD, c, r):
    cC = [O.cstD(*gd(c, b, (0, 0, 0))) for b in range(6)]
    tau = [O.add(O.sub(tv[a], cC[a]), sum6(O, lambda b: O.mul(Cm[a][b], cC[b]))) for a in range(6)]
    S2 = 2 ** K.S
    kraw = all(gd(r, a, 0) > 0 and magN(K, tau[a]) * S2 + sum(magN(K, Cm[a][b]) * gd(r, b, 0) for b in range(6)) < gd(r, a, 0) * S2
               for a in range(6))
    Wb = [T.caddErr(cC[b], gd(r, b, 0), gd(r, b, 0)) for b in range(6)]

    def slopeSum(g):
        return O.add(oT(gd(g, 0, None)), sum6(O, lambda b: O.mul(oT(gd(g, b + 1, None)), Wb[b])))

    SN, SD = slopeSum(kN[2]), slopeSum(kD[2])
    B = O.add(O.add(O.mul(SN, E.cnj(kD[1])), O.mul(kN[1], E.cnj(SD))),
              O.mul(O.sub(gd(Ev, 2, T.czero), O.cst(1, 0)), O.mul(SN, E.cnj(SD))))
    sg = E.posT(K, B[1]) or E.negT(K, B[1])
    return kraw, sg, tau, B


def centre(K, tm):
    cr, ci, e, rr, ri = F.hull_data(K, tm)
    if e > K.S:
        sh = e - K.S
        cr, ci, e = (cr + (1 << (sh - 1))) >> sh, (ci + (1 << (sh - 1))) >> sh, K.S
    return (int(cr), int(ci), int(e))


def leaf_data(K, O, Y, Ev, E1):
    Cm, tv, kN, kD = leaf_parts(K, O, Y, Ev, E1)
    c = [centre(K, tv[a]) for a in range(6)]
    S2 = 2 ** K.S
    cC = [O.cstD(*c[b]) for b in range(6)]
    tau = [O.add(O.sub(tv[a], cC[a]), sum6(O, lambda b: O.mul(Cm[a][b], cC[b]))) for a in range(6)]
    m = [magN(K, tau[a]) for a in range(6)]
    M = [[magN(K, Cm[a][b]) for b in range(6)] for a in range(6)]
    cn = max(sum(M[a]) for a in range(6)) / S2
    info = dict(cnorm=cn)
    r = [m[a] // S2 + 1 for a in range(6)]
    for it in range(400):
        nr = [(m[a] * S2 + sum(M[a][b] * r[b] for b in range(6))) // S2 + 1 for a in range(6)]
        if all(m[a] * S2 + sum(M[a][b] * r[b] for b in range(6)) < r[a] * S2 for a in range(6)):
            break
        r = [max(nr[a], r[a]) for a in range(6)]
        if max(r) > S2 * 10 ** 6:
            info['why'] = 'diverge'
            return False, c, None, info
    else:
        info['why'] = 'iter'
        return False, c, None, info
    info['iters'] = it
    r = [x + x // 64 + 1 for x in r]
    kraw, sg, tau2, B = leaf_eval(K, O, Ev, Cm, tv, kN, kD, c, r)
    info.update(kraw=kraw, sign=sg, r=[x / S2 for x in r])
    bh = F.hull_data(K, B)
    info['imB'] = (bh[1] / 2 ** bh[2], bh[4] / S2)
    return bool(kraw and sg), c, r, info



def cres_env(K, a, hi, env):
    return [RT.cres(K, a, hi, x) for x in env]


def st1B(K, env):
    kt = E.kmulT(K, env, KILL[0], gd(KILL[1], 0, 0), gd(KILL[1], 1, 0))
    return bool(E.posT(K, kt[1]) or E.negT(K, kt[1]))


def ysl(K, KY, Ycen, path):
    return [[T.csan(K, D1.cres_path(K, path, T.ccast(KY, K, y))) for y in row] for row in Ycen]


def chk(K, O, KY, Ycen, tree, env, envF):
    if tree[0] == 't1':
        return st1B(K, env)
    if tree[0] == 'sl':
        _, path, c, r = tree
        Y = ysl(K, KY, Ycen, path)
        Cm, tv, kN, kD = leaf_parts(K, O, Y, env, envF)
        kraw, sg, _, _ = leaf_eval(K, O, env, Cm, tv, kN, kD, c, r)
        return bool(kraw and sg)
    _, a, lo, hi = tree
    if not a < 3:
        return False
    return (chk(K, O, KY, Ycen, lo, cres_env(K, a, False, env), envF if a == 2 else cres_env(K, a, False, envF)) and
            chk(K, O, KY, Ycen, hi, cres_env(K, a, True, env), envF if a == 2 else cres_env(K, a, True, envF)))


def search(K, O, KY, Ycen, env, envF, path, maxd, axes, stats, log, prev=None):
    d = len(path)
    t0 = time.time()
    if st1B(K, env):
        stats['t1'] += 1
        log.write(json.dumps(dict(path=path, leaf='t1', s=round(time.time() - t0, 2))) + '\n'); log.flush()
        return ('t1',)
    d2 = sum(1 for x in path if x[0] == 2)
    drho = d - d2
    info = dict(skipped=True)
    if d2 >= axes[0]:
        Y = ysl(K, KY, Ycen, path)
        ok, c, r, info = leaf_data(K, O, Y, env, envF)
        log.write(json.dumps(dict(path=path, leaf='sl', ok=ok, s=round(time.time() - t0, 2), **{k: v for k, v in info.items() if k != 'r'})) + '\n'); log.flush()
        if ok:
            stats['sl'] += 1
            return ('sl', list(path), c, r)
    if d >= maxd:
        stats['fail'] += 1
        log.write(json.dumps(dict(path=path, leaf='FAIL')) + '\n'); log.flush()
        return None
    ratio = None
    if info.get('kraw') and not info.get('sign') and info.get('imB'):
        cB, rB = info['imB']
        ratio = rB / max(abs(cB), 1e-300)
    if d2 < axes[0]:
        a = 2
    elif ratio is not None:
        if prev is not None and prev[1] == 2 and prev[0] is not None and ratio > 0.85 * prev[0]:
            a = drho % 2
        else:
            a = 2
    else:
        a = drho % 2
    stats['split'] += 1
    lo = search(K, O, KY, Ycen, cres_env(K, a, False, env), envF if a == 2 else cres_env(K, a, False, envF), path + [(a, False)],
                maxd, axes, stats, log, (ratio, a))
    if lo is None:
        return None
    hi = search(K, O, KY, Ycen, cres_env(K, a, True, env), envF if a == 2 else cres_env(K, a, True, envF), path + [(a, True)],
                maxd, axes, stats, log, (ratio, a))
    if hi is None:
        return None
    return ('split', a, lo, hi)


def lean_path(path):
    return '[' + ', '.join('(%d, %s)' % (a, 'true' if hi else 'false') for a, hi in path) + ']'


def lean_tree(t, ysl_name):
    if t[0] == 't1':
        return '.t1'
    if t[0] == 'sl':
        _, path, c, r = t
        cs = '[' + ', '.join('(%d, %d, %d)' % x for x in c) + ']'
        rs = '[' + ', '.join(str(x) for x in r) + ']'
        return '(.sl (%s %s) %s %s)' % (ysl_name, lean_path(path), cs, rs)
    return '(.split %d %s %s)' % (t[1], lean_tree(t[2], ysl_name), lean_tree(t[3], ysl_name))


def parse_path(s):
    return [] if not s else [(int(tok[0]), tok[1] == '+') for tok in s.split(',')]


if __name__ == '__main__':
    recf, cid, outf = sys.argv[1:4]
    maxd = int(sys.argv[4]) if len(sys.argv) > 4 else 9
    axes = [int(x) for x in (sys.argv[5] if len(sys.argv) > 5 else '3').split(',')]
    test = sys.argv[6] if len(sys.argv) > 6 else None
    rec = next(json.loads(l) for l in open(recf) if json.loads(l).get('id') == cid)
    t0 = time.time()
    ct = D1.CertFH(rec)
    K, KR, KC = ct.KM, ct.KR, ct.KC
    O = C.rops(K)
    o = rec['orders']
    Ks = P.kits(int(rec['kit']['W']))
    KY = Ks[o['ydeg']]
    x0 = [tuple(v) for v in rec['seed']['x0']]
    y0 = [[tuple(v) for v in r] for r in rec['seed']['Y0']]
    X, Ycen = C.newton(Ks, 3, 6, o['cdeg'], o['ydeg'], ct.pc, ct.h, x0, y0, ROWS[0], ROWS[1])
    env = ct.envK
    envF = RA.envRestrAff(K, 2, 1, 0, 0, env)
    print('setup %.1f s  K.S %d  top %s' % (time.time() - t0, K.S, ct.pc[2] + ct.h[2] == 2 ** K.S), flush=True)
    log = open(outf + '.log', 'w')
    if test is not None:
        path = parse_path(test)
        e, f = env, envF
        for a, hi in path:
            e = cres_env(K, a, hi, e)
            f = f if a == 2 else cres_env(K, a, hi, f)
        print('t1', st1B(K, e), flush=True)
        ok, c, r, info = leaf_data(K, O, ysl(K, KY, Ycen, path), e, f)
        print(json.dumps(dict(ok=ok, c=c, info=info)), flush=True)
        print('time %.1f s' % (time.time() - t0))
        sys.exit(0)
    stats = dict(t1=0, sl=0, split=0, fail=0)
    tree = search(K, O, KY, Ycen, env, envF, [], maxd, axes, stats, log)
    out = dict(id=cid, stats=stats, secs=round(time.time() - t0, 1), ok=tree is not None)
    if tree is not None:
        t1 = time.time()
        out['recheck'] = chk(K, O, KY, Ycen, tree, env, envF)
        out['recheck_s'] = round(time.time() - t1, 1)
        out['tree'] = tree
        out['lean'] = lean_tree(tree, 'ysl')
    json.dump(out, open(outf, 'w'))
    print(json.dumps({k: v for k, v in out.items() if k not in ('tree', 'lean')}), flush=True)
