#!/usr/bin/env python3
"""hvleaf_mirror_v1.py:
    leafCheckL D kx o hb rest 24 (R3.rootProg ++ hvTail lay3 290 sg s ep) [hvFm 290]
kx = 2: t, nu are constant balls (cstSlot c 0 w: radius w in Re AND Im) = HVRK.HvCellV1/V2 rest slots;
kx = 4: t, nu are TM parameters 2, 3 (parSlot) = proposed HvCellV3.
Library use: import as module; CLI: hvleaf_mirror_v1.py CERTS.jsonl LINE SIGN(+1/-1 lift) KX [MAXLEAVES]
"""
import json
import sys

import gk_tm2_v1 as T  # noqa: E402

SC = T.SC
R3JSON = (__import__('os').path.dirname(__import__('os').path.abspath(__file__)) + '/rootprog_v3.json')
N0 = 24
NT = 290  # hvTail start slot
LAY = dict(b1=67, b2=68, b3=69, b5=66, Y1=74, Y72=75, Y73=76, Y74=77, a2=2, KG=284, Ebk=89, t=8, nu=9, zeta=10)


def ediv(a, b):
    """Lean Int `/` (Euclidean); x / 0 = 0"""
    if b == 0:
        return 0
    if b > 0:
        return a // b
    return -(a // (-b))


def ndiv(a, b):
    """Lean Nat `/`"""
    return 0 if b == 0 else a // b


def tcst(re, im, k):
    return (T.tconst(re, k), T.tconst(im, k))


def tdev(a, h):
    return T.linmag(a, h) + T.quadmag(a, h) + a[3]


def tposB(a, h):
    return tdev(a, h) < a[0]


def tnegB(a, h):
    return a[0] + tdev(a, h) < 0


def mag(a, h):
    return T.mag(a, h)


def ctadd(z, w):
    return (T.tadd(z[0], w[0]), T.tadd(z[1], w[1]))


def ctsub(z, w):
    return (T.tsub(z[0], w[0]), T.tsub(z[1], w[1]))


def adde(z, ex):
    return ((z[0][0], z[0][1], z[0][2], z[0][3] + ex), (z[1][0], z[1][1], z[1][2], z[1][3] + ex))


def rcen(z):
    a, b = z[0][0], z[1][0]
    den = a * a + b * b
    return ediv(SC * SC * a, den), ediv(-(SC * SC * b), den)


def cdef(z, Rr, Ri, X):
    return ctsub(tcst(SC, 0, X.k), T.cmul(z, tcst(Rr, Ri, X.k), X))


def cdefMag(z, Rr, Ri, X):
    d = cdef(z, Rr, Ri, X)
    return mag(d[0], X.h) + mag(d[1], X.h)


def crecExtra(Rr, Ri, rho):
    return -ediv(-((abs(Rr) + abs(Ri)) * rho * rho), SC * (SC - rho)) + 1


def crecip(z, Rr, Ri, X):
    y = T.cmul(tcst(Rr, Ri, X.k), ctadd(tcst(SC, 0, X.k), cdef(z, Rr, Ri, X)), X)
    return adde(y, crecExtra(Rr, Ri, cdefMag(z, Rr, Ri, X)))


RCP2 = False


def crecip2(z, Rr, Ri, X):
    """hvleaf_mirror_v1.py: part of the program"""
    d = cdef(z, Rr, Ri, X)
    rho = mag(d[0], X.h) + mag(d[1], X.h)
    y = T.cmul(tcst(Rr, Ri, X.k), ctadd(ctadd(tcst(SC, 0, X.k), d), T.cmul(d, d, X)), X)
    ex = -ediv(-((abs(Rr) + abs(Ri)) * rho * rho * rho), SC * SC * (SC - rho)) + 1
    return adde(y, ex)


def isqrt_lean(n):
    x = n
    for _ in range(512):
        y = (x + ndiv(n, x)) // 2
        if y < x:
            x = y
        else:
            break
    return x


def toNat(a):
    return a if a > 0 else 0


def sqrtCen(z):
    c1, c2 = z[0][0], z[1][0]
    N = isqrt_lean(toNat(c1 * c1 + c2 * c2))
    re = isqrt_lean(toNat(ediv(SC * (N + c1), 2)))
    im = isqrt_lean(toNat(ediv(SC * (N - c1), 2)))
    return re, (im if c2 >= 0 else -im)


def sqrtRem(D, m):
    return -ediv(-(D * D * SC * SC), 2 * m * m * m) + 1


def csqrtWith(z, Rr, Ri, X):
    k = X.k
    arg = tcst(2 * Rr, 2 * Ri, k)
    a, b = rcen(arg)
    if not cdefMag(arg, a, b, X) < SC:
        return None, 'sqrt: 2R recip'
    m = ediv(abs(Rr) + abs(Ri), 2)
    if not 0 < m:
        return None, 'sqrt: m'
    D = ctsub(z, T.cmul(tcst(Rr, Ri, k), tcst(Rr, Ri, k), X))
    inv = crecip(arg, a, b, X)
    y0 = ctadd(tcst(Rr, Ri, k), T.cmul(D, inv, X))
    ex = sqrtRem(mag(D[0], X.h) + mag(D[1], X.h), m)
    y = adde(y0, ex)
    if not tposB(y[0], X.h):
        return None, 'sqrt: Re > 0'
    return y, None


def ceval(e, env, X):
    t = e[0]
    k = X.k
    if t == 'var':
        return env[e[1]]
    if t == 'cstq':  # raw scaled ints (re, im)
        return tcst(e[1], e[2], k)
    if t == 'cst':
        return tcst(e[1] * SC, 0, k)
    if t == 'neg':
        a = ceval(e[1], env, X)
        return (T.tneg(a[0]), T.tneg(a[1]))
    a = ceval(e[1], env, X)
    b = ceval(e[2], env, X)
    if t == 'add':
        return ctadd(a, b)
    if t == 'sub':
        return ctsub(a, b)
    if t == 'mul':
        return T.cmul(a, b, X)
    raise ValueError(t)


def V(i):
    return ['var', i]


def M(a, b):
    return ['mul', a, b]


def A(a, b):
    return ['add', a, b]


def S(a, b):
    return ['sub', a, b]


ONE = ['cstq', SC, 0]


def hv_tail(sg, s, ep, L=LAY, n0=NT):
    """transcription of HVRK.HT.hvTail (HvTailV1.lean), same step order"""
    t, nu, z = V(L['t']), V(L['nu']), V(L['zeta'])
    b1, b2, b3, b5 = V(L['b1']), V(L['b2']), V(L['b3']), V(L['b5'])
    n = lambda j: V(n0 + j)  # noqa: E731
    st = []
    st.append(('ce', M(t, t), 't2'))                                   # 0
    st.append(('ce', M(n(0), t), 't3'))                                # 1
    st.append(('ce', M(n(0), n(0)), 't4'))                             # 2
    st.append(('ce', M(A(ONE, n(0)), A(n(0), z)), 'G2'))              # 3
    st.append(('sqrt', n0 + 3, 'sqG2'))                                # 4
    st.append(('ce', M(['cstq', sg * SC, 0], n(4)), 'Ah'))             # 5
    st.append(('ce', M(M(n(5), n(5)), n(5)), 'Ah3'))                   # 6
    a2 = V(L['a2'])
    st.append(('ce', M(M(a2, a2), a2), 'a23'))                         # 7
    st.append(('ce', S(S(n(1), ['cstq', 0, -s * SC]), M(n(7), S(n(1), ['cstq', 0, -(ep * s) * SC]))), 'Om'))  # 8
    st.append(('ce', M(b5, V(L['Y1'])), 'A'))                          # 9
    st.append(('ce', A(A(A(M(b1, V(L['Y72'])), M(b2, V(L['Y73']))), M(b3, V(L['Y74']))), M(b5, V(L['Y1']))), 'B'))  # 10
    st.append(('ce', M(S(n(2), z), S(M(M(n(3), n(9)), n(5)), M(n(1), n(10)))), 'num'))  # 11
    st.append(('ce', M(n(3), M(n(8), n(8))), 'den'))                   # 12
    st.append(('rcp', n0 + 12, 'iden'))                                # 13
    st.append(('ce', M(V(L['KG']), M(n(11), n(13))), 'beta'))          # 14
    st.append(('ce', M(nu, nu), 'nu2'))                                # 15
    st.append(('ce', M(M(n(2), n(2)), t), 't9'))                       # 16
    st.append(('ce', M(b5, b5), 'b5sq'))                               # 17
    st.append(('ce', A(A(ONE, n(0)), M(nu, n(6))), 'Wq'))              # 18
    st.append(('ce', A(M(M(M(n(15), n(15)), n(16)), M(M(n(14), n(14)), n(14))), M(M(n(17), n(17)), n(18))), 'EA'))  # 19
    st.append(('ce', M(b5, A(ONE, n(0))), 'd1'))                       # 20
    st.append(('rcp', n0 + 20, 'id1'))                                 # 21
    st.append(('ce', A(V(L['Ebk']), M(M(M(M(n(14), n(14)), nu), n(1)), n(21))), 'E0'))  # 22
    st.append(('ce', A(A(A(b1, b2), b3), b5), 'S'))                    # 23
    st.append(('ce', A(A(A(A(A(M(b1, b2), M(b1, b3)), M(b1, b5)), M(b2, b3)), M(b2, b5)), M(b3, b5)), 'sig4'))  # 24
    st.append(('ce', A(A(n(17), M(M(M(M(nu, t), b5), A(ONE, n(0))), n(23))), M(M(n(15), n(2)), n(24))), 'N'))  # 25
    st.append(('ce', A(n(20), M(M(nu, n(1)), n(23))), 'D'))            # 26
    st.append(('ce', M(M(n(25), n(25)), n(25)), 'N3'))                 # 27
    st.append(('rcp', n0 + 27, 'iN3'))                                 # 28
    st.append(('ce', M(M(M(M(M(M(n(15), n(15)), nu), n(16)), n(26)), M(M(n(22), n(22)), n(22))), n(28)), 'Qi'))  # 29
    st.append(('ce', S(n(29), ONE), 'Qi1'))                            # 30
    return st


_R3 = None


def r3_steps():
    global _R3
    if _R3 is None:
        d = json.load(open(R3JSON))
        assert d['N0'] == N0 and len(d['steps']) == 266
        out = []
        for i, s in enumerate(d['steps']):
            assert s['slot'] == N0 + i
            if s['kind'] == 'ce':
                out.append(('ce', s['x'], s['name']))
            elif s['kind'] == 'rcp':
                out.append(('rcp', s['x'], s['name']))
            else:
                raise ValueError(s['kind'])
        _R3 = out
    return _R3


def run_prog(steps, n0, env, X):
    n = n0
    for (kind, x, name) in steps:
        if kind == 'ce':
            z = ceval(x, env, X)
        elif kind == 'rcp':
            a, b = rcen(env[x])
            if not cdefMag(env[x], a, b, X) < SC:
                return None, (n, name, 'rcp')
            z = crecip2(env[x], a, b, X) if RCP2 else crecip(env[x], a, b, X)
        elif kind == 'sqrt':
            a, b = sqrtCen(env[x])
            z, why = csqrtWith(env[x], a, b, X)
            if z is None:
                return None, (n, name, why)
        else:
            raise ValueError(kind)
        env[n] = z
        n += 1
    return env, None


def cert_of(d, sign):
    """plain cert dict -> integer fields; sign = -1: the -d lift box (rows 3, 4, 5 negated)"""
    pc = [int(x) for x in d['pc']]
    h = [int(x) for x in d['h']]
    cR = [int(x) for x in d['cR']]
    cI = [int(x) for x in d['cI']]
    rR = [int(x) for x in d['rR']]
    rI = [int(x) for x in d['rI']]
    Vm = [[int(x) for x in row] for row in d['V']]
    if sign < 0:
        for j in (3, 4, 5):
            cR[j] = -cR[j]
            cI[j] = -cI[j]
            Vm[j] = [-x for x in Vm[j]]
            Vm[6 + j] = [-x for x in Vm[6 + j]]
    return dict(pc=pc, h=h, cR=cR, cI=cI, rR=rR, rI=rI, V=Vm)


def leaf_env(D, box, kx, zeta):
    """rootEnv D o rest with o = box cell centres - pc; rest = hvRestOf (kx = 2) or parameter slots (kx = 4)"""
    cen, hw = box
    k = kx
    X = T.Ctx(k, list(hw[:k]))
    o = [cen[t] - D['pc'][t] for t in range(2)]
    env = {}
    Pz = {p: 0 for p in T.pairs(k)}
    for t in range(2):
        env[t] = ((D['pc'][t] + o[t], [SC if s == t else 0 for s in range(k)], dict(Pz), 0), T.tconst(0, k))
    for j in range(6):
        sr = ediv(sum(D['V'][j][t] * o[t] for t in range(2)), SC)
        si = ediv(sum(D['V'][6 + j][t] * o[t] for t in range(2)), SC)
        env[2 + j] = ((D['cR'][j] + sr, [D['V'][j][t] if t < 2 else 0 for t in range(k)], dict(Pz), D['rR'][j] + 1),
                      (D['cI'][j] + si, [D['V'][6 + j][t] if t < 2 else 0 for t in range(k)], dict(Pz), D['rI'][j] + 1))
    zr, zi, ze = zeta
    if kx == 2:
        env[8] = ((cen[2], [0] * k, dict(Pz), hw[2]), (0, [0] * k, dict(Pz), hw[2]))
        env[9] = ((cen[3], [0] * k, dict(Pz), hw[3]), (0, [0] * k, dict(Pz), hw[3]))
    else:
        env[8] = ((cen[2], [SC if s == 2 else 0 for s in range(k)], dict(Pz), 0), T.tconst(0, k))
        env[9] = ((cen[3], [SC if s == 3 else 0 for s in range(k)], dict(Pz), 0), T.tconst(0, k))
    env[10] = ((zr, [0] * k, dict(Pz), ze), (zi, [0] * k, dict(Pz), ze))
    for i in range(11, N0):
        env[i] = tcst(0, 0, k)
    return env, X


def sub_ok(D, box, kx):
    cen, hw = box
    for t in range(kx):
        if hw[t] < 0:
            return False
    for t in range(2):
        if abs(cen[t] - D['pc'][t]) + hw[t] > D['h'][t]:
            return False
    return True


def atom(env, X, a):
    s, j = a // 4, a % 4
    z = env[s]
    if j == 0:
        return tposB(z[0], X.h)
    if j == 1:
        return tnegB(z[0], X.h)
    if j == 2:
        return tposB(z[1], X.h)
    return tnegB(z[1], X.h)


def hv_fm(n0=NT):
    e = n0 + 19
    q = n0 + 29
    return [[4 * e], [4 * e + 1], [4 * e + 2], [4 * e + 3], [4 * q + 2], [4 * q + 3], [4 * (n0 + 30) + 1]]


def check_leaf(D, box, kx, sg, s, ep, zeta, r3cache=None):
    """returns (ok, info)"""
    if not sub_ok(D, box, kx):
        return False, 'subOK'
    env, X = leaf_env(D, box, kx, zeta)
    key = None
    if r3cache is not None:
        key = (tuple(box[0][:2]), tuple(box[1][:kx]), kx)
    if r3cache is not None and key in r3cache:
        cached = r3cache[key]
        if cached is None:
            return False, 'R3 fail (cached)'
        for i, v in cached.items():
            env[i] = v
    else:
        env2, why = run_prog(r3_steps(), N0, env, X)
        if env2 is None:
            if r3cache is not None:
                r3cache[key] = None
            return False, ('R3', why)
        if r3cache is not None:
            r3cache[key] = {i: env[i] for i in range(N0, NT)}
    env3, why = run_prog(hv_tail(sg, s, ep), NT, env, X)
    if env3 is None:
        return False, ('tail', why)
    ok = any(all(atom(env, X, a) for a in cl) for cl in hv_fm())
    if ok:
        return True, None
    ea = env[NT + 19]
    qi = env[NT + 29]
    info = dict(EA=(ea[0][0] / SC, tdev(ea[0], X.h) / SC, ea[1][0] / SC, tdev(ea[1], X.h) / SC),
                Qi=(qi[0][0] / SC, tdev(qi[0], X.h) / SC, qi[1][0] / SC, tdev(qi[1], X.h) / SC))
    return False, ('fm', info)


def halves(box, d):
    cen, hw = box
    c, w = cen[d], hw[d]
    hl = w // 2
    L = (cen[:d] + [c - w + hl] + cen[d + 1:], hw[:d] + [hl] + hw[d + 1:])
    R = (cen[:d] + [c + hl] + cen[d + 1:], hw[:d] + [w - hl] + hw[d + 1:])
    return L, R


def search(D, box, kx, sg, s, ep, zeta, maxleaves=4096, depth=0, maxdepth=40, stats=None, r3cache=None, order=(3, 2, 0, 1)):
    """returns tree ('lf') / ('nd', d, l, r) or None; split dim chosen round-robin over `order` by depth"""
    if stats is None:
        stats = dict(leaves=0, evals=0, fails=[])
    stats['evals'] += 1
    ok, info = check_leaf(D, box, kx, sg, s, ep, zeta, r3cache)
    if ok:
        stats['leaves'] += 1
        return 'lf'
    if depth >= maxdepth or stats['leaves'] >= maxleaves or stats['evals'] > 8 * maxleaves:
        stats['fails'].append((box, info))
        return None
    d = order[depth % len(order)]
    if info == 'subOK':
        return None
    L, R = halves(box, d)
    tl = search(D, L, kx, sg, s, ep, zeta, maxleaves, depth + 1, maxdepth, stats, r3cache, order)
    if tl is None:
        return None
    tr = search(D, R, kx, sg, s, ep, zeta, maxleaves, depth + 1, maxdepth, stats, r3cache, order)
    if tr is None:
        return None
    return ('nd', d, tl, tr)


def tree_size(tr):
    if tr == 'lf':
        return 1
    return tree_size(tr[2]) + tree_size(tr[3])


ZETAS = {'1': (SC, 0, 0)}


def zeta_ball(which):
    """zeta = 1 exact; omega / omega^2 = -1/2 +- i sqrt3/2 with a 2-ulp ball"""
    if which == '1':
        return (SC, 0, 0)
    s3 = T.SC * 0  # placeholder
    from math import isqrt
    r = isqrt(3 * SC * SC) // 2  # floor(SC sqrt3 / 2)
    return (-(SC // 2), r if which == 'w' else -r, 2)


def main():
    certs = sys.argv[1]
    line = int(sys.argv[2])
    sign = int(sys.argv[3])
    kx = int(sys.argv[4])
    maxleaves = int(sys.argv[5]) if len(sys.argv) > 5 else 256
    d = json.loads(open(certs).read().split('\n')[line])
    D = cert_of(d, sign)
    tc, tw = 1387354882844196116135395 // 10, 0  # placeholder replaced below
    # chart box: t in [0, 0.2295], nu in [0, 2.1]
    tlo, thi = 0, int(0.2295 * SC)
    nlo, nhi = 0, int(2.1 * SC)
    tcen, thw = (tlo + thi) // 2, (thi - tlo + 1) // 2 + 1
    ncen, nhw = (nlo + nhi) // 2, (nhi - nlo + 1) // 2 + 1
    box = ([D['pc'][0], D['pc'][1], tcen, ncen], [D['h'][0], D['h'][1], thw, nhw])
    print('cert', certs, 'line', line, 'kill', d.get('kill'), 'sign', sign, 'kx', kx)
    r3c = {}
    for zw in ('1', 'w', 'wb'):
        for sg in (1, -1):
            for s in (1, -1):
                stats = dict(leaves=0, evals=0, fails=[])
                tr = search(D, box, kx, sg, s, 1, zeta_ball(zw), maxleaves=maxleaves, stats=stats, r3cache=r3c)
                if tr is None:
                    f = stats['fails'][-1] if stats['fails'] else None
                    print('zeta', zw, 'sg', sg, 's', s, 'FAIL evals', stats['evals'], 'last', str(f)[:400])
                else:
                    print('zeta', zw, 'sg', sg, 's', s, 'OK leaves', tree_size(tr), 'evals', stats['evals'])
                sys.stdout.flush()


if __name__ == '__main__':
    main()
