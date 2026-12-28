import json
import sys
import time
sys.path.insert(0, '@ROOT@/p29/fast')
sys.path.insert(0, '@ROOT@/p09/py')
sys.path.insert(0, '@ROOT@/p09/py/vendor')
sys.path.insert(0, '@ROOT@/p21/py')
import ds_pf_incl_twin_v1 as IT
import ds_pf_incl3_twin_v1 as I3
import ds_pf_wide_v4 as W4
import ds_polefac_gen_v5 as G5
import restr_twin_v1 as RT
import pole_to_fac_v1 as PF
import refit_fac_v2 as Q
import numpy as np
KI, T, C, E = IT.KI, IT.T, IT.C, IT.E
Z = 2. ** 64
prR, ouR = Q.RW['factored_mix1']
O = dict(cdeg=8, ydeg=4, gR=12, gM=7)
import os
RMAX = float(os.environ.get("PP_RMAX", "0"))


def ints(v):
    return [int(x) for x in v]


def sub_box(pc, h, path):
    pc, h = list(pc), list(h)
    for a, hi in path:
        if h[a] % 2:
            return None
        h[a] //= 2
        pc[a] += h[a] if hi else -h[a]
    return pc, h


def centre_of(path):
    u = [0., 0., 0.]
    for a, hi in reversed(path):
        u[a] = (u[a] + (1 if hi else -1)) / 2
    return u


def try_part(P, path):
    b = sub_box(P['pc3'], P['h3'], path)
    if b is None:
        return None, 'odd', None
    pcs, hs = b
    u = centre_of(path)
    par = [v / Z for v in pcs]
    z = [sum(complex(a[t], c[t]) / Z * u[0] ** t[0] * u[1] ** t[1] * u[2] ** t[2] for t in a) for a, c in P['D']]
    a2, d25, d35, d12, d13, d23 = PF.plain(par[0], par[1], par[2], P['te'], P['sg'], z)
    x = np.array([a2, d25, d35, d12 / d25, d13 / d35, d23 / (d25 * d35)])
    for _ in range(8):
        f, J = Q.fval(par + list(x), prR, ouR)
        x = x - np.linalg.solve(J, f)
    f, J = Q.fval(par + list(x), prR, ouR)
    Yi = np.linalg.inv(J)
    x0 = [(int(round(v.real * Z)), int(round(v.imag * Z))) for v in x]
    y0 = [[(int(round(v.real * Z)), int(round(v.imag * Z))) for v in w] for w in Yi]
    Ks = P['Ks']
    KR, KM, KC, KY, KI_ = Ks[12], Ks[7], Ks[8], Ks[4], Ks[12]
    X, Y = C.newton(Ks, 3, 6, 8, 4, pcs, hs, x0, y0, prR, ouR)
    ch = [0., 0., 0.]
    for j in range(6):
        dr, di = T.digits(KC, X[j][0]), T.digits(KC, X[j][1])
        c0 = abs(complex(dr[(0, 0, 0)], di[(0, 0, 0)])) or 1.
        for a in range(3):
            e = tuple(1 if k == a else 0 for k in range(3))
            ch[a] = max(ch[a], abs(complex(dr[e], di[e])) / c0)
    try:
        ok, rad, _A, _it = Q.radii(Ks, O, pcs, hs, x0, y0, prR, ouR)
    except (OverflowError, ZeroDivisionError, ValueError) as ex:
        return None, 'tight ' + type(ex).__name__, ch
    if not ok:
        return None, 'tight', ch
    rrel = max(max(rad[j], rad[j + 6]) / abs(complex(x0[j][0], x0[j][1])) for j in range(6))
    if RMAX > 0 and rrel > RMAX:
        return None, "radius", ch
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
    wide = [max(rad[a], int(1.25 * d[a % 6]) + 2) for a in range(12)]
    ok = False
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


def main():
    polef, outf, sel, maxd, secs = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4]), float(sys.argv[5])
    out = open(outf, 'w')
    Ks = [T.mk_kit(g, 64, 192) for g in range(13)]
    for i, ln in enumerate(open(polef)):
        if sel != 'ALL':
            if '/' in sel:
                k, n = ints(sel.split('/'))
                if i % n != k:
                    continue
            elif str(i) not in sel.split(','):
                continue
        p = json.loads(ln)
        t0 = time.time()
        pcP, hP = ints(p['box']['pc']), ints(p['box']['h'])
        XP, _ = C.newton(Ks, 5, 6, 8, 4, pcP, hP, [tuple(ints(w)) for w in p['seed']['x0']], [[tuple(ints(w)) for w in r] for r in p['seed']['Y0']], IT.PRP, IT.OUP)
        envP = E.envMof(Ks[12], Ks[12], 6, pcP, hP, ints(p['radii']['rR']), ints(p['radii']['rI']), E.xR(Ks[12], Ks[8], XP))
        P = dict(pc3=pcP[:3], h3=hP[:3], te=pcP[3] // 2 ** 64, sg=pcP[4] // 2 ** 64, Ks=Ks, envP=envP,
                 D=[(T.digits(Ks[8], x[0]), T.digits(Ks[8], x[1])) for x in XP])
        pre = [int(c) for c in os.environ.get("PP_PRE", "")]
        k_, n_ = ints(os.environ.get("PP_SHARE", "0/1").split("/"))
        starts = [tuple((a, (m >> j) & 1) for j, a in enumerate(pre)) for m in range(2 ** len(pre))]
        done, why, openp, stack = 0, {}, [], [q for j, q in enumerate(starts) if j % n_ == k_]
        while stack:
            path = stack.pop()
            if time.time() - t0 > secs:
                openp.append(path)
                continue
            r, w, ch = try_part(P, path)
            if r is not None:
                r['id'] = p['id'] + '#P' + ','.join('%d%s' % (a, '-+'[hi]) for a, hi in path)
                r['census_id'] = p['id']
                out.write(json.dumps(r) + '\n')
                done += 1
                continue
            why[w] = why.get(w, 0) + 1
            if ch is None or len(path) >= maxd:
                openp.append(path)
                continue
            for a in sorted(range(3), key=lambda k_: -ch[k_]):
                if sub_box(P['pc3'], P['h3'], path + ((a, 0),)) is not None:
                    break
            else:
                openp.append(path)
                continue
            stack += [path + ((a, 1),), path + ((a, 0),)]
        out.flush()
        print(i, p['id'], 'PARTS', done, 'open', len(openp), 'why', why, 'secs %.0f' % (time.time() - t0),
              'open', [','.join('%d%s' % (a, '-+'[hi]) for a, hi in q) for q in openp[:4]], flush=True)


if __name__ == '__main__':
    main()
