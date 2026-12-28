import json
import os
import sys
import time
_a = list(sys.argv)
sys.argv = [sys.argv[0], 'x', 'x', '0', '0', 'NONE']
sys.path.insert(0, '@ROOT@/p09/py')
import ds_thin_search_v3 as S
import ds_pole_parts_v3 as PP
import ds_pole_mparts_v3 as MP
sys.argv = _a
import numpy as np
PC, G = S.PC, S.G
T, C, E, IT, Q, RT, ints, Z = PP.T, PP.C, PP.E, PP.IT, PP.Q, PP.RT, PP.ints, PP.Z
RPC, MD2 = float(os.environ.get('PP_RPC', '1e-8')), int(os.environ.get('PP_MD2', '2'))


class Parent:
    def __init__(self, r):
        self.Ks = [T.mk_kit(g, 64, 192) for g in range(13)]
        Ks = self.Ks
        self.pc, self.h = ints(r['box']['pc']), ints(r['box']['h'])
        o = r['orders']
        X, _ = C.newton(Ks, 3, 6, o['cdeg'], o['ydeg'], self.pc, self.h, [tuple(ints(w)) for w in r['seed']['x0']], [[tuple(ints(w)) for w in rr] for rr in r['seed']['Y0']], PP.prR, PP.ouR)
        self.D = [(T.digits(Ks[8], x[0]), T.digits(Ks[8], x[1])) for x in X]
        self.xR = E.xR(Ks[12], Ks[8], X)
        self.rad = ints(r['radii']['rR']) + ints(r['radii']['rI'])


def try_fac(P, path):
    b = PP.sub_box(P.pc, P.h, path)
    if b is None:
        return None, 'odd', None
    pcs, hs = b
    Ks, u = P.Ks, PP.centre_of(path)
    par = [v / Z for v in pcs]
    x = np.array([sum(complex(a[t], c[t]) / Z * u[0] ** t[0] * u[1] ** t[1] * u[2] ** t[2] for t in a) for a, c in P.D])
    for _ in range(8):
        f, J = Q.fval(par + list(x), PP.prR, PP.ouR)
        x = x - np.linalg.solve(J, f)
    f, J = Q.fval(par + list(x), PP.prR, PP.ouR)
    Yi = np.linalg.inv(J)
    x0 = [(int(round(v.real * Z)), int(round(v.imag * Z))) for v in x]
    y0 = [[(int(round(v.real * Z)), int(round(v.imag * Z))) for v in w] for w in Yi]
    KR, KC = Ks[12], Ks[8]
    X, _Y = C.newton(Ks, 3, 6, 8, 4, pcs, hs, x0, y0, PP.prR, PP.ouR)
    ch = [0., 0., 0.]
    for j in range(6):
        dr, di = T.digits(KC, X[j][0]), T.digits(KC, X[j][1])
        c0 = abs(complex(dr[(0, 0, 0)], di[(0, 0, 0)])) or 1.
        for a in range(3):
            e = tuple(1 if k == a else 0 for k in range(3))
            ch[a] = max(ch[a], abs(complex(dr[e], di[e])) / c0)
    try:
        ok, rad, _A, _it = Q.radii(Ks, PP.O, pcs, hs, x0, y0, PP.prR, PP.ouR)
    except (OverflowError, ZeroDivisionError, ValueError) as ex:
        return None, 'tight ' + type(ex).__name__, ch
    if not ok:
        return None, 'tight', ch
    xs = E.xR(KR, KC, X)
    for j in range(6):
        z = P.xR[j]
        for a, hi in path:
            z = RT.cres(KR, a, bool(hi), z)
        for w in (0, 1):
            d0, d1 = T.digits(KR, z[w]), T.digits(KR, xs[j][w])
            dist = sum(abs(d0.get(t, 0) - d1.get(t, 0)) for t in set(d0) | set(d1)) + z[w].e + xs[j][w].e
            if dist + rad[j + 6 * w] > P.rad[j + 6 * w]:
                return None, 'contain', ch
    return dict(path=[[a, int(bool(hi))] for a, hi in path], box=dict(pc=pcs, h=hs), seed=dict(x0=[list(v) for v in x0], Y0=[[list(v) for v in w] for w in y0]),
                radii=dict(rR=rad[:6], rI=rad[6:]), orders=PP.O, kit=dict(S=64, W=192)), 'ok', ch


def main():
    recf, lstf, outf, row, maxd, md, secs = _a[1], _a[2], _a[3], int(_a[4]), int(_a[5]), int(_a[6]), float(_a[7])
    q = [ln.rstrip('\n').split('\t') for ln in open(lstf)][row]
    cid, lf = q[3], q[4]
    rec = next(r for r in map(json.loads, open(recf)) if r['id'] == cid)
    t0 = time.time()
    P = Parent(rec)
    sgn = 1 if lf == 'A' else -1
    out = open(outf, 'w')
    done, why, openp, stack, nl, nk, dep, vol = 0, {}, [], [()], 0, {}, {}, 0.0
    while stack:
        path = stack.pop()
        if time.time() - t0 > secs:
            openp.append((path, 'time'))
            continue
        r, w, ch = try_fac(P, path)
        order = sorted(range(3), key=lambda a: -ch[a]) if ch else [2, 0, 1]
        nxt = next((a for a in order if PP.sub_box(P.pc, P.h, path + ((a, 0),)) is not None), None)
        last = nxt is None or len(path) >= maxd
        if r is not None:
            rr = max(max(int(a), int(b)) / abs(complex(int(c[0]), int(c[1]))) for a, b, c in zip(r['radii']['rR'], r['radii']['rI'], r['seed']['x0']))
            r['id'], r['rrel'] = cid + '#P' + ','.join('%d%s' % (a, '-+'[hi]) for a, hi in path), rr
            KM, O, env = G.root_env(PC.rec_of(r), G.kits(64, 192))
            st = dict(n=0)
            t = MP.mtree(KM, O, env, sgn, order, ('m',), md, st)
            if t is None and (last or rr <= RPC):
                t = MP.mtree(KM, O, env, sgn, order, ('m', 'pc'), MD2 if not last else 3, st)
            if t is not None:
                r['census_id'], r['lift'], r['trees'] = cid, lf, {lf: dict(tree=t[0], leaves=t[1], st=st)}
                out.write(json.dumps(r) + '\n')
                out.flush()
                done += 1
                nl += len(t[1])
                vol += 2.0 ** -len(path)
                dep[len(path)] = dep.get(len(path), 0) + 1
                for x in t[1]:
                    k = x[1:x.index(' ')]
                    nk[k] = nk.get(k, 0) + 1
                continue
            w = 'leaf r%.0e' % rr
        why[w.split(' r')[0]] = why.get(w.split(' r')[0], 0) + 1
        if last:
            openp.append((path, w))
            continue
        stack += [path + ((nxt, 1),), path + ((nxt, 0),)]
    print(row, cid, lf, 'CLOSED' if not openp else 'OPEN', 'parts', done, 'open', len(openp), 'volume %.4f' % vol, 'leaves', nl, nk, 'cuts', sorted(dep.items()), 'why', why, 'secs %.0f' % (time.time() - t0),
          'openlist', ['%s:%s' % (','.join('%d%s' % (a, '-+'[hi]) for a, hi in p_), w_) for p_, w_ in openp[:4]], flush=True)


if __name__ == '__main__':
    main()
