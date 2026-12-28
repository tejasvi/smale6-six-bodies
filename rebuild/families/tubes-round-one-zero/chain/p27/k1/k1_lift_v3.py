import json
import math
import os
import sys
import time

os.environ.setdefault('CSC_EXE', '@ROOT@/p03/bin/cscore_v5_bundle.sh')
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import k1_twin_v4 as K

sys.path.insert(0, '@ROOT@/p03/py')
import csgen_c_v2 as CS
CS.install()
TV = CS.CG.TV
sys.path.insert(0, '@ROOT@/p14/mixk/py')
import leanprog_v1 as LP
import mixcore_twin_v4 as C_
import mixtm4_twin_v1 as T_
_M = '@ROOT@/p17/lean/MixHoTM/'
PRG = LP.read_prog(_M + 'RowsFM1.lean')
G, mp = K.G, K.mp
_K = {}


def centre(r):
    o, W = r['orders'], int(r['kit']['W'])
    if W not in _K:
        _K[W] = [T_.mk_kit(g, 64, W) for g in range(max(o.values()) + 1)]
    Ks = _K[W]
    pr, ou = PRG
    iv = lambda q: [int(v) for v in q]
    X, _ = C_.newton(Ks, 3, 6, o['cdeg'], o['ydeg'], iv(r['box']['pc']), iv(r['box']['h']), [tuple(iv(v)) for v in r['seed']['x0']],
                     [[tuple(iv(v)) for v in y] for y in r['seed']['Y0']], pr, ou)
    KC = Ks[o['cdeg']]
    ms = T_.monos(o['cdeg'])

    def dg(x):
        d = T_.digits(KC, x)
        return [int(v) for v in d] if isinstance(d, (list, tuple)) else [int(d.get(m, 0)) for m in ms]
    return [[dg(z[0]), dg(z[1])] for z in X[:6]]


def width(KM, O, env, sgn):
    base = G.dfm_steps(sgn) + K.E5T.en_base(G, sgn)
    best, mw = 1e99, 1e99
    for rf in (True, False):
        R = G.run9(KM, O, env, base + K.ph_steps(1 << 78, 1 << 40, 1 << 90, True, rf))
        if R is None:
            continue
        k, lam, sg, c, r = K.best_mu(KM, O, *R)
        if c != 0:
            best = min(best, float(r / abs(c)))
        if mw == 1e99:
            cr, ci, ee, rr, ri = G.hd_of(KM, O, R[2], R[1], 27)
            mw = float(mp.mpf(ri) / abs(mp.mpf(ci))) if ci != 0 else 1e99
    return best, mw


def leaf_of(KM, O, env, path, sgn, kinds, st):
    info = {}
    for kd in kinds:
        info = {}
        if kd == 'm':
            t = G.try_m(KM, O, env, path, sgn)
        elif kd == 'l':
            t = G.try_l(KM, O, env, path, sgn)
        else:
            t = K.try_k1(KM, O, env, path, sgn, info)
        if t:
            st['n_' + kd] = st.get('n_' + kd, 0) + 1
            if kd == '1':
                st['mg'] = min(st['mg'], info['margin'])
            return t, info
    return None, info


def pick_axis(KM, O, env, sgn, allowed):
    best = None
    for ax in allowed:
        s = 0.0
        for h in (False, True):
            p, m = width(KM, O, [G.RT.cres(KM, ax, h, z) for z in env], sgn)
            v = min(p, m)
            s += math.log2(max(1.0, v)) + 0.3 * min(v, 1.0)
        if best is None or s < best[0]:
            best = (s, ax)
    return best[1]


class Stop(Exception):
    pass


def inner(KM, O, env, path, sgn, kinds, st, maxi, tend):
    st['nodes'] += 1
    t, info = leaf_of(KM, O, env, path, sgn, kinds, st)
    if t:
        return '.leaf', [t]
    if len(path) >= maxi or time.time() > tend:
        raise Stop('%s | %s' % (''.join('%d%s' % (a, '+' if b else '-') for a, b in path), info.get('why', '')))
    ax = pick_axis(KM, O, env, sgn, (0, 1, 2))
    lo = inner(KM, O, [G.RT.cres(KM, ax, False, z) for z in env], path + [[ax, False]], sgn, kinds, st, maxi, tend)
    hi = inner(KM, O, [G.RT.cres(KM, ax, True, z) for z in env], path + [[ax, True]], sgn, kinds, st, maxi, tend)
    return '(.node %d %s %s)' % (ax, lo[0], hi[0]), lo[1] + hi[1]


def main():
    rec = K.read_rec(sys.argv[1])
    lift, out = sys.argv[2], sys.argv[3]
    do = int(sys.argv[4]) if len(sys.argv) > 4 else 4
    di = int(sys.argv[5]) if len(sys.argv) > 5 else 7
    start = [(int(s[0]), s[1] == '+') for s in sys.argv[6].split(',')] if len(sys.argv) > 6 and sys.argv[6] not in ('', '-') else []
    kinds = sys.argv[7] if len(sys.argv) > 7 else 'ml1'
    lim, mopn = float(os.environ.get('K1_SECS', '1e9')), int(os.environ.get('K1_OPN', '1'))
    sgn = 1 if lift == 'A' else -1
    rec.setdefault('orders', dict(gR=12, gM=7, cdeg=8, ydeg=4))
    rec.setdefault('kit', dict(S=64, W=192))
    rec.setdefault('cls', 'mix1')
    W = int(rec['kit']['W'])
    t0 = time.time()
    if 'centre' not in rec:
        rec['centre'] = centre(rec)
    par = TV.Parent(rec)
    pieces, opn, st = [], [], dict(nodes=0, mg=1e99)
    todo = [start]
    fs = lambda p: ''.join('%d%s' % (a, '+' if b else '-') for a, b in p)
    while todo and len(opn) < mopn:
        path = todo.pop()
        if time.time() - t0 > lim:
            opn.append([path, 'time limit'])
            break
        st['nodes'] += 1
        r = par.node(path).get('record') if path else {k: rec[k] for k in ('box', 'seed', 'radii')}
        if r is None:
            st['norec'] = st.get('norec', 0) + 1
            if len(path) >= do:
                opn.append([path, 'no record'])
                continue
            ax = len(path) % 3
        else:
            KM, O, env = K.rec_env(r, W)
            leaf, info = leaf_of(KM, O, env, [], sgn, kinds, st)
            tr = ('.leaf', [leaf]) if leaf else None
            if tr is None and len(path) >= do:
                try:
                    st['nodes'] -= 1
                    tr = inner(KM, O, env, [], sgn, kinds, st, di, t0 + lim)
                except Stop as ex:
                    opn.append([path, 'inner ' + str(ex)])
                    continue
            if tr is not None:
                pieces.append(dict(path=[[a, bool(b)] for a, b in path], rec={k: r[k] for k in ('box', 'seed', 'radii')}, tree=tr[0], leaves=tr[1]))
                if os.environ.get('K1_VERB'):
                    print('piece', fs(path), 'leaves', len(tr[1]), 'todo', len(todo), 'nodes', st['nodes'], 'secs %.0f' % (time.time() - t0), flush=True)
                continue
            ok_ax = [a for a in (0, 1, 2) if int(r['box']['h'][a]) % 2 == 0]
            if not ok_ax:
                opn.append([path, 'no dyadic half'])
                continue
            ax = pick_axis(KM, O, env, sgn, ok_ax)
            if os.environ.get('K1_VERB'):
                print('split', fs(path), 'axis', ax, info.get('why', '')[:140], flush=True)
        todo += [path + [(ax, True)], path + [(ax, False)]]
    ok = not opn
    nl = sum(len(p['leaves']) for p in pieces)
    row = dict(id=rec['id'], lift=lift, module=rec.get('module'), cert=rec.get('cert'), W=W, ok=ok, start=[[a, bool(b)] for a, b in start], n=len(pieces), n_leaves=nl,
               stats=st, open=[[fs(p), w] for p, w in opn], left=len(todo), secs=round(time.time() - t0, 1), pieces=pieces)
    with open(out, 'a') as g:
        g.write(json.dumps(row) + '\n')
    print(rec['id'], lift, 'CLOSED' if ok else 'OPEN', 'pieces', len(pieces), 'leaves', nl, {k: (round(v, 2) if isinstance(v, float) else v) for k, v in st.items()},
          'left', len(todo), 'secs', row['secs'], '; '.join('%s: %s' % (fs(p), w[:170]) for p, w in opn[:2]), flush=True)


if __name__ == '__main__':
    main()
