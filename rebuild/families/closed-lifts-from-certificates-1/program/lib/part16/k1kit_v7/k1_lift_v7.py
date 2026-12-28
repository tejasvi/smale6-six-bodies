import json
import math
import os
import sys
import time

import numpy as np

os.environ.setdefault('CSC_EXE', __import__('os').environ['LIBROOT'] + '/part02/bin/cscore_v5_bundle.sh')
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import k1_twin_v7 as K

sys.path.insert(0, __import__('os').environ['LIBROOT'] + '/part02/py')
import csgen_c_v2 as CS
CS.install()
TV = CS.CG.TV
sys.path.insert(0, __import__('os').environ['LIBROOT'] + '/part08/mixk/py')
import leanprog_v1 as LP
import mixcore_twin_v4 as C_
import mixtm4_twin_v1 as T_
_M = __import__('os').environ['LIBROOT'] + '/part10/lean/MixHoTM/'
PRG = LP.read_prog(_M + 'RowsFM1.lean')
G, mp = K.G, K.mp
_K = {}
if os.environ.get('K1_FAST', '1') == '1':
    _T4 = sys.modules['mixtm4_twin_v1']
    if getattr(_T4, '_hoprod1_fast', False):
        sys.modules['twin_fast_v2'].uninstall(_T4)
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'fast5'))
    import tmfast_v5
    tmfast_v5.on()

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

def leaf_of(KM, O, env, path, sgn, kinds, st, node):
    info = {}
    for kd in kinds:
        info = {}
        if kd == 'm':
            t = G.try_m(KM, O, env, path, sgn)
        elif kd == 'l':
            t = G.try_l(KM, O, env, path, sgn)
        else:
            t = K.try_k1(KM, O, env, path, sgn, info, node=node)
        if t:
            st['n_' + kd] = st.get('n_' + kd, 0) + 1
            if kd == '1':
                st['mg'] = min(st['mg'], info['margin'])
            return t, info
    return None, info

_AX = {}

def axmask(KM):
    if 'm' not in _AX:
        ms = G.T.monos(KM.L.D)
        _AX['m'] = [np.array([t[a] > 0 for t in ms]) for a in range(3)]
    return _AX['m']

def relvar(KM, z):
    r = K.arr(KM, z)
    c = max(math.hypot(r[0][0], r[1][0]), 1e-300)
    q = np.hypot(r[0], r[1])
    return np.array([q[m].sum() for m in axmask(KM)]) / c, (q[1:].sum() + r[2] + r[3]) / c

def mass_closed(KM, z):
    m = K.arr(KM, z)
    return abs(m[1][0]) > np.abs(m[1][1:]).sum() + m[3] or -m[0][0] > np.abs(m[0][1:]).sum() + m[2]

def pick_axis(KM, O, env, sgn, node, info, allowed):
    ms = axmask(KM)
    s = np.zeros(3)
    if 'TM' in node:
        bv = sum(np.minimum(relvar(KM, z)[0], 1e3) for z in node['base'])
        bv = bv / max(bv.sum(), 1e-300)
        best = None
        for zT, zX in node['TM']:
            T, M = K.arr(KM, zT), K.arr(KM, zX)
            lam, w = K.best_width(T, M)
            if best is None or w < best[0]:
                q = np.abs(T[1] + lam * M[1])
                q[0] = 0
                r = q.sum() + T[3] + abs(lam) * M[3]
                best = (w, np.array([q[m].sum() for m in ms]) / max(r, 1e-300) + (T[3] + abs(lam) * M[3]) / max(r, 1e-300) * bv)
        w, v = best
        if w < 1 and 'ND' in node:
            g1 = np.log((1 - w + 0.5 * w * np.minimum(v, 1.0)) / (1 - w))
            g2 = np.zeros(3)
            for z, p in zip(node['ND'], (1.25, 1.25, 1.7)):
                va, rel = relvar(KM, z)
                g2 += p * np.log((1 + rel) / (1 + rel - 0.5 * np.minimum(va, rel)))
            s = (g1 + g2) / max((g1 + g2).max(), 1e-300)
        else:
            s = v
        for ax in allowed:
            s[ax] += sum(1.0 for h in (False, True) if mass_closed(KM, G.RT.cres(KM, ax, h, node['M'])))
    else:
        for i, k in enumerate(allowed):
            s[k] = -((node.get('depth', 0) + i) % 3)
    return max(allowed, key=lambda a: s[a])

class Stop(Exception):
    pass

def inner(KM, O, env, path, sgn, kinds, st, maxi, tend):
    st['nodes'] += 1
    node = dict(depth=len(path))
    t, info = leaf_of(KM, O, env, path, sgn, kinds, st, node)
    if t:
        return '.leaf', [t]
    if len(path) >= maxi or time.time() > tend:
        raise Stop('%s | %s' % (''.join('%d%s' % (a, '+' if b else '-') for a, b in path), info.get('why', '')))
    ax = pick_axis(KM, O, env, sgn, node, info, (0, 1, 2))
    lo = inner(KM, O, [G.RT.cres(KM, ax, False, z) for z in env], path + [[ax, False]], sgn, kinds, st, maxi, tend)
    hi = inner(KM, O, [G.RT.cres(KM, ax, True, z) for z in env], path + [[ax, True]], sgn, kinds, st, maxi, tend)
    return '(.node %d %s %s)' % (ax, lo[0], hi[0]), lo[1] + hi[1]

def main():
    rec = K.read_rec(sys.argv[1])
    lift, out = sys.argv[2], sys.argv[3]
    do = int(sys.argv[4]) if len(sys.argv) > 4 else 4
    di = int(sys.argv[5]) if len(sys.argv) > 5 else 7
    start = [(int(s[0]), s[1] == '+') for s in sys.argv[6].split(',')] if len(sys.argv) > 6 and sys.argv[6] not in ('', '-') else []
    kinds = sys.argv[7] if len(sys.argv) > 7 else 'm1'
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
            node = dict(depth=len(path))
            leaf, info = leaf_of(KM, O, env, [], sgn, kinds, st, node)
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
            ax = pick_axis(KM, O, env, sgn, node, info, ok_ax)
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
