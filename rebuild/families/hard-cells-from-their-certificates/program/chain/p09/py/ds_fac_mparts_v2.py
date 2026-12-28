import json
import os
import sys
import time
_a = list(sys.argv)
sys.argv = [sys.argv[0], 'x', 'x', 'x', '0', '0', '0', '0']
sys.path.insert(0, '@ROOT@/p09/py')
import ds_fac_mparts_v1 as F
sys.argv = _a
S, PP, MP, PC, G, ints = F.S, F.PP, F.MP, F.PC, F.G, F.ints
RP, MD3, NODES = float(os.environ.get('PP_RP', '1e-9')), int(os.environ.get('PP_MD3', '11')), int(os.environ.get('PP_NODES', '260'))


class Stop(Exception):
    pass


def halves(KM, env, ax):
    return [[G.RT.cres(KM, ax, h, z) for z in env] for h in (False, True)]


def mix(KM, O, env, sgn, order, st, end, path=(), tx0=None):
    st['n'] += 1
    if st['n'] > NODES or time.time() > end:
        raise Stop('budget')
    p = [list(x) for x in path]
    tx = G.try_m(KM, O, env, p, sgn) if tx0 is None else tx0
    if tx:
        st['m'] += 1
        return '.leaf', [tx]
    if len(path) >= 1 or st['top']:
        tx = S.tryk('pc', KM, O, env, path, sgn, {})
        if tx:
            st['pc'] += 1
            return '.leaf', [tx]
    if len(path) >= MD3:
        raise Stop('depth')
    best = None
    for k in range(3):
        ax = order[(len(path) + k) % 3]
        hv = halves(KM, env, ax)
        t = [G.try_m(KM, O, e, p + [[ax, h]], sgn) or '' for e, h in zip(hv, (False, True))]
        c = sum(1 for x in t if x)
        if best is None or c > best[0]:
            best = (c, ax, hv, t)
        if c == 2:
            break
    _c, ax, hv, t = best
    r = [mix(KM, O, hv[i], sgn, order, st, end, path + ((ax, bool(i)),), t[i]) for i in (0, 1)]
    return '(.node %d %s %s)' % (ax, r[0][0], r[1][0]), r[0][1] + r[1][1]


def main():
    recf, lstf, outf, row, maxd, secs = _a[1], _a[2], _a[3], int(_a[4]), int(_a[5]), float(_a[6])
    q = [ln.rstrip('\n').split('\t') for ln in open(lstf)][row]
    cid, lf = q[3], q[4]
    rec = next(r for r in map(json.loads, open(recf)) if r['id'] == cid)
    t0 = time.time()
    P = F.Parent(rec)
    sgn = 1 if lf == 'A' else -1
    out = open(outf, 'w')
    pre = [int(c) for c in os.environ.get('PP_PRE', '')]
    k_, n_ = ints(os.environ.get('PP_SHARE', '0/1').split('/'))
    starts = [tuple((a, (m >> j) & 1) for j, a in enumerate(pre)) for m in range(2 ** len(pre))]
    stack = [s for j, s in enumerate(starts) if j % n_ == k_]
    done, why, openp, nl, nk, dep, vol = 0, {}, [], 0, {'m': 0, 'pc': 0}, {}, 0.0
    while stack:
        path = stack.pop()
        if time.time() - t0 > secs:
            openp.append((path, 'time'))
            continue
        r, w, ch = F.try_fac(P, path)
        order = sorted(range(3), key=lambda a: -ch[a]) if ch else [2, 0, 1]
        nxt = next((a for a in order if PP.sub_box(P.pc, P.h, path + ((a, 0),)) is not None), None)
        last = nxt is None or len(path) >= maxd
        if r is not None:
            rr = max(max(int(a), int(b)) / abs(complex(int(c[0]), int(c[1]))) for a, b, c in zip(r['radii']['rR'], r['radii']['rI'], r['seed']['x0']))
            r['id'], r['rrel'] = cid + '#P' + ','.join('%d%s' % (a, '-+'[hi]) for a, hi in path), rr
            KM, O, env = G.root_env(PC.rec_of(r), G.kits(64, 192))
            st, t = dict(n=0, m=0, pc=0, top=True), None
            if rr <= RP or last:
                try:
                    t = mix(KM, O, env, sgn, order, st, t0 + secs + 120)
                except Stop as ex:
                    w = str(ex)
            else:
                t = MP.mtree(KM, O, env, sgn, order, ('m',), 2, st)
                w = 'coarse'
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
        why[w] = why.get(w, 0) + 1
        if last:
            openp.append((path, w))
            continue
        stack += [path + ((nxt, 1),), path + ((nxt, 0),)]
    print(row, cid, lf, 'CLOSED' if not openp else 'OPEN', 'parts', done, 'open', len(openp), 'volume %.5f' % vol, 'leaves', nl, nk, 'cuts', sorted(dep.items()), 'why', why, 'secs %.0f' % (time.time() - t0),
          'openlist', ['%s:%s' % (','.join('%d%s' % (a, '-+'[hi]) for a, hi in p_), w_) for p_, w_ in openp[:4]], flush=True)


if __name__ == '__main__':
    main()
