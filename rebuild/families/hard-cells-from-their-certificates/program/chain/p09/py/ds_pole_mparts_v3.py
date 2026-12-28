import json
import os
import sys
import time
_a = list(sys.argv)
sys.argv = [sys.argv[0], 'x', 'x', '0', '0', 'NONE']
sys.path.insert(0, '@ROOT@/p09/py')
import ds_thin_search_v3 as S
import ds_pole_parts_v3 as PP
sys.argv = _a
PC, G = S.PC, S.G
RPC = float(os.environ.get('PP_RPC', '1e-8'))
MD2 = int(os.environ.get('PP_MD2', '2'))
T, C, E, IT, ints = PP.T, PP.C, PP.E, PP.IT, PP.ints


def mtree(KM, O, env, sgn, axes, kinds, maxd, st, path=()):
    st['n'] += 1
    for k in kinds:
        tx = S.tryk(k, KM, O, env, path, sgn, {})
        if tx:
            st[k] = st.get(k, 0) + 1
            return '.leaf', [tx]
    if len(path) >= maxd:
        return None
    ax = axes[len(path) % len(axes)]
    r0 = mtree(KM, O, [G.RT.cres(KM, ax, False, z) for z in env], sgn, axes, kinds, maxd, st, path + ((ax, False),))
    if r0 is None:
        return None
    r1 = mtree(KM, O, [G.RT.cres(KM, ax, True, z) for z in env], sgn, axes, kinds, maxd, st, path + ((ax, True),))
    if r1 is None:
        return None
    return '(.node %d %s %s)' % (ax, r0[0], r1[0]), r0[1] + r1[1]


def main():
    polef, outf, sel, maxd, md, secs = _a[1], _a[2], _a[3], int(_a[4]), int(_a[5]), float(_a[6])
    out = open(outf, 'w')
    Ks = [T.mk_kit(g, 64, 192) for g in range(13)]
    for i, ln in enumerate(open(polef)):
        if sel != 'ALL' and str(i) not in sel.split(','):
            continue
        p = json.loads(ln)
        t0 = time.time()
        pcP, hP = ints(p['box']['pc']), ints(p['box']['h'])
        XP, _ = C.newton(Ks, 5, 6, 8, 4, pcP, hP, [tuple(ints(w)) for w in p['seed']['x0']], [[tuple(ints(w)) for w in r] for r in p['seed']['Y0']], IT.PRP, IT.OUP)
        envP = E.envMof(Ks[12], Ks[12], 6, pcP, hP, ints(p['radii']['rR']), ints(p['radii']['rI']), E.xR(Ks[12], Ks[8], XP))
        P = dict(pc3=pcP[:3], h3=hP[:3], te=pcP[3] // 2 ** 64, sg=pcP[4] // 2 ** 64, Ks=Ks, envP=envP, D=[(T.digits(Ks[8], x[0]), T.digits(Ks[8], x[1])) for x in XP])
        pre = [int(c) for c in os.environ.get('PP_PRE', '')]
        k_, n_ = ints(os.environ.get('PP_SHARE', '0/1').split('/'))
        starts = [tuple((a, (m >> j) & 1) for j, a in enumerate(pre)) for m in range(2 ** len(pre))]
        if os.environ.get('PP_STARTS'):
            starts = [tuple((a, b) for a, b in q) for q in json.load(open(os.environ['PP_STARTS']))]
        done, why, openp, stack, nl, nk, dep = 0, {}, [], [q for j, q in enumerate(starts) if j % n_ == k_], [0, 0], {}, {}
        while stack:
            path = stack.pop()
            if time.time() - t0 > secs:
                openp.append((path, 'time'))
                continue
            r, w, ch = PP.try_part(P, path)
            order = sorted(range(3), key=lambda q_: -ch[q_]) if ch else [2, 0, 1]
            nxt = next((a for a in order if PP.sub_box(P['pc3'], P['h3'], path + ((a, 0),)) is not None), None)
            last = nxt is None or len(path) >= maxd
            if r is not None:
                r['id'] = p['id'] + '#P' + ','.join('%d%s' % (a, '-+'[hi]) for a, hi in path)
                KM, O, env = G.root_env(PC.rec_of(r), G.kits(64, 192))
                rr = max(max(int(a), int(b)) / abs(complex(int(c[0]), int(c[1]))) for a, b, c in zip(r['radii']['rR'], r['radii']['rI'], r['seed']['x0']))
                r['rrel'] = rr
                tr = {}
                for lf in 'AB':
                    st = dict(n=0)
                    q = mtree(KM, O, env, 1 if lf == 'A' else -1, order, ('m',), md, st)
                    if q is None and (last or rr <= RPC):
                        q = mtree(KM, O, env, 1 if lf == 'A' else -1, order, ('m', 'pc'), MD2 if not last else 3, st)
                    if q is None:
                        w = 'lift ' + lf
                        break
                    tr[lf] = dict(tree=q[0], leaves=q[1], st=st)
                if len(tr) == 2:
                    r['census_id'], r['trees'] = p['id'], tr
                    out.write(json.dumps(r) + '\n')
                    out.flush()
                    done += 1
                    dep[len(path)] = dep.get(len(path), 0) + 1
                    for j, lf in enumerate('AB'):
                        nl[j] += len(tr[lf]['leaves'])
                        for k in ('m', 'ps', 'pc'):
                            nk[k] = nk.get(k, 0) + tr[lf]['st'].get(k, 0)
                    continue
            why[w] = why.get(w, 0) + 1
            if last:
                openp.append((path, w))
                continue
            stack += [path + ((nxt, 1),), path + ((nxt, 0),)]
        print(i, p['id'], 'PARTS', done, 'open', len(openp), 'leaves A %d B %d' % tuple(nl), 'tried', nk, 'cuts', sorted(dep.items()), 'why', why, 'secs %.0f' % (time.time() - t0),
              'openlist', ['%s:%s' % (','.join('%d%s' % (a, '-+'[hi]) for a, hi in q), w) for q, w in openp[:6]], flush=True)


if __name__ == '__main__':
    main()
