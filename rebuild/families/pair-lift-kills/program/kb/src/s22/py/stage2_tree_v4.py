#!/usr/bin/env python3
""
import json
import sys
import time

sys.path.insert(0, '@KIT@/kb/src/s22/py')
import stage2_twin_v3 as S2  # noqa: E402

H, G, T, C, CE, RT = S2.H, S2.G, S2.T, S2.C, S2.CE, S2.RT
import mpmath as mp  # noqa: E402
import numpy as np  # noqa: E402


def kills(kA, kB, lift):
    k = kA if lift == 'A' else kB
    return k in ('t1', 'mu')


class Parent:
    def __init__(self, rec):
        self.rec = rec
        o = rec['orders']
        self.cfg = (o['cdeg'], o['ydeg'], o['gR'], o['gM'])
        # older census records (prod3 before the kit field) were made at the default twin width 160 (192 only when forced / pole)
        self.KW = int((rec.get('kit') or {}).get('W', 160))
        self.kit_guess = 'kit' not in rec
        self.pc, self.h = rec['box']['pc'], rec['box']['h']
        self.rRp, self.rIp = rec['radii']['rR'], rec['radii']['rI']
        Ks = H.kits(max(self.cfg), self.KW)
        self.KR, self.KC = Ks[self.cfg[2]], Ks[self.cfg[0]]
        Xp = [(T.encode(self.KC, z[0]), T.encode(self.KC, z[1])) for z in rec['centre'][:6]]
        self.PR = CE.xR(self.KR, self.KC, Xp)
        self.monos = T.monos(self.cfg[0])
        self.cs = G.ChartSet(rec['cls'])
        self.cid = rec["chart"].split("_")[0]
        self.ch = self.cs.get(self.cid)[0]

    def node(self, path):
        sp_ = S2.subPar(path, self.pc, self.h)
        if sp_ is None:
            return dict(path=path, parB=False)
        pcs, hs = sp_
        uc = [(pcs[t] - self.pc[t]) / self.h[t] for t in range(3)]
        X0 = []
        for z in self.rec['centre'][:6]:
            vr = sum(d * uc[0] ** m[0] * uc[1] ** m[1] * uc[2] ** m[2] for d, m in zip(z[0], self.monos)) / S2.ONE
            vi = sum(d * uc[0] ** m[0] * uc[1] ** m[1] * uc[2] ** m[2] for d, m in zip(z[1], self.monos)) / S2.ONE
            X0.append(complex(vr, vi))
        try:
            xb = np.array([complex(z) for z in G.refine(self.ch, np.array(X0, dtype=complex), [mp.mpf(v) / S2.ONE for v in pcs])],
                          dtype=complex)
            res = S2.twin64(self.cs, self.cid, self.rec['cls'], xb, pcs, hs, self.cfg, self.KW)
        except Exception as ex:  # noqa: BLE001
            return dict(path=path, parB=True, twin_ok=False, err=repr(ex)[:100])
        if not res.get('ok'):
            return dict(path=path, parB=True, twin_ok=False, worst=res.get('worst'))
        Q = CE.xR(self.KR, res['Ks'][self.cfg[0]], res['X'])
        okc = True
        for j in range(6):
            z = self.PR[j]
            for a, hi in path:
                z = RT.cres(self.KR, a, hi, z)
            Dz = T.csub(self.KR, z, Q[j])
            if not (T.mag1(self.KR, Dz[0]) + res['rR'][j] <= self.rRp[j] and T.mag1(self.KR, Dz[1]) + res['rI'][j] <= self.rIp[j]):
                okc = False
                break
        ps = ','.join('%d%s' % (a, '+' if hi else '-') for a, hi in path)
        record = dict(id=self.rec['id'] + '_s2_' + ps.replace(',', '').replace('+', 'p').replace('-', 'm'), cls=self.rec['cls'],
                      chart=self.rec['chart'], domain=self.rec.get('domain'), parent=self.rec['id'], path=ps, box=dict(pc=pcs, h=hs),
                      seed=dict(x0=[list(v) for v in res['x0']], Y0=[[list(v) for v in row] for row in res['y0']]),
                      orders=self.rec['orders'], radii=dict(rR=res['rR'], rI=res['rI']), centre=res['centre'], hulls=res['hulls'],
                      kA=res['kill']['kA'], kB=res['kill']['kB'], kill_how=res['kill']['how'],
                      kill_margin=(None if res['margins'] is None else {k: round(v, 4) for k, v in res['margins'].items()}),
                      prog_sha16=dict(rows=res['psha'], kill=res['ksha']), kit=dict(S=64, W=self.KW), twin_ratio=round(res['worst'], 4),
                      twin_pfail=res['pfail'], check='checkE', parB=True, contB=okc, flags=res.get('flags'), bridge=res.get("bridge"), kill_scale=res.get("kscale"))
        return dict(path=path, parB=True, twin_ok=True, contB=okc, kA=res['kill']['kA'], kB=res['kill']['kB'],
                    how=res['kill']['how'], margin=(None if res['margins'] is None else {k: round(v, 3) for k, v in res['margins'].items()}),
                    record=record)


def tree(par, lift, sdepth, fulldepth):
    nodes, closed_leaves, open_leaves = 0, [], []
    frontier = [[]]
    maxd = 0
    for d in range(sdepth + fulldepth):
        steps = [[(2, True)], [(2, False)]] if d < sdepth else [[(0, a), (1, b), (2, c)] for a in (True, False) for b in (True, False)
                                                                for c in (True, False)]
        nxt = []
        for p in frontier:
            for st in steps:
                q = p + st
                nd = par.node(q)
                nodes += 1
                if nd.get('parB') and nd.get('twin_ok') and nd.get('contB') and kills(nd['kA'], nd['kB'], lift):
                    closed_leaves.append(nd)
                    maxd = max(maxd, d + 1)
                else:
                    nxt.append(q)
                    if d == sdepth + fulldepth - 1:
                        open_leaves.append(nd)
        frontier = nxt
        if not frontier:
            break
    for nd in open_leaves:
        nd.pop('record', None)
    return dict(closed=not frontier, nodes=nodes, depth=maxd if not frontier else None, n_closed_leaves=len(closed_leaves),
                n_open=len(frontier), open_leaves=open_leaves[:8], _leaf_records=[nd['record'] for nd in closed_leaves] if not frontier else [])


def main():
    liftsf, outf = sys.argv[1], sys.argv[2]
    nmax = int(sys.argv[3]) if len(sys.argv) > 3 else 10 ** 9
    sdepth = int(sys.argv[4]) if len(sys.argv) > 4 else 3
    fulldepth = int(sys.argv[5]) if len(sys.argv) > 5 else 1
    skip = int(sys.argv[6]) if len(sys.argv) > 6 else 0
    step = int(sys.argv[7]) if len(sys.argv) > 7 else 1
    lines = [ln.split() for ln in open(liftsf).read().splitlines() if ln.strip()]
    fo = open(outf, 'w')
    fcert = open(outf + '.certs.jsonl', 'w')
    cache = {}
    done = 0
    for n in range(skip, len(lines), step):
        if done >= nmax:
            break
        f, idx, lift = lines[n][0], int(lines[n][1]), lines[n][2]
        t0 = time.process_time()
        if f not in cache:
            cache.clear()
            cache[f] = open(f).read().splitlines()
        rec = json.loads(cache[f][1 + idx])
        out = dict(n=n, file=f, idx=idx, lift=lift, cert=rec['id'], chart=rec['chart'], levels=rec.get('levels'),
                   parent_kill=[rec['kA'], rec['kB'], rec.get('kill_how')], parent_margin=rec.get('kill_margin'))
        if kills(rec['kA'], rec['kB'], lift):
            out.update(status='parent_dead')
        elif rec["chart"].startswith("pole"):
            out.update(status='skip_chart')
        else:
            try:
                par = Parent(rec)
                out.update(kit_W=par.KW, kit_guess=par.kit_guess)
                tr = tree(par, lift, sdepth, fulldepth)
                leaf_records = tr.pop('_leaf_records')
                out.update(status='tree', **tr)
                for lr in leaf_records:
                    lr.update(parent_file=f, parent_idx=idx, lift=lift)
                    fcert.write(json.dumps(lr) + '\n')
                fcert.flush()
            except Exception as ex:  # noqa: BLE001
                out.update(status='error', err=repr(ex)[:160])
        out['cpu_s'] = round(time.process_time() - t0, 2)
        fo.write(json.dumps(out) + '\n')
        fo.flush()
        done += 1
        print(n, rec['id'][-36:], lift, out['status'], out.get('closed'), out.get('depth'), out.get('nodes'), '%.1fs' % out['cpu_s'],
              flush=True)
    fo.close()
    fcert.close()


if __name__ == '__main__':
    main()
