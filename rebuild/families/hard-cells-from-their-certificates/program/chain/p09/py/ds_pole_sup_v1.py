import glob
import heapq
import json
import multiprocessing as mp
import os
import sys
import time
_a = list(sys.argv)
sys.argv = [sys.argv[0], 'x', 'x', 'x', '0', '0', '0', '0']
sys.path.insert(0, '@ROOT@/p09/py')
import ds_fac_mparts_v2 as F2
sys.argv = _a
F, S, PP, MP, PC, G, ints = F2.F, F2.S, F2.PP, F2.MP, F2.PC, F2.G, F2.ints
T, C, E, IT = PP.T, PP.C, PP.E, PP.IT
ROOT, THR = {}, {}


def root(p):
    Ks = [T.mk_kit(g, 64, 192) for g in range(13)]
    pcP, hP = ints(p['box']['pc']), ints(p['box']['h'])
    XP, _ = C.newton(Ks, 5, 6, 8, 4, pcP, hP, [tuple(ints(w)) for w in p['seed']['x0']], [[tuple(ints(w)) for w in r] for r in p['seed']['Y0']], IT.PRP, IT.OUP)
    envP = E.envMof(Ks[12], Ks[12], 6, pcP, hP, ints(p['radii']['rR']), ints(p['radii']['rI']), E.xR(Ks[12], Ks[8], XP))
    return dict(id=p['id'], pc3=pcP[:3], h3=hP[:3], te=pcP[3] // 2 ** 64, sg=pcP[4] // 2 ** 64, Ks=Ks, envP=envP, D=[(T.digits(Ks[8], x[0]), T.digits(Ks[8], x[1])) for x in XP])


def box(task):
    i, path, maxd = task
    t0 = time.time()
    P, (RP, RP2) = ROOT[i], THR[i]
    try:
        r, w, ch = PP.try_part(P, path)
    except Exception as ex:
        r, w, ch = None, 'error ' + type(ex).__name__, None
    order = sorted(range(3), key=lambda q_: -ch[q_]) if ch else [2, 0, 1]
    can = [a for a in range(3) if PP.sub_box(P['pc3'], P['h3'], path + ((a, 0),)) is not None]
    nxt = next((a for a in order if a in can), None)
    last, rho = nxt is None or len(path) >= maxd, 0 in can or 1 in can
    if r is not None:
        rr = max(max(int(a), int(b)) / abs(complex(int(c[0]), int(c[1]))) for a, b, c in zip(r['radii']['rR'], r['radii']['rI'], r['seed']['x0']))
        r['id'], r['rrel'] = P['id'] + '#P' + ','.join('%d%s' % (a, '-+'[hi]) for a, hi in path), rr
        KM, O, env = G.root_env(PC.rec_of(r), G.kits(64, 192))
        tr = {}
        for lf in 'BA':
            sgn, st, q = (1 if lf == 'A' else -1), dict(n=0, m=0, pc=0, top=True), None
            if rr <= RP or last or (rr <= RP2 and not rho):
                try:
                    q = F2.mix(KM, O, env, sgn, order, st, t0 + 900)
                except F2.Stop as ex:
                    w = str(ex) + ' ' + lf
                else:
                    w = 'mixed ' + lf
            else:
                q = MP.mtree(KM, O, env, sgn, order, ('m',), 2, st)
                w = 'coarse ' + lf
            if q is None:
                break
            tr[lf] = dict(tree=q[0], leaves=q[1], st=st)
        if len(tr) == 2:
            r['census_id'], r['trees'] = P['id'], tr
            return i, path, 'done', json.dumps(r), time.time() - t0
    return i, path, 'open' if last else 'split', (nxt, w), time.time() - t0


def holes(paths):
    ps, out = set(paths), []

    def go(pre, below):
        if pre in ps:
            return
        if not below:
            out.append(pre)
            return
        ax = below[0][len(pre)][0]
        for h in (0, 1):
            go(pre + ((ax, h),), [q for q in below if q[len(pre)] == (ax, h)])
    go((), list(ps))
    return out


def main():
    polef, planf, outd, nw, secs, maxd = _a[1], _a[2], _a[3], int(_a[4]), float(_a[5]), int(_a[6])
    os.makedirs(outd, exist_ok=True)
    pol = [json.loads(ln) for ln in open(polef)]
    t0, st, heap, tick = time.time(), {}, [], 0
    for k, (i, rp, rp2, files) in enumerate(json.load(open(planf))):
        ROOT[i], THR[i], ps = root(pol[i]), (float(rp), float(rp2)), []
        for g in files + ['%s/c%d.jsonl' % (outd, i)]:
            for f in sorted(glob.glob(g)):
                for ln in open(f):
                    try:
                        r = json.loads(ln)
                    except ValueError:
                        continue
                    if r['census_id'] == pol[i]['id']:
                        ps.append(tuple((a, b) for a, b in r['path']))
        hs = holes(ps)
        st[i] = dict(k=k, todo=len(hs), parts=len(ps), new=0, m=0, pc=0, open=0, sec=0.0, why={}, openl=[])
        print('ROOT', i, pol[i]['id'], 'parts so far', len(ps), 'holes', len(hs), flush=True)
        for q in hs:
            tick += 1
            heapq.heappush(heap, (k, len(q), tick, i, q))
    sf = open('%s/status.tsv' % outd, 'a')

    def line(i, word):
        s = st[i]
        sf.write('\t'.join(map(str, (time.strftime('%FT%TZ', time.gmtime()), i, word, 'parts', s['parts'], 'new', s['new'], 'm', s['m'], 'pc', s['pc'], 'open', s['open'], 'todo', s['todo'], 'cpu_s', round(s['sec']), s['why'],
                                     ['%s:%s' % ('.'.join('%d%s' % (a, '-+'[h]) for a, h in q), w) for q, w in s['openl'][:5]]))) + '\n')
        sf.flush()
    ctx = mp.get_context('fork')
    tq, rq = ctx.SimpleQueue(), ctx.SimpleQueue()

    def work():
        while True:
            t = tq.get()
            if t is None:
                return
            rq.put(box(t))
    W = [ctx.Process(target=work, daemon=True) for _ in range(nw)]
    for w in W:
        w.start()
    fly, tl = 0, time.time()
    while True:
        while heap and fly < nw + 1 and time.time() - t0 < secs:
            _k, _d, _t, i, q = heapq.heappop(heap)
            tq.put((i, q, maxd))
            fly += 1
        if fly == 0:
            break
        i, path, kind, pl, sec = rq.get()
        fly -= 1
        s = st[i]
        s['sec'] += sec
        if kind == 'done':
            with open('%s/c%d.jsonl' % (outd, i), 'a') as f:
                f.write(pl + '\n')
            tr = json.loads(pl)['trees']
            lv = tr['A']['leaves'] + tr['B']['leaves']
            s['parts'] += 1
            s['new'] += 1
            s['m'] += sum(1 for x in lv if x.startswith('.m'))
            s['pc'] += sum(1 for x in lv if x.startswith('.pc'))
            s['todo'] -= 1
        else:
            s['why'][pl[1]] = s['why'].get(pl[1], 0) + 1
            if kind == 'open':
                s['open'] += 1
                s['openl'].append((path, pl[1]))
                s['todo'] -= 1
            else:
                s['todo'] += 1
                for h in (0, 1):
                    tick += 1
                    heapq.heappush(heap, (s['k'], len(path) + 1, tick, i, path + ((pl[0], h),)))
        if s['todo'] == 0:
            line(i, 'CLOSED' if not s['open'] else 'OPEN')
        if time.time() - tl > 60:
            tl = time.time()
            for j in st:
                line(j, 'NOW')
    for w in W:
        tq.put(None)
    print('SUP_END roots', len(st), 'closed', [i for i in st if st[i]['todo'] == 0 and not st[i]['open']], 'open', {i: st[i]['open'] for i in st if st[i]['open']}, 'unfinished', {i: st[i]['todo'] for i in st if st[i]['todo']},
          'cpu_s %.0f' % sum(s['sec'] for s in st.values()), 'wall %.0f' % (time.time() - t0), flush=True)


if __name__ == '__main__':
    main()
