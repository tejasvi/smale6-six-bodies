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
CD = int(os.environ.get("DS_CD", "10"))
FINE = float(os.environ.get("PP_FINE", "1e-9"))
WIDE = os.environ.get("DS_WIDE", "0") == "1"
STARTS = json.load(open(os.environ["DS_STARTS"])) if os.environ.get("DS_STARTS") else None
import ds_pole_deg_v7 as DG
FLOOR = int(os.environ.get("PP_FLOOR", "8"))
Q0 = F.Q


def radii(Ks, o, pc, h, x0, y0, prR, ouR):
    X, Y = F.C.newton(Ks, 3, 6, o['cdeg'], o['ydeg'], pc, h, x0, y0, prR, ouR)
    KR, KM, KC, KY = Ks[o['gR']], Ks[o['gM']], Ks[o['cdeg']], Ks[o['ydeg']]
    rad, ok, A, it = [1 << FLOOR] * 12, False, None, 0
    for it in range(16):
        ok, _w, A, M, _e = F.E.checkE(KR, KM, KC, KY, 3, 6, prR, ouR, pc, h, rad[:6], rad[6:], X, Y, detail=True)
        if ok:
            break
        need = [A[a] + sum(M[a][b] * rad[b] for b in range(12)) // 2 ** KR.S for a in range(12)]
        rad = [max(rad[a], int(1.05 * need[a]) + 2) for a in range(12)]
    return ok, rad, A, it


F.Q.radii = radii


def try_fac(P, path, cd):
    b = PP.sub_box(P.pc, P.h, path)
    if b is None:
        return None, 'odd', None
    pcs, hs = b
    T, C, E, Q, RT, Z, np = F.T, F.C, F.E, F.Q, F.RT, F.Z, F.np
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
    KR, KC = Ks[12], Ks[cd]
    X, _Y = C.newton(Ks, 3, 6, cd, 4, pcs, hs, x0, y0, PP.prR, PP.ouR)
    ch = [0., 0., 0.]
    for j in range(6):
        dr, di = T.digits(KC, X[j][0]), T.digits(KC, X[j][1])
        c0 = abs(complex(dr[(0, 0, 0)], di[(0, 0, 0)])) or 1.
        for a in range(3):
            e = tuple(1 if k == a else 0 for k in range(3))
            ch[a] = max(ch[a], abs(complex(dr[e], di[e])) / c0)
    O = dict(cdeg=cd, ydeg=4, gR=12, gM=7)
    try:
        ok, rad, _A, _it = radii(Ks, O, pcs, hs, x0, y0, PP.prR, PP.ouR)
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
                radii=dict(rR=rad[:6], rI=rad[6:]), orders=O, kit=dict(S=64, W=192)), 'ok', ch
REC, LST, CACHE = {}, [], {}


def box(task):
    row, path, maxd = task
    t0 = time.time()
    cid, lf = LST[row][3], LST[row][4]
    if row not in CACHE:
        if len(CACHE) > 6:
            CACHE.clear()
        CACHE[row] = F.Parent(REC[cid])
    P = CACHE[row]
    sgn = 1 if lf == 'A' else -1
    try:
        r, w, ch = try_fac(P, path, CD)
    except Exception as ex:
        r, w, ch = None, 'error ' + type(ex).__name__, None
    order = sorted(range(3), key=lambda a: -ch[a]) if ch else [2, 0, 1]
    nxt = next((a for a in order if PP.sub_box(P.pc, P.h, path + ((a, 0),)) is not None), None)
    last = nxt is None or len(path) >= maxd
    if r is not None:
        rr = max(max(int(a), int(b)) / abs(complex(int(c[0]), int(c[1]))) for a, b, c in zip(r['radii']['rR'], r['radii']['rI'], r['seed']['x0']))
        r['id'], r['rrel'] = cid + '#P' + ','.join('%d%s' % (a, '-+'[hi]) for a, hi in path), rr
        KM, O, env = DG.root_env_deg(PC.rec_of(r), G.kits(64, 192), CD, 12, CD)
        r["orders"] = dict(cdeg=CD, ydeg=4, gR=12, gM=CD)
        F2.MD3, F2.NODES = (4, 40) if rr > FINE else (7, 40) if rr > 3e-10 else (int(os.environ["PP_MD3"]), int(os.environ["PP_NODES"]))
        st, t = dict(n=0, m=0, pc=0, top=True), None
        try:
            t = (DG.mix if rr <= FINE else DG.mtree)(KM, O, env, sgn, order, st, t0 + 900)
        except F2.Stop as ex:
            w = str(ex)
        if t is not None:
            r['census_id'], r['lift'], r['trees'] = cid, lf, {lf: dict(tree=t[0], leaves=t[1], st=st)}
            return row, path, 'done', json.dumps(r), time.time() - t0
    return row, path, 'open' if last else 'split', (nxt, w), time.time() - t0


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
    recf, lstf, rows, outd, nw, secs, maxd = _a[1], _a[2], _a[3], _a[4], int(_a[5]), float(_a[6]), int(_a[7])
    os.makedirs(outd, exist_ok=True)
    LST.extend(ln.rstrip('\n').split('\t') for ln in open(lstf))
    for ln in open(recf):
        r = json.loads(ln)
        REC[r['id']] = r
    if rows == 'ALL':
        R = list(range(len(LST)))
    else:
        R = [i for q in rows.split(',') for i in (range(int(q.split('-')[0]), int(q.split('-')[1]) + 1) if '-' in q else [int(q)])]
    t0 = time.time()
    st, heap, tick = {}, [], 0
    for k, row in enumerate(R):
        f, ps, nm, npc = '%s/r%d.jsonl' % (outd, row), [], 0, 0
        if os.path.exists(f):
            for ln in open(f):
                try:
                    r = json.loads(ln)
                except ValueError:
                    continue
                ps.append(tuple((a, b) for a, b in r['path']))
                lv = r['trees'][LST[row][4]]['leaves']
                nm += sum(1 for x in lv if x.startswith('.m'))
                npc += sum(1 for x in lv if x.startswith('.pc'))
        if STARTS is None:
            hs = holes(ps)
        else:
            hs = []
            for q0 in STARTS.get(str(row), []):
                q0 = tuple((int(a), int(bool(b))) for a, b in q0)
                sub = [q for q in ps if q[:len(q0)] == q0]
                hs += [q0 + q for q in holes([q[len(q0):] for q in sub])] if sub else [q0]
        st[row] = dict(k=k, todo=len(hs), parts=len(ps), m=nm, pc=npc, open=0, sec=0.0, why={})
        for q in hs:
            tick += 1
            heapq.heappush(heap, (len(q) if WIDE else k, k if WIDE else -len(q), tick, row, q))
    sf = open('%s/status.tsv' % outd, 'a')

    def finish(row):
        s = st[row]
        sf.write('\t'.join(map(str, (row, LST[row][3], LST[row][4], 'CLOSED' if not s['open'] else 'OPEN', s['parts'], s['m'], s['pc'], s['open'], round(s['sec']), time.strftime('%FT%TZ', time.gmtime()), s['why']))) + '\n')
        sf.flush()
    for row in R:
        if st[row]['todo'] == 0:
            finish(row)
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
    fly = 0
    while True:
        while heap and fly < nw + 1 and time.time() - t0 < secs:
            k, _d, _t, row, q = heapq.heappop(heap)
            tq.put((row, q, maxd))
            fly += 1
        if fly == 0:
            break
        row, path, kind, pl, sec = rq.get()
        fly -= 1
        s = st[row]
        s['sec'] += sec
        if kind == 'done':
            with open('%s/r%d.jsonl' % (outd, row), 'a') as f:
                f.write(pl + '\n')
            lv = json.loads(pl)['trees'][LST[row][4]]['leaves']
            s['parts'] += 1
            s['m'] += sum(1 for x in lv if x.startswith('.m'))
            s['pc'] += sum(1 for x in lv if x.startswith('.pc'))
            s['todo'] -= 1
        else:
            s['why'][pl[1]] = s['why'].get(pl[1], 0) + 1
            if kind == 'open':
                s['open'] += 1
                s['todo'] -= 1
            else:
                s['todo'] += 1
                for h in (0, 1):
                    tick += 1
                    heapq.heappush(heap, (len(path) + 1 if WIDE else s["k"], s["k"] if WIDE else -len(path) - 1, tick, row, path + ((pl[0], h),)))
        if s['todo'] == 0:
            finish(row)
    for w in W:
        tq.put(None)
    left = [r for r in R if st[r]['todo'] > 0]
    print('SUP_END lifts', len(R), 'closed', sum(1 for r in R if st[r]['todo'] == 0 and not st[r]['open']), 'open', sum(1 for r in R if st[r]['todo'] == 0 and st[r]['open']), 'unfinished', len(left), left[:20],
          'cpu_s %.0f' % sum(s['sec'] for s in st.values()), 'wall %.0f' % (time.time() - t0), flush=True)


if __name__ == '__main__':
    main()
