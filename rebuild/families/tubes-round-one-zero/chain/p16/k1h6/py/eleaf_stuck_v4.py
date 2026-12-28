import sys, json, time
_a = list(sys.argv); sys.argv = [_a[0]]; sys.path.insert(0, '@ROOT@/p16/k1h6/py')
import light_leaf_num_v2 as LL, eleaf_v3 as E
sys.argv = _a; FL = LL.FL; D = E.D; R = {}
import dz_prog_lstd_v1 as LS, dz_prog_lfar_v1 as LF
for M in (LS, LF): M.C0, M.BASE, M.UB, M.IV = FL.PROGS['std'][0].C0, FL.PROGS['std'][0].BASE, FL.PROGS['std'][0].UB, FL.PROGS['std'][0].IV
FL.PROGS.update(lstd=(LS, {}), lfar=(LF, {}))
for l in open(_a[2]): r = json.loads(l); R.setdefault(r['id'], r)
KN = json.load(open('@ROOT@/p16/k1h6/out/scan1/kinds.json')); w = open(_a[5], 'w'); DEP, MB = int(_a[6]), int(_a[7])
for i, l in enumerate(open(_a[1])):
    if i % int(_a[4]) != int(_a[3]): continue
    d = json.loads(l); r = R.get(d['cert_id']); kn = KN.get('%s %s' % (d['cert_id'], d['lift']))
    if r is None or not kn: continue
    try:
        t0 = time.time(); r = dict(r); r['lifts'] = d['lift']; X = FL.LiftB(dict(r, start=[]), d['lift'], 240, 24); X.t0 = time.time(); X.lim = 1e9; X.do = 24; X.dmax = 60; X.start = []; X.pieces = []; X.pairs = []; X.st = dict(nodes=0, m=0, out=0, ph=0, up=0, ang=0, labs=0, L=0, sz=0, mir=0, certs=0, maxdep=0)
        z = [abs(complex(*[int(v) / 2 ** 64 for v in q])) for q in r['seed']['x0']]; PG = 'far' if z[2] < .1 else 'std'; FL.set_prog(PG); ORD = [PG, 'l' + PG] if len(_a) < 9 else _a[8].split(',')
        C = [p for p in d['open'] if p.get('lab') == 'coarser']
        if not C: m = max(len(p['path']) for p in d['open']); C = [p for p in d['open'] if len(p['path']) == m]
        p = [(int(a), bool(h)) for a, h in C[len(C) // 2]['path']]; f = X.fresh(p)
        if f is None: w.write('\t'.join([d['cert_id'], d['lift'], kn[0], kn[1], 'no record']) + '\n'); w.flush(); continue
        rec = FL.DL.full(f[0], X.W); D.setw(int(X.W)); q = [([], 0)]; nb = 0; cnt = dict(old=0, m=0, **{o: 0 for o in ORD}); first = None; bad = ''; ty = 0.
        while q and nb < MB:
            path, dep = q.pop(); nb += 1; FL.set_prog(PG); b = D.Box(rec, path, X.sgn, None, 0); e = None; k = 'm' if b.kind == 'm' else 'old' if b.kind else None
            if not k:
                t1 = time.time(); es = []
                for o in ORD:
                    FL.set_prog(o); e = E.leaf(f[0], X.sgn, X.W, path); es.append(e)
                    if e.kind: k = o; break
                ty += time.time() - t1; e = e if e.kind else max(es, key=lambda x: x.sc if x.sc is not None else -99)
            if first is None: first = (k, b.why, e.why if e else '')
            if k: cnt[k] += 1; continue
            if dep >= DEP: bad = e.why; break
            sh = e.share if e.share is not None else b.share; c = [sum(1 for a, _ in path if a == t) for t in range(3)]
            ax = max(range(3), key=lambda a: float(sh[a]) - 0.08 * c[a]) if sh is not None else min(range(3), key=lambda a: (c[a], a)); q += [(path + [[ax, 0]], dep + 1), (path + [[ax, 1]], dep + 1)]
        w.write('\t'.join(map(str, [d['cert_id'], d['lift'], kn[0], kn[1], len(p), 'whole ' + str(first[0]), 'tree ' + ('CLOSED' if not q and not bad else 'open'), 'boxes %d' % nb, json.dumps(cnt), '%.3f' % z[1], '%.3f' % z[2], 'new leaf %.1f s of %.0f' % (ty, time.time() - t0), first[2][:80], bad[:80]])) + '\n'); w.flush()
    except Exception as ex: w.write('\t'.join([d['cert_id'], d['lift'], kn[0], kn[1], 'ERR ' + type(ex).__name__ + ' ' + str(ex)[:120]]) + '\n'); w.flush()
w.write('#END\n')
