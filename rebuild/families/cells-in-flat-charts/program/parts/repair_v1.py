#!/usr/bin/env python3
"""GENDIR CELL.pkl BLIST OUTDIR NP : one closed one-zero tree of the chart (t, p, V) whose boxes do not all follow the same zero.
1. tubes of all boxes, the join test at every common face, parts of the join graph (as agree_v1.py);  2. the largest part stays; the boxes of the other parts are opened again with the zero of their neighbours in the largest part, carried over by small steps (MXF);  3. place95.py closes them (RESUME);
4. the test again (tubes of old boxes are kept), at most 5 rounds.  OUTDIR/cell.pkl: the tree in the end; one line PARTS 1 = every box follows the same zero"""
import sys, os, time, collections, pickle, subprocess, shutil
GD, PK_, BL_, OD, NP_ = sys.argv[1:6]; HR = os.path.dirname(os.path.abspath(__file__)); os.makedirs(OD, exist_ok=True); sys.path.insert(0, GD); sys.argv = ['flat_cell_v3e.py', 'agree', PK_, OD + '/src', OD + '/o', NP_]
src = open(GD + '/flat_cell_v3e.py').read().split("if __name__ == '__main__':")[0]; __file__ = GD + '/flat_cell_v3e.py'; exec(compile(src, GD + '/flat_cell_v3e.py', 'exec'))
SCL_ = lambda x: np.maximum(1., np.abs(x))
def walk(a):   # the zero of the point p carried to q in small steps
    x, p, q, mx = a; K = ker(); p, q = np.array(p, float), np.array(q, float); t, h_ = 0., .25; t0_ = time.time()
    while t < 1 - 1e-12:
        s = min(h_, 1 - t)
        try: y, r = K.zero(p + (q - p) * (t + s), x, 12)
        except np.linalg.LinAlgError: y, r = x, 9.
        if not r < 1e-9 or np.max(np.abs(y - x) / SCL_(x)) > mx:
            h_ = s / 2
            if h_ < 1e-6 or time.time() - t0_ > 30: return None
            continue
        x, t = y, t + s; h_ = min(.25, 2 * h_)
    return x
key = lambda v: (tuple(float(a) for a in v[0]), tuple(float(a) for a in v[1]), complex(np.round(v[2][0], 6)), complex(np.round(v[2][3], 6)))
if __name__ == '__main__':
    T0 = time.time(); TUBE = {}; zz = z; lg = open(OD + '/repair.txt', 'a'); out = lambda *a: (print(*a, flush=True), print(*a, file=lg, flush=True)); prev = None; mxf = .03
    for rnd in range(6):
        CE = zz['cells']; nw = [n for n, v in enumerate(CE) if key(v) not in TUBE]; t1 = time.time()
        with mp.get_context('fork').Pool(NP) as PO: R = PO.map(cert, [(CE[n][0], CE[n][1], CE[n][2]) for n in nw], chunksize=4)
        for n, b in zip(nw, R): TUBE[key(CE[n])] = b
        BX = [TUBE[key(v)] for v in CE]; nc = [n for n, b in enumerate(BX) if b is None]; act = [n for n, b in enumerate(BX) if b is not None]; t2 = time.time()
        with mp.get_context('fork').Pool(NP) as PO: r_ = PO.map(join, touch(act, act), chunksize=16)
        adj = collections.defaultdict(list); bad = []
        for q in r_:
            if q[2] < 2: continue
            if q[4]: adj[q[0]].append(q[1]); adj[q[1]].append(q[0])
            else: bad.append(q)
        part = {}; parts = []
        for i_ in act:
            if i_ in part: continue
            part[i_] = len(parts); q = [i_]; parts.append(q)
            for u in q:
                for v in adj[u]:
                    if v not in part: part[v] = part[i_]; q.append(v)
        parts.sort(key=len, reverse=True)
        for k_, q in enumerate(parts):
            for u in q: part[u] = k_
        # parts whose faces to the largest part fail only narrowly are the same zero: the generator halves there
        far = {}
        for q in bad:
            a, b = part[q[0]], part[q[1]]
            if a != b: far[a] = min(far.get(a, 9e9), q[3]); far[b] = min(far.get(b, 9e9), q[3])
        wrong = [n for n in act if part[n] and far.get(part[n], -9e9) < -3]; wk = collections.Counter(part[n] for n in wrong)
        out('%s round %d: boxes %d, faces %d, without a join %d (far %d), parts %d, PARTS OF ANOTHER ZERO %d with %d boxes %s, inside the largest part far %d; %.0f %.0f s' % (zz['cell'] + ' ' + str(zz.get('name')), rnd, len(CE), sum(q[2] == 2 for q in r_), len(bad), sum(q[3] < -3 for q in bad), len(parts), len(wk), len(wrong), sorted(wk.values(), reverse=True)[:8], sum(1 for q in bad if q[3] < -3 and part[q[0]] == part[q[1]]), t2 - t1, time.time() - t2))
        pickle.dump(zz, open(OD + '/cell.pkl', 'wb'))
        if not wrong or rnd == 5: break
        # new start values: from the nearest boxes of the rest, outwards
        ws = set(wrong); good = {n for n in act if n not in ws}; nb = collections.defaultdict(set)
        for q in r_:
            if q[2] >= 1: nb[q[0]].add(q[1]); nb[q[1]].add(q[0])
        X_ = {}; todo = set(wrong)
        while todo:
            J_ = []; own = []
            for n in todo:
                src_ = [m for m in nb[n] if m in good]
                if src_: m = min(src_, key=lambda m: float(np.max(np.abs(np.log(np.array(CE[m][0]) / np.array(CE[n][0])))))); J_.append((X_.get(m, CE[m][2]), CE[m][0], CE[n][0], .01)); own.append((n, m))
            if not J_: out('   boxes without a way', len(todo)); break
            with mp.get_context('fork').Pool(min(NP, len(J_))) as PO: Y_ = PO.map(walk, J_, chunksize=1)
            for (n, m), y in zip(own, Y_): X_[n] = y if y is not None else None; todo.discard(n)
            good |= {n for n, _ in own if X_[n] is not None}
        op = []; keep = []
        for n, v in enumerate(CE):
            if n not in ws: keep.append(v); continue
            y = X_.get(n); m = min((q for q in nb[n] if q in good), key=lambda q: abs(CE[q][0][2] - v[0][2]), default=None); ref = (tuple(v[0]), y) if y is not None else ((tuple(CE[m][0]), X_.get(m, CE[m][2])) if m is not None else (tuple(CE[parts[0][0]][0]), CE[parts[0][0]][2])); op.append((list(v[0]), list(v[1]), y, ref, None))
        out('   opened again %d, start values found %d' % (len(op), sum(1 for o in op if o[2] is not None)))
        zo = dict(zz, cells=keep, open=op); rd_ = OD + '/r%d' % rnd; os.makedirs(rd_, exist_ok=True); pickle.dump(zo, open(rd_ + '/resume.pkl', 'wb'))
        bl1 = rd_ + '/one.blist'; open(bl1, 'w').write(open(BL_).readline()); env = dict(os.environ, CHART='U', SURF='023', HALF=zz.get('half') or '-', S0=str(zz.get('s0', .05)), RESUME=rd_ + '/resume.pkl', MXF=str(mxf), NOEARLY='1')
        for a, b in (('GMIN', 'gmin'), ('GMAX', 'gmax')):
            if zz.get(b): env[a] = zz[b]
        p = subprocess.run([sys.executable, '-u', '-B', HR + '/place95.py', bl1, zz['cell'], rd_ + '/out', NP_, os.environ.get('SEC', '600')], env=env, stdout=open(rd_ + '/log.txt', 'w'), stderr=subprocess.STDOUT); mxf /= 3
        zn = pickle.load(open(rd_ + '/out/cell.pkl', 'rb')); out('   place95 rc %d: closed %d (before %d), open %d, %.0f s in all' % (p.returncode, len(zn['cells']), len(keep), len(zn['open']), time.time() - T0))
        if zn['open']: out('   OPEN BOXES LEFT', len(zn['open']), [('%.5f %.5f %.5f' % tuple(b[0])) for b in zn['open'][:4]]); pickle.dump(zn, open(OD + '/cell_open.pkl', 'wb')); break
        zz = zn
    out('END %s: boxes %d, open %d, wrong boxes %d, %.0f s' % (zz['cell'] + ' ' + str(zz.get('name')), len(zz['cells']), len(zz['open']), len(wrong), time.time() - T0))
