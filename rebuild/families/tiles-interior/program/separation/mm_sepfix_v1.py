import multiprocessing as mpr
import time

Q = 1 << 30
_G = {}

def upz(x, y):
    x, y = abs(x), abs(y)
    return y + x // 2 + 1 if x <= y else x + y // 2 + 1

def lin_of(ly, t):

    out = []
    for k in (0, 1):
        re, im = ly.unpack(t['cenD'][k][0]), ly.unpack(t['cenD'][k][1])
        lin = ((0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1))
        eps = sum(abs(v) for e, v in re.items() if e not in lin) + sum(abs(v) for e, v in im.items() if e not in lin)
        out.append((k,) + tuple((re.get(e, 0), im.get(e, 0)) for e in lin) + (eps + int(t['rad'][k]),))
    return out

def at_cell(x, c, q):
    k, c0, c1, c2, c3, r = q
    n1, n2, n3, h, d = c[0] - x['m1c'], c[1] - x['m2c'], c[3] - x['Tc'], x['hq'], x['dT']
    return (k, tuple(c0[e] + ((c1[e] * n1 + c2[e] * n2) // h + (c3[e] * n3) // d) for e in (0, 1)), tuple(c1[e] * c[2] // h for e in (0, 1)),
            tuple(c2[e] * c[2] // h for e in (0, 1)), tuple(c3[e] * c[4] // d for e in (0, 1)), r)

def ap(R, S):
    for d, e in zip(R, S):
        E = sum(upz(d[k][0] - e[k][0], d[k][1] - e[k][1]) for k in (2, 3, 4)) + d[5] + e[5] + 20
        if E * E < (d[1][0] - e[1][0]) ** 2 + (d[1][1] - e[1][1]) ** 2:
            return True
    return False

def cel5(cell):
    return (cell[0], cell[1], cell[2], (cell[3] + cell[4]) // 2, (cell[4] - cell[3]) // 2)

def value(ly, t, b):

    out = []
    for p, q in t['cenD']:
        v = 0j
        re, im = ly.unpack(p), ly.unpack(q)
        for e in set(re) | set(im):
            v += complex(re.get(e, 0), im.get(e, 0)) * b[0] ** e[0] * b[1] ** e[1] * b[2] ** e[2]
        out.append(v / 2 ** 60)
    return out

def _add(job):
    i, L = job
    t0 = time.process_time()
    c, why = _G['cell_pins'](i)
    out = []
    for lab, z in L:
        out.append((lab,) + (_G['one'](c, lab, z) if c is not None else (None, why)))
    return i, out, time.process_time() - t0

def open_pairs(NODES, T):

    kids = {}
    for n in NODES.values():
        kids.setdefault(n['par'], []).append(n['id'])
    bad = {}

    def still(c, D, memo):
        return [q for q in D if not ap(reg(q[0], q[1], c, memo), reg(q[2], q[3], c, memo))]

    def reg(i, k, c, memo):
        if (i, k) not in memo:
            memo[i, k] = [at_cell(T[i], c, q) for q in T[i]['lin'][k]]
        return memo[i, k]
    st = [(r, [], []) for r in kids.get(-1, [])]
    while st:
        i, K, D = st.pop()
        c, memo = cel5(NODES[i]['cell']), {}
        D = still(c, D, memo)
        if i in T and T[i]['cls']:
            for k in range(len(T[i]['cls'])):
                R = reg(i, k, c, memo)
                for z in K:
                    for j in range(len(T[z]['cls'])):
                        if not ap(R, reg(z, j, c, memo)):
                            D.append((i, k, z, j))
            D += [(i, q, i, p) for p, q in T[i]['D0'] if not ap(reg(i, q, c, memo), reg(i, p, c, memo))]
            K = K + [i]
        ch = kids.get(i, [])
        if ch:
            st += [(j, K, D) for j in ch]
        else:
            for a, k, b, j in D:
                bad.setdefault((a, T[a]['cls'][k], b, T[b]['cls'][j]), []).append(i)
    return bad

def sepfix(NODES, RES, cell_pins, one, procs, N1, rounds=6, log=print):
    _G.update(cell_pins=cell_pins, one=one)
    R = {r[0]: [r[0], r[1], list(r[2]), dict(r[3]), r[4]] for r in RES}
    FIX = dict(moves=[], open=[], rounds=0)

    def table():
        T = {}
        for i, (_, c, tubes, _, _) in R.items():
            if c is None or not tubes:
                continue
            ix = {t['label']: k for k, t in enumerate(tubes)}
            m = NODES[i]['cell']
            for t in tubes:
                if 'lin' not in t:
                    t['lin'] = lin_of(c['ly'], t)
            T[i] = dict(m1c=m[0], m2c=m[1], hq=m[2], Tc=c['Tcq'], dT=c['dTq'], cls=[t['label'] for t in tubes], lin=[t['lin'] for t in tubes],
                        D0=[(ix[p], ix[q]) for p, q in c.get('nosep', []) if p in ix and q in ix])
        return T

    def below(i, h):
        while i >= 0:
            i = NODES[i]['par']
            if i == h:
                return True
        return False
    bad = {}
    for rd in range(rounds):
        bad = open_pairs(NODES, table())
        mv = {}
        for (a, p, b, q) in bad:
            if a != b:
                mv.setdefault((b, q), set()).add(p)
        if not mv:
            break
        FIX['rounds'] += 1
        jobs = {}
        for (h, q), ps in sorted(mv.items()):
            tg = set()
            for p in ps:
                tg |= {i for i in NODES if p in NODES[i]['closed'] and below(i, h)}

            tg = sorted(i for i in tg if not any(j != i and below(i, j) for j in tg))
            _, c, tubes, _, _ = R[h]
            t = next(t for t in tubes if t['label'] == q)
            m = NODES[h]['cell']
            ch = NODES[h]['z'][str(q)][0]
            for i in tg:
                cl = NODES[i]['cell']
                z = value(c['ly'], t, ((cl[0] - m[0]) / m[2], (cl[1] - m[1]) / m[2], ((cl[3] + cl[4]) / 2 - c['Tcq']) / c['dTq']))
                NODES[i]['z'][str(q)] = [ch, [[v.real, v.imag] for v in z]]
                NODES[i]['closed'] = sorted(set(NODES[i]['closed']) | {q})
                jobs.setdefault(i, []).append((q, NODES[i]['z'][str(q)]))
            NODES[h]['closed'] = [x for x in NODES[h]['closed'] if x != q]
            R[h][2] = [x for x in tubes if x['label'] != q]
            FIX['moves'].append((q, h, tg, sorted(ps)))
        J = sorted(jobs.items())
        if procs > 1 and len(J) > 1:
            with mpr.get_context('fork').Pool(min(procs, len(J))) as pool:
                out = pool.map(_add, J, chunksize=1)
        else:
            out = [_add(j) for j in J]
        for i, L, cpu in out:
            c = None
            if i not in R or R[i][1] is None:
                c, why = cell_pins(i)
                R[i] = [i, c, [], {}, 0.0]
            for lab, t, why in L:
                if t is None:
                    R[i][3][lab] = why
                else:
                    R[i][2].append(t)
            R[i][2].sort(key=lambda t: t['label'])
            R[i][4] += cpu
            c = R[i][1]
            if c is not None:
                tb = R[i][2]
                c['nosep'] = [(tb[x]['label'], tb[y]['label']) for y in range(len(tb)) for x in range(y) if not N1.pair_ok(tb[x], tb[y], {0: c['ly'], 1: c['ly']})]
        log('SEPFIX round %d: %s' % (rd + 1, '; '.join('class %d from node %d to %s (next to %s)' % m for m in FIX['moves'][-len(mv):][:12])))
    FIX['open'] = [(a, p, b, q, len(v)) for (a, p, b, q), v in sorted(bad.items())]
    log('SEPFIX %d moves in %d rounds, %d pairs still open%s' % (len(FIX['moves']), FIX['rounds'], len(FIX['open']), '' if not FIX['open'] else ': %s' % FIX['open'][:12]))
    return [tuple(R[i]) for i in sorted(R)], FIX
