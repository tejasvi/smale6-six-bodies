import k1_tree_v9p as P
S2, H, CE, TV, T_, L = P.S2, P.H, P.CE, P.TV, P.T_, P.L
iv = lambda v: [int(q) for q in v]


def raw(par, path):
    nd = par.node(path); x = nd.get('record')
    if x: return dict(box=x['box'], seed=x['seed'], radii=x['radii']), bool(nd.get('contB'))
    if not nd.get('parB'): return None, False
    sp = S2.subPar(path, par.pc, par.h)
    if sp is None: return None, False
    pcs, hs = sp; uc = [(pcs[t] - par.pc[t]) / par.h[t] for t in range(3)]; X0 = []
    for z in par.rec['centre'][:6]: X0.append(complex(*[sum(d * uc[0] ** m[0] * uc[1] ** m[1] * uc[2] ** m[2] for d, m in zip(z[i], par.monos)) / S2.ONE for i in (0, 1)]))
    xb = P.np.array([complex(z) for z in P.G2.refine(par.ch, P.np.array(X0, dtype=complex), [P.mp.mpf(v) / S2.ONE for v in pcs])], dtype=complex); q = P.patient(par, par.cid, xb, pcs, hs)
    return (None, False) if q is None else (dict(box=dict(pc=pcs, h=hs), seed=dict(x0=[list(v) for v in q['x0']], Y0=[[list(v) for v in r] for r in q['y0']]), radii=dict(rR=q['rad'][:6], rI=q['rad'][6:])), False)


def ratios(par, path, Xp, Ks, rad):
    Q = CE.xR(par.KR, Ks[par.cfg[0]], Xp); m = []
    for j in range(6):
        z = par.PR[j]
        for a, hi in path: z = TV.RT.cres(par.KR, a, bool(hi), z)
        D = T_.csub(par.KR, z, Q[j]); m.append((max((T_.mag1(par.KR, D[0]) + rad[j]) / max(1, par.rRp[j]), (T_.mag1(par.KR, D[1]) + rad[6 + j]) / max(1, par.rIp[j])), max(rad[j] / max(1, par.rRp[j]), rad[6 + j] / max(1, par.rIp[j]))))
    return m


def tight(par, path, rounds=8, clean=1e-12):
    path = [(int(a), bool(h)) for a, h in path]; x, inside = raw(par, path)
    if x is None: return None, 'no record', None
    if inside: return x, 'usual', None
    cd, yd, gR, gM = par.cfg; prg, ou, k, _ = H.prog(par.cid, par.rec['cls'], 'rows'); Ks = H.kits(max(par.cfg), par.KW); pc, h = iv(x['box']['pc']), iv(x['box']['h']); x0 = [tuple(iv(v)) for v in x['seed']['x0']]; y0 = [[tuple(iv(v)) for v in w] for w in x['seed']['Y0']]
    big = max(abs(a) + abs(b) for a, b in y0[0]); y0[0] = [v if abs(v[0]) + abs(v[1]) > clean * big else (0, 0) for v in y0[0]]
    X, Y = S2.C.newton(Ks, k, 6, cd, yd, pc, h, x0, y0, prg, ou); chk = lambda r: CE.checkE(Ks[gR], Ks[gM], Ks[cd], Ks[yd], k, 6, prg, ou, pc, h, r[:6], r[6:], X, Y, detail=True)[:4]
    rad = iv(x['radii']['rR']) + iv(x['radii']['rI']); best = None
    for _ in range(rounds):
        ok, wr, A, M = chk(rad)
        if not ok: break
        best = rad; new = [(103 * (A[a] + sum(M[a][b] * rad[b] for b in range(12)) // S2.ONE + 1)) // 100 + 2 for a in range(12)]
        if all(n >= .97 * r for n, r in zip(new, rad)): break
        rad = [min(a, b) for a, b in zip(new, rad)]
    if best is None: return None, 'check fails after cleaning', None
    m = ratios(par, path, X, Ks, best); r = dict(box=dict(pc=pc, h=h), seed=dict(x0=[list(v) for v in x0], Y0=[[list(v) for v in w] for w in y0]), radii=dict(rR=best[:6], rI=best[6:]))
    return (r if max(q[0] for q in m) <= 1 else None), 'tight', m


if __name__ == '__main__':
    import gzip, json, sys, time
    z = [json.loads(l) for l in open(sys.argv[1]) if l.strip()][int(sys.argv[3])]; op = gzip.open if sys.argv[2].endswith('.gz') else open; rec = next(d for d in map(json.loads, op(sys.argv[2], 'rt')) if d['id'] == z['cert_id'])
    R = dict(rec, cls='mix1'); R['centre'] = L.centre(R); par = TV.Parent(R); O = sorted(z['open'], key=lambda o: -len(o['path'])); print('LIFT', z['cert_id'], z['lift'])
    for o in O[:1] + O[len(O) // 2:len(O) // 2 + 1]:
        p0 = [(int(a), bool(h)) for a, h in o['path']]
        for d in [int(v) for v in sys.argv[4].split(',')]:
            p = list(p0[:d])
            while len(p) < d: n = [sum(1 for a, _ in p if a == b) for b in range(3)]; p.append((min(range(3), key=lambda b: (n[b], b)), True))
            t = time.time(); x, inside = raw(par, p); r, why, m = tight(par, p)
            print('  depth', d, 'usual record', x is not None, 'inside', inside, '| tight:', 'INSIDE' if r else 'no', why, None if m is None else ' '.join('%.3g/%.2g' % q for q in m), 'secs %.1f' % (time.time() - t), flush=True)
