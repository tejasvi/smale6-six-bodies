import sys, os, json, math, cmath, time, collections
AA = sys.argv[1:]; sys.argv = ['x']
exec(compile(open(__import__('near_home').TWIN + 'ns_tree_v13.py').read().split("def cut(X, k):")[0], 'ns_tree_v13', 'exec'))

def rs(v):
    g = v.x.g; c = max(1, math.hypot(g.a[0], g.b[0])); return min(3.0, (g.r + sum(math.hypot(x, y) for x, y in zip(g.a[1:], g.b[1:]))) / c)

def close(P, side, m):

    bad = 60.0; Fo = {}
    try:
        Dg = NS['PF'].pieceB(NS['XG'], 0, 0, 0, TB['dR'][11], TB['dI'][11], TB['rR'][11], TB['rI'][11], tuple(Fr(x) for x in P)); dn = max(1, math.hypot(Dg.a[0], Dg.b[0])); bad = 60 + min(20.0, sum(math.hypot(Dg.a[i], Dg.b[i]) for i in range(1, 10)) / dn)
        pc = NS['Piece'](TB, list(P), True); T.M.E = pc.E; bad = 40 + min(9.0, float(pc.rho) / 2 ** 60 * 100) + 3 * sum(math.hypot(pc.S.a[i], pc.S.b[i]) for i in range(1, 10)) / max(1, math.hypot(pc.S.a[0], pc.S.b[0])); F, st = NS['refine'](pc, m, N.ORDER)
        if F is None: return False, 'refine', bad
        bad = 30 + min(9.0, 30 * rs(F['ep'])); r = NS['bfN'](pc, F, side == 'B'); g = r['r50'].x.g; bad = 20 + 2 * rs(r['r50']) + 2 * rs(r['j0'])
        if sgn(g): return True, 'S', 0
        res, fb = piece_b(TB, list(P), side, m, first=True, info=Fo); op = [x for x in res if not x[2]]
        if not op: return True, 'L' + fb + ' ' + '/'.join(sorted(set(x[4]['way'] for x in res))), 0
        A = Fo['A']; bad = 10 + rs(A['C0']) + rs(A['Q']) + rs(A['j']); z = Fo.get('Z', {}).get((op[0][0], op[0][1]))
        if z is not None: bad = 1 + rs(z['b']) + rs(z['V3']) + rs(z['V4']) + rs(z['T3']) * .5 + rs(z['t0'])
        return False, 'open ' + op[0][0] + ' ' + str(op[0][3]).split(' t0 ')[0], bad
    except EN.Fail as ex:
        if 'A' in Fo: bad = 10 + rs(Fo['A']['C0']) + rs(Fo['A']['Q']) + rs(Fo['A']['j'])
        return False, 'fail ' + str(ex), bad
    except (ZeroDivisionError, OverflowError, ValueError, KeyError, IndexError) as ex: return False, 'num ' + type(ex).__name__, bad

def best_cut(P, op, side):
    best = None
    for ax in range(3):
        kid = [(Q, [close(Q, side, bool(m)) for m in op]) for Q in (half(P, ax, -1), half(P, ax, 1))]; sc = (sum(x[2] for _, c in kid for x in c), ax)
        if best is None or sc < best[0]: best = (sc, ax, kid)
    return best

def work2(job):
    path, P, how, side, D, c = job
    if c is None: c = [close(P, side, bool(m)) for m in (0, 1)]; how = tuple(x[1] if x[0] else None for x in c); c = [x for x in c if not x[0]]
    else: c = [x for x in c if not x[0]]
    op = [m for m in (0, 1) if how[m] is None]
    if not op or len(path) // 2 >= D: return dict(path=path, P=[str(x) for x in P], how=list(how), ok=not op, why=[x[1] for x in c], s=0), []
    t0 = time.time(); _, ax, kid = best_cut(P, op, side); ch = []
    for s, (Q, cc_) in zip('01', kid):
        h2 = list(how)
        for m, x in zip(op, cc_): h2[m] = x[1] if x[0] else None
        ch.append((path + '%d%s' % (ax, s), Q, tuple(h2), side, D, cc_))
    return dict(path=path, P=[str(x) for x in P], how=list(how), ok=False, why=[x[1] for x in c], ax=ax, s=round(time.time() - t0, 2)), ch

def half(P, ax, s): Q = list(P); h = P[3 + ax] / 2; Q[ax] = P[ax] + s * h; Q[3 + ax] = h; return tuple(Q)

if __name__ == '__main__':
    tube, side, outf, D, np_ = AA[0], AA[1], AA[2], int(AA[3]), int(AA[4]); root = tuple(Fr(x) for x in (0, 0, 0, 1, 1, 1)); t0 = time.time(); lv = opn = ev = 0; vo = 0.0; tot = collections.Counter()
    with Pool(np_, init, (tube,)) as pool, open(outf, 'w') as f:
        pend = collections.deque([pool.apply_async(work2, (('', root, (None, None), side, D, None),))])
        while pend:
            r = pend.popleft()
            if not r.ready():
                r.wait(.01)
                if not r.ready(): pend.append(r); continue
            rec, ch = r.get(); ev += 1; f.write(json.dumps(rec) + '\n')
            if not ch:
                lv += 1; v = float(Fr(rec['P'][3]) * Fr(rec['P'][4]) * Fr(rec['P'][5]))
                if not rec['ok']: opn += 1; vo += v
                tot[' / '.join((x or 'open').split(' ')[0] for x in rec['how'])] += 1
            pend.extend(pool.apply_async(work2, (j,)) for j in ch)
            if ev % 200 == 0: f.flush(); print('nodes', ev, 'leaves', lv, 'open', opn, 'pending', len(pend), 'sec %.0f' % (time.time() - t0), flush=True)
    print('DONE nodes', ev, 'leaves', lv, 'open', opn, 'share of volume open %.2e' % vo, 'sec %.0f' % (time.time() - t0)); print(tot.most_common(12))
