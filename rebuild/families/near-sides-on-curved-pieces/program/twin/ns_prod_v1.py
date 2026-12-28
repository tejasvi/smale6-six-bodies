import sys, os, json, math, cmath, time, collections
_AA = sys.argv[1:]; sys.argv = ['x']
exec(compile(open(__import__('near_home').TWIN + 'ns_tree_v15.py').read().split("if __name__ == '__main__':")[0], 'ns_tree_v15', 'exec'))
XG, KT, D60 = NS['XG'], NS['KT'], 1 << 60

class PieceX(_P0):

    def __init__(s, tb, P, cub=True, fold=False):
        _P0.__init__(s, tb, P, cub, fold); c2, h2 = tb['box'][2]; t = KT.tdP(c2, h2, s.P); E = s.E; s.E0 = E; s.g8 = None
        if s.l3 > 0:
            a = [x / D60 for x in t.a]; x0 = a[0] ** (1 / 3); x3 = a[3] / (3 * x0 * x0); x9 = (a[9] - 3 * x0 * x3 * x3) / (3 * x0 * x0); S = XG.GQ(0, [round(8 * v * D60) for v in (x0, 0, 0, x3, 0, 0, 0, 0, 0, x9)], [0] * 10, 0)
            R = XG.addE(XG.mul(XG.mul(S, S), S), XG.neg(XG.mul(XG.gint(512), t))); u, l = XG.uQ(R), XG.lQ(S); r = 4 * u * D60 / (3 * l * l); r = -((-r.numerator) // r.denominator)
            s.g8 = (S, r); g = XG.GQ(0, list(S.a), [0] * 10, S.r + r)
        else: g = XG.mul(XG.gint(8), E.G3)
        s.E = KT.EV((E.l[0], E.l[1], 8 * E.l[2]), (E.h[0], E.h[1], 8 * E.h[2]), E.F1, E.F2, XG.mul(g, g), g)
    def td(s): return NS['M'](NS['MQ']((0, 0, 3), XG.GQ(0, [1 << 51] + [0] * 9, [0] * 10, 0)))

NS['Piece'] = PieceX
ORD = [[], ['yd', 'e2'], ['ph', 'ya', 'yb', 'yd', 'e2'], ['al', 'ph', 'ya', 'yb', 'yd', 'e2', 'yd', 'e2'], ['al', 'ph', 'ya', 'yb', 'yd', 'e2', 'ph', 'ya', 'yb', 'yd', 'e2', 'yd', 'e2'], list(N.ORDER)]
def close(P, side, m):

    bad = 60.0; Fo = {}
    try:
        Dg = NS['PF'].pieceB(NS['XG'], 0, 0, 0, TB['dR'][11], TB['dI'][11], TB['rR'][11], TB['rI'][11], tuple(Fr(x) for x in P)); dn = max(1, math.hypot(Dg.a[0], Dg.b[0])); bad = 60 + 10 * math.log1p(sum(math.hypot(Dg.a[i], Dg.b[i]) for i in range(1, 10)) / dn)
        pc = NS['Piece'](TB, list(P), True); T.M.E = pc.E; bad = 40 + 4 * math.log1p(float(pc.rho) / 2 ** 60 * 100) + 3 * sum(math.hypot(pc.S.a[i], pc.S.b[i]) for i in range(1, 10)) / max(1, math.hypot(pc.S.a[0], pc.S.b[0]))
        F, st = NS['refine'](pc, m, [])
        try:
            if sgn(NS['bfS'](pc, F, side == 'B')[0].x.g): return True, 'S', 0
        except EN.Fail: pass
        F, st = NS['refine'](pc, m, ORD[-1])
        if F is None: return False, 'refine', bad
        bad = 30 + 3 * rs(F['ep']); r50, j0 = NS['bfS'](pc, F, side == 'B'); bad = 20 + 2 * rs(r50) + 2 * rs(j0)
        if sgn(r50.x.g): return True, 'S', 0
        N.ORDER[:] = ORD[-1]; res, fb = piece_b(TB, list(P), side, m, first=True, info=Fo); op = [x for x in res if not x[2]]
        if not op: return True, 'L' + fb + ' ' + '/'.join(sorted(set(x[4]['way'] for x in res))), 0
        A = Fo['A']; bad = 10 + rs(A['C0']) + rs(A['Q']) + rs(A['j']); z = Fo.get('Z', {}).get((op[0][0], op[0][1]))
        dr = None
        if z is not None:
            bad = 1 + rs(z['b']) + rs(z['V3']) + rs(z['V4']) + rs(z['T3']) * .5 + rs(z['t0']); y = z['R'] if 'w2' in str(op[0][3]) else z['b']; g = y.x.g; sp = [math.hypot(g.a[i], g.b[i]) for i in (1, 2, 3)]
            if max(sp) * 2 > g.r: dr = [x / max(1, math.hypot(g.a[0], g.b[0]) + g.r) for x in sp]
        return False, 'open ' + op[0][0] + ' ' + str(op[0][3]).split(' t0 ')[0], bad, dr
    except EN.Fail as ex:
        if 'A' in Fo: bad = 10 + rs(Fo['A']['C0']) + rs(Fo['A']['Q']) + rs(Fo['A']['j'])
        return False, 'fail ' + str(ex), bad
    except (ZeroDivisionError, OverflowError, ValueError, KeyError, IndexError) as ex: return False, 'num ' + type(ex).__name__, bad

def dsp(P):

    g = NS['PF'].pieceB(NS['XG'], 0, 0, 0, TB['dR'][11], TB['dI'][11], TB['rR'][11], TB['rI'][11], tuple(Fr(x) for x in P)); return [math.hypot(g.a[i], g.b[i]) for i in (1, 2, 3)]

GUARD = float(os.environ.get('GUARD', '128'))
def widths(P): return [float(P[3]), float(P[4]), float(P[5]) / max(float(1 + P[2]), float(P[5]))]

def best_cut(P, op, side, par=()):

    w = widths(P); axes = [a for a in range(3) if not GUARD or w[a] * GUARD >= max(w)]
    kids = {ax: [(Q, [close(Q, side, bool(m)) for m in op]) for Q in (half(P, ax, -1), half(P, ax, 1))] for ax in axes}
    ncl = {a: sum(x[0] for _, c in k for x in c) for a, k in kids.items()}; tot = {a: sum(x[2] for _, c in k for x in c) for a, k in kids.items()}; mx = max(ncl.values()); cand = [a for a in axes if ncl[a] == mx]
    if mx == 0 and min(x[2] for k in kids.values() for _, c in k for x in c) >= 20: d = dsp(P); ax = max(axes, key=lambda a: d[a])
    else:
        dr = [x[3] for x in par if len(x) > 3 and x[3]]
        ax = max(cand, key=lambda a: sum(v[a] for v in dr)) if dr and len(cand) > 1 else min(cand, key=lambda a: (tot[a], a))
    return (tot[ax], ax), ax, kids[ax]

def work2(job):
    path, P, how, side, D, c = job
    if c is None: c = [close(P, side, bool(m)) for m in (0, 1)]; how = tuple(x[1] if x[0] else None for x in c)
    c = [x for x in c if not x[0]]; op = [m for m in (0, 1) if how[m] is None]
    if not op or len(path) // 2 >= D: return dict(path=path, P=[str(x) for x in P], how=list(how), ok=not op, why=[x[1] for x in c], s=0), []
    t0 = time.time(); _, ax, kid = best_cut(P, op, side, c); ch = []
    for s, (Q, cc_) in zip('01', kid):
        h2 = list(how)
        for m, x in zip(op, cc_): h2[m] = x[1] if x[0] else None
        ch.append((path + '%d%s' % (ax, s), Q, tuple(h2), side, D, cc_))
    return dict(path=path, P=[str(x) for x in P], how=list(how), ok=False, why=[x[1] for x in c], ax=ax, s=round(time.time() - t0, 2)), ch

_js = js
def js(m):
    f = _js(m); g = f['g']; return dict(f, g=dict(g, r=g['r'] + g['r'] // 500 + 8))
_src = open(__import__('near_home').TWIN + 'ns_label_v2g.py').read(); _i = _src.index('def piece_b('); _s2 = _src[_i:]
_s2 = _s2.replace("q9 = W(9) * (Z['al2'] * Z['j']); t0 = q9 * (Z['Yr'] * Z['U']); t1 = q9 * (Z['fY'] * Z['Wt'])", "q9 = Z['al2'] * Z['j']; t0 = W(9) * (q9 * (Z['Yr'] * Z['U'])); t1 = W(9) * (q9 * (Z['fY'] * Z['Wt']))")
a_ = _s2.index("                    try:\n                        iw, ial"); b_ = _s2.index("                    except EN.Fail: pass\n", a_) + len("                    except EN.Fail: pass\n"); _s2 = _s2[:a_] + _s2[b_:]
_s2 = _s2.replace("z_, C_, t_ = KT.qaP(cz, hz, P), KT.cdP(cC, hC, P), KT.tdP(ct, ht, P); v_ = XG_.mul(z_, C_)", "z_, C_, t_ = E.F1, E.F2, KT.tdP(ct, ht, P); v_ = XG_.mul(C_, z_)")
_s2 = _s2.replace("if XG_.lQ(E0.x.g) > 0: VOX[0] += 1; continue", "if XG_.lQ(E0.x.g) > 0: VOX[0] += 1; (info.__setitem__('void', True) if info is not None else None); continue")
_s2 = _s2.replace("L = dict(R3=R3,", "L = LL_ = dict(R3=R3,").replace("info.setdefault('Z', {})[(nm, l)] = dict(Z, t0=t0, t1=t1)", "info.setdefault('Z', {})[(nm, l)] = dict(Z, t0=t0, t1=t1); info.setdefault('al', {})[(nm, l)] = TT.cen(LL_['al'])")
exec(compile(_s2, 'piece_b_prod', 'exec'))
TT.cen = N.cen

def member(P, side, m, how):

    for od in ORD:
        N.ORDER[:] = od
        try:
            pc = NS['Piece'](TB, list(P), True); T.M.E = pc.E; F, st = NS['refine'](pc, m, od)
            if F is None: continue
            q = sgn(NS['bfS'](pc, F, side == 'B')[0].x.g)
            if q: return pc, F, st, ('s',) + tuple(q)
            if how == 'S' or len(od) < 5: continue
            Fo = {}; res, fb = piece_b(TB, list(P), side, m, first=True, info=Fo)
            if all(x[2] for x in res): return pc, F, st, ('l', fb, bool(Fo.get('void')), {(x[0], x[1]): (x[4], Fo['al'][(x[0], x[1])]) for x in res})
        except EN.Fail: continue
        except (ZeroDivisionError, OverflowError, ValueError, KeyError, IndexError): continue
    return None
