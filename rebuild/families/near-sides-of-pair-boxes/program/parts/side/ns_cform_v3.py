0
_P0 = NS['Piece']


class PieceC(_P0):
    def __init__(s, tb, P, cub=False, fold=False):
        _P0.__init__(s, tb, P, cub, fold)
        if cub and s.l3 > 0:
            XG, KT, D_ = NS['XG'], NS['KT'], NS['D']; c2, h2 = tb['box'][2]; t = KT.tdP(c2, h2, s.P); a = [x / D_ for x in t.a]
            x0 = a[0] ** (1 / 3); x3 = a[3] / (3 * x0 * x0); x9 = (a[9] - 3 * x0 * x3 * x3) / (3 * x0 * x0)

            k = 5 * a[3] ** 3 / (81 * x0 ** 8); S = XG.GQ(0, [round(v * D_) for v in (x0, 0, 0, x3, 0, 0, 0, 0, 0, x9)], [0] * 10, 0)
            d = XG.addE(XG.mul(XG.mul(S, S), S), XG.neg(t)); u, l = XG.uQ(d), XG.lQ(S); r = math.ceil(u / (Fr(3, 4) * l * l) * D_) + 1; cG = XG.GQ(0, list(S.a), [0] * 10, r); E = s.E
            s.cS, s.cr = S, r; c8 = XG.GQ(0, [8 * v for v in S.a], [0] * 10, 8 * r); s.E = KT.EV((E.l[0], E.l[1], 8 * E.l[2]), (E.h[0], E.h[1], 8 * E.h[2]), E.F1, E.F2, XG.mul(c8, c8), c8)
        elif cub:
            XG, KT = NS['XG'], NS['KT']; E = s.E; g = E.G3; c8 = XG.GQ(0, [8 * v for v in g.a], [0] * 10, 8 * g.r); s.E = KT.EV((E.l[0], E.l[1], 8 * E.l[2]), (E.h[0], E.h[1], 8 * E.h[2]), E.F1, E.F2, XG.mul(c8, c8), c8)

    def td(s):
        XG, MQ, M = NS['XG'], NS['MQ'], NS['M']; return M(MQ((0, 0, 3), XG.GQ(0, [NS['D'] // 512] + [0] * 9, [0] * 10, 0)))


NS['Piece'] = PieceC
