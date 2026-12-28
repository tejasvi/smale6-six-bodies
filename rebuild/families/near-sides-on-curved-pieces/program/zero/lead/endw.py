from xlean import *
class End:
    def __init__(s, Z, A, L, E):
        M.E = E; s.X = Ex(E); one = W(1); uF = W(2) * inv(one + inv(L['R3'])); s.bh = Z['bh']; s.r = Z['bh'] * (A['Yr'] * uF); s.f = Z['bh'] * (Z['fY'] * A['Wt']); b3 = (Z['bh'] * Z['bh']) * Z['bh']; s.s = (b3 * Z['S']) * inv((Z['cc'] * Z['cc']) * A['Wt']); s.q = (A['m1'] * (Z['om'] * (Z['GA'] - Z['GB']))) * ((A['Wt'] * A['Wt']) * A['Wt'])
        s.uq = [(z.x.e, upA(z), n) for z, n in ((s.r, 3), (s.f, 2), (s.s, 4))]; s.lq = lowA(s.q) / 9; s.eq = s.q.x.e; s.rr = [rr(z) for z in (Z['bh'], s.r, s.f, s.s, s.q)]
    def val(s, lo):

        if s.lq <= 0: return None
        t = Fr(0)
        for e, u, n in s.uq:
            b = s.X.bdQ(ade3(ade3(e, s.eq, -1), lo[0], -n))
            if b is None: return None
            t += u * b / lo[1] ** n
        return t / s.lq
