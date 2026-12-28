"""Exact twin of one bound (Moebius cap) that modkill3_v1.py uses."""
def make_capm(K, zero, one):
    def cI(q):
        return (q, q)

    def modhi(Re, Im):
        return K.modI(K.addI(K.sqI(Re), K.sqI(Im)))[1]

    def G_of(P, Q, R, S, lo, hif, hi):
        if not (R + lo * S > 0 and S > 0):
            return None
        g = (P + lo * Q) / (R + lo * S)
        if hif:
            if not (R + hi * S > 0):
                return None
            g2 = (P + hi * Q) / (R + hi * S)
        else:
            g2 = Q / S
        return g if g >= g2 else g2

    def kill(yq, m, PreI, PimI, QreI, QimI, R, S):
        if not (yq[0] and m['m3hi'][0]):
            return False, None
        P = modhi(PreI, PimI)
        Q = modhi(QreI, QimI)
        G = G_of(P, Q, R, S, m['m2lo'], m['m2hi'][0], m['m2hi'][1])
        if G is None:
            return False, None
        r = yq[1] * G ** 3
        return r < 64, r / 64

    def far(yq, m, X2, E, U2, V2, ZU, ZV, Sil):
        TS = K.subI(cI(one), K.mulI(X2, E))
        if not (TS[0] > 0):
            return False, None
        iT = (one / TS[1], one / TS[0])
        DU = K.mulI(K.mulI(ZU, E), iT)
        DV = K.mulI(K.mulI(ZV, E), iT)
        U3 = K.addI(U2, DU)
        V3 = K.addI(V2, DV)
        K3 = (m['m3lo'], m['m3hi'][1])
        two = cI(2 * one)
        PreI = K.addI(cI(4 * one), K.mulI(two, K.mulI(K3, K.subI(E, U3))))
        PimI = K.mulI(cI(-2 * one), K.mulI(K3, V3))
        K3E = K.mulI(K3, E)
        QreI = K.subI(K.subI(two, K.mulI(two, K.mulI(X2, U2))), K.mulI(K3E, ZU))
        QimI = K.subI(K.mulI(cI(-2 * one), K.mulI(X2, V2)), K.mulI(K3E, ZV))
        m3l = m['m3lo'] * Sil
        return kill(yq, m, PreI, PimI, QreI, QimI, 1 + 2 * m3l, 2 + m3l)

    def near(yq, m, X2, X3, T, U2, V2, U3, V3, DU, DV):
        M3 = (m['m3lo'], m['m3hi'][1])
        two = cI(2 * one)
        PreI = K.addI(cI(4 * one), K.mulI(two, K.mulI(M3, K.subI(cI(one), K.mulI(X3, U3)))))
        PimI = K.mulI(cI(-2 * one), K.mulI(M3, K.mulI(X3, V3)))
        M3T = K.mulI(M3, T)
        QreI = K.subI(K.subI(two, K.mulI(two, K.mulI(X2, U2))), K.mulI(M3T, DU))
        QimI = K.subI(K.mulI(cI(-2 * one), K.mulI(X2, V2)), K.mulI(M3T, DV))
        return kill(yq, m, PreI, PimI, QreI, QimI, 1 + 2 * m['m3lo'], 2 + m['m3lo'])

    return dict(far=far, near=near, G_of=G_of)
