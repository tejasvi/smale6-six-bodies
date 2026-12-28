"""corner chart S (weights e^2 q^4) on the LN pins, do not edit): divided fibre
rows of the lower-neck charts O, S and the resolved chart HR, and the HR kill polynomials. Ring operations only (+, -, *
and integers), so the functions run on polynomial models, jets, the exact Laurent polynomials of the verifier and on
Python complex numbers."""


def _pw(x, k, cache, key):
    """x^k by repeated squaring (cached per name)."""
    ck = (key, k)
    if ck in cache:
        return cache[ck]
    r = None
    b = x
    e = k
    while e:
        if e & 1:
            r = b if r is None else r * b
        e >>= 1
        if e:
            b = b * b
    cache[ck] = r
    return r


def rows_Ses(V):
    """corner chart S on the LN pins (g = e, s = q^4): rows r12 r13 r23 Gc L1Wi L2cWi divided by their lowest e^i sL^j (EXACT, ses_codegen_v1)."""
    g = V['g']
    s = V['s']
    m2 = V['m2']
    m3 = V['m3']
    U2 = V['U2']
    U3 = V['U3']
    X = V['X']
    Y = V['Y']
    C12 = V['C12']
    C13 = V['C13']
    C23 = V['C23']
    Wi = V['Wi']
    _c = {}
    P_C12_2 = _pw(C12, 2, _c, 'C12')
    P_C12_3 = _pw(C12, 3, _c, 'C12')
    P_C13_2 = _pw(C13, 2, _c, 'C13')
    P_C13_3 = _pw(C13, 3, _c, 'C13')
    P_C23_2 = _pw(C23, 2, _c, 'C23')
    P_C23_3 = _pw(C23, 3, _c, 'C23')
    P_U2_2 = _pw(U2, 2, _c, 'U2')
    P_U2_4 = _pw(U2, 4, _c, 'U2')
    P_U3_2 = _pw(U3, 2, _c, 'U3')
    P_U3_4 = _pw(U3, 4, _c, 'U3')
    P_X_2 = _pw(X, 2, _c, 'X')
    P_X_3 = _pw(X, 3, _c, 'X')
    P_Y_2 = _pw(Y, 2, _c, 'Y')
    P_Y_3 = _pw(Y, 3, _c, 'Y')
    P_g_2 = _pw(g, 2, _c, 'g')
    P_g_4 = _pw(g, 4, _c, 'g')
    P_g_6 = _pw(g, 6, _c, 'g')
    P_s_2 = _pw(s, 2, _c, 's')
    P_s_3 = _pw(s, 3, _c, 's')
    P_s_5 = _pw(s, 5, _c, 's')
    x0 = P_U2_2
    x1 = P_X_2
    x2 = x0*x1
    x3 = P_C12_2
    x4 = P_U2_4
    x5 = P_g_2
    x6 = x3*x5
    x7 = P_s_2
    x8 = x1*x7
    x9 = P_g_4
    x10 = P_U3_2
    x11 = P_Y_2
    x12 = x10*x11
    x13 = P_C13_2
    x14 = P_U3_4
    x15 = x13*x5
    x16 = x11*x7
    x17 = P_C23_2
    x18 = x12*x2
    x19 = x0*x10
    x20 = m3*x0
    x21 = P_X_3
    x22 = m2*x21
    x23 = x10*x22
    x24 = P_C23_3
    x25 = m3*x24
    x26 = Wi*x19
    x27 = P_g_6
    x28 = P_C12_3
    x29 = P_s_3
    x30 = x28*x29
    x31 = x27*x30
    x32 = x30*x9
    x33 = P_C13_3
    x34 = x21*x29
    x35 = x27*x34
    x36 = x22*x31
    x37 = m3*x33
    x38 = x35*x37
    x39 = x12*x4
    return [-(x2) + x0*x3 + -(x4*x6) + -(x6*x8) + x0*x1*x3*x7*x9, -(x12) + x10*x13 + -(x14*x15) + -(x15*x16) + x10*x11*x13*x7*x9, -(x18) + -(x1*x14*x17) + -(x11*x17*x4) + x0*x1*x10*x17 + x0*x10*x11*x17, x19 + x23 + P_Y_3*x20, x26 + x19*x36 + x19*x38 + x25*x4 + -(x19*x25) + -(x19*x32) + -(x23*x32) + -(x26*x35) + x10*x31*x4 + -(x20*x33*x34*x9), -(Wi*x39) + -(x36*x39) + -(x38*x39) + -(x14*x2*x25) + -(x16*x2*x37) + -(m2*x12*x28*x8) + -(P_s_5*x18*x27*x28) + m2*x10*x11*x28*x4 + m3*x0*x1*x14*x33 + m3*x10*x11*x24*x4 + x10*x11*x28*x29*x4*x9 + Wi*x10*x11*x21*x27*x29*x4 + m3*x11*x21*x29*x33*x4*x9 + m2*x0*x10*x11*x21*x28*x29*x9]

LEADS_Ses = [(6, 2), (6, 2), (12, 4), (8, 3), (4, 0), (10, 2)]   # lowest (e, sL) powers removed per row

CHARTS = ('Ses',)
