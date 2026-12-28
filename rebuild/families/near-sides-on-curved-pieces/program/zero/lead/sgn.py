from xlean import *
def gR5(X, rho3):
    one = W(1); z2, z3 = X['x2'] * (X['d25'] * X['d25']), X['x3'] * (X['d35'] * X['d35']); G2 = X['x2'] * z2
    N_ = (rho3 * X['x3']) * ((X['c23'] - X['c12']) * (z3 - z2) - (G2 * (X['c13'] - X['c12'])) * (z3 - one)); return N_ * inv(G2 * (one - X['c25']))
def chkS2(st, e, B, r, ref=0):

    try: X, U, O0, Cd, td, E, rho2, rho3, R5, Jm = own2(st, e, B, r, ref); M.E = E; g = gR5(X, rho3).x.g
    except (EN.Fail, AssertionError, No): return False, None, 9.
    for a, c in ((0, 1), (0, -1), (1, 0)):
        if V8.HG.reNeg(a, c, V8.convG(g)): return True, (a, c), 0.
    im = abs(g.b[0]); rad = sum(math.hypot(g.a[i], g.b[i]) for i in range(1, 10)) + g.r; return False, None, float(rad / max(im, 1))
