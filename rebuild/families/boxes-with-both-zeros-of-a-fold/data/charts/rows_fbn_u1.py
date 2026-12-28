# rows_fbn_u1.py (written by make_fbn_v1.py): the ten standard equations in scaled standard unknowns along the fold sheet, parameters (dl, s, t); see make_fbn_v1.py.
NX = 10
NP = 3
PARAMS = ('dl', 's', 't')


SC, TC, RS, RT = 0.15999984741210938, 0.0, 32.0, 16.0
CF = [[0.0, 0.05348280239923042, 0.12191700676703476, -0.18136732564926206, 0.13226441951974266], [0.0, -0.007588403028421453, 0.028810490636715258, -0.06816866039025626, 0.05157132980184542], [0.0, -0.0014149710632409551, 0.006040936042154499, -0.014365721565809508, 0.01099702147894277], [0.0, -5.556717951549217e-05, 0.0002537972150093992, -0.0005842853015565197, 0.00046515276699210517], [0.0, 1.3147442587069236e-05, -8.952548341767397e-05, 0.00022196482223080238, -0.00016873529875738313]]


def sheet(s, t):
    a = (s - SC) * RS; b = (t - TC) * RT; r = None
    for row in reversed(CF):
        q = None
        for c in reversed(row): q = c if q is None else q * b + c
        r = q if r is None else r * a + q
    return r


def x_of_u(u, p):
    s = p[1]; return [u[0] * s, u[1] * s, u[2], u[3] / s ** 3, u[4] / s ** 2] + [u[k] for k in range(5, 10)]
def u_of_x(x, p):
    s = p[1]; return [x[0] / s, x[1] / s, x[2], x[3] * s ** 3, x[4] * s ** 2] + [x[k] for k in range(5, 10)]


def rows(x, p):
    x0, x1, x2, x3, x4, x5, x6, x7, x8, x9 = [x[i] for i in range(10)]
    dl, s, t = p
    W = sheet(s, t) * (1 + dl)
    s2 = s * s; s3 = s2 * s
    v0 = t * x0; v1 = (1 - t) * x1; v2 = s * W * x2; v3 = s * ((1 - W * s3) * x3); r01 = s2 * x4
    T0 = v1 * r01 + v2 * x5 + v3 * x6
    T1 = v0 * r01 + v2 * x7 + v3 * x8
    T2 = v0 * x5 + v1 * x7 + v3 * x9
    T3 = v0 * x6 + v1 * x8 + v2 * x9
    b01 = s2 + x0 * x1; b02 = s + x0 * x2; b12 = s + x1 * x2; b03 = 1 + s2 * (x0 * x3); b13 = 1 + s2 * (x1 * x3); b23 = 1 + s3 * (x2 * x3)
    return [v0 + v1 + v2 + v3, T1 - T0, T2 - T0, T3 - T0,
            s2 * (((x4 * x4) * x4) * (b01 * b01)) - 1,
            ((x5 * x5) * x5) * (b02 * b02) - s2,
            ((x6 * x6) * x6) * (b03 * b03) - 1,
            ((x7 * x7) * x7) * (b12 * b12) - s2,
            ((x8 * x8) * x8) * (b13 * b13) - 1,
            ((x9 * x9) * x9) * (b23 * b23) - 1]
