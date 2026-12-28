# rows_fbn_r1.py (written by make_fbn_v1.py): the ten standard equations in scaled standard unknowns along the fold sheet, parameters (dl, s, t); see make_fbn_v1.py.
NX = 10
NP = 3
PARAMS = ('dl', 's', 't')


SC, TC, RS, RT = 0.15999984741210938, 0.069000244140625, 32.0, 32.0
CF = [[0.12184112154045579, 0.07750673962164001, 0.010794981828439631, 0.0006713749280606862, 0.00010230358293483732], [-0.004351853788648441, -0.0026215810794383287, -0.0005261618207441643, -9.571216924086912e-05, -9.656927431933582e-06], [-0.0006488063454526127, -0.0003611406909840298, -6.099090933275875e-05, -9.259627404389903e-06, -4.5714205043623224e-07], [-5.863213118573185e-06, 4.458232069737278e-06, 3.915575689461548e-06, 1.1163556337123737e-06, 2.258166205137968e-07], [3.6538740459945984e-06, 2.7292853701510467e-06, 6.942718755453825e-07, 1.1650809028651565e-07, 2.4429027689620852e-08]]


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
