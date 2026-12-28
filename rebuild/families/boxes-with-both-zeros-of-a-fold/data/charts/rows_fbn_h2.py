# rows_fbn_h2.py (written by make_fbn_v1.py): the ten standard equations in scaled standard unknowns along the fold sheet, parameters (dl, s, t); see make_fbn_v1.py.
NX = 10
NP = 3
PARAMS = ('dl', 's', 't')


SC, TC, RS, RT = 0.2049999237060547, 0.26799964904785156, 16.0, 16.0
CF = [[1.2431229693702335, 0.684502809625883, 0.15037837337968085, 0.013285524553793948, -0.0018360986359766684], [-0.2575144485308556, -0.2340535414250553, -0.10057197636706405, -0.02207175933290273, -0.0009647760789448512], [0.0014840184785498423, 0.03175461400860513, 0.03292454675374756, 0.015348473309131805, 0.003181038307957351], [0.00950935037144518, 0.006174906376145373, -0.002901515677876887, -0.006028296505064645, -0.0027927341752729262], [-0.0021736512726420187, -0.004081595519892289, -0.001789631354768062, 0.00047983247623051284, 0.0003138569718430517]]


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
