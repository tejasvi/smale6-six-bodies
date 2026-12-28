# rows_fbn_w2.py (written by make_fbn_v1.py): the ten standard equations in scaled standard unknowns along the fold sheet, parameters (dl, s, t); see make_fbn_v1.py.
NX = 10
NP = 3
PARAMS = ('dl', 's', 't')


SC, TC, RS, RT = 0.05099964141845703, 0.3905000686645508, 256.0, 64.0
CF = [[8.939305489276194, 2.359208694191693, 0.3868304239376812, 0.04537764304950542, 0.0029300224350663484], [-0.15537497650257137, -0.09960737262190378, -0.0349845219980125, -0.008701121179910842, -0.0014093296667851973], [-0.0057017390654436895, -0.0018890274659497663, 0.0002492169123797794, 0.00045446210151567357, 0.00016097541083581746], [0.00026105982760782354, 0.0002784225744107971, 0.00012672734919760842, 2.4904851670726202e-05, -7.200942491181195e-07], [6.044324436516035e-06, -2.081239472317975e-06, -5.7938750614994206e-06, -3.980479959864169e-06, -1.1743522918550298e-06]]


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
