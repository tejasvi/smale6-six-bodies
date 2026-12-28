Q30 = 1 << 30
rq = lambda c: 1449 * c[5] // 1024 + 1

def upz(x, y):
    x, y = abs(x), abs(y)
    return y + x // 2 + 1 if x <= y else x + y // 2 + 1

def off(G1, G2, x, c):
    d1, d2 = c[0] - x[0], c[1] - x[1]
    return c[3] - x[3] - G1[0] * d1 - G2[0] * d2, c[4] - x[4] - G1[1] * d1 - G2[1] * d2

def at_a(x, c, o, q):
    k, c0, c1, c2, c3, r = q
    n1, n2, h, d, e = c[0] - x[0], c[1] - x[1], x[2], rq(x) * Q30, rq(x)
    s, u = rq(c), c[2]
    return (k, (c0[0] + ((c1[0] * n1 + c2[0] * n2) // h + (c3[0] * o[0] - c3[1] * o[1]) // d), c0[1] + ((c1[1] * n1 + c2[1] * n2) // h + (c3[0] * o[1] + c3[1] * o[0]) // d)),
            (c1[0] * u // h, c1[1] * u // h), (c2[0] * u // h, c2[1] * u // h), (c3[0] * s // e, c3[1] * s // e), r)

def ap1(d, e, sg):
    E = upz(d[2][0] - sg * e[2][0], d[2][1] - sg * e[2][1]) + upz(d[3][0] - sg * e[3][0], d[3][1] - sg * e[3][1]) + upz(d[4][0] - sg * e[4][0], d[4][1] - sg * e[4][1]) + d[5] + e[5] + 20
    return E * E < (d[1][0] - sg * e[1][0]) ** 2 + (d[1][1] - sg * e[1][1]) ** 2

ldr = lambda d: d[5] + upz(*d[2]) + upz(*d[3]) + upz(*d[4]) + 10

def mix(d, e, sg):
    if not ((2 <= d[0] <= 4 and e[0] == d[0] + 3) or (2 <= e[0] <= 4 and d[0] == e[0] + 3)):
        return False
    p, q, x, y = ldr(d), ldr(e), d[1], e[1]
    E = p * upz(*y) + q * upz(*x) + p * q
    return E * E < (x[0] * y[0] - x[1] * y[1] - sg * (1 << 120)) ** 2 + (x[0] * y[1] + x[1] * y[0]) ** 2

def apart(R, S):
    for d, e in ((R[0], S[0]), (R[1], S[1])):
        if d[0] == e[0] and ap1(d, e, 1):
            return True
    f = [(d, e) for d in R for e in S if d[0] == e[0]]
    g = [(d, e) for d in R for e in S if d[0] != e[0]]
    return (any(ap1(d, e, 1) for d, e in f) or any(mix(d, e, 1) for d, e in g)) and (any(ap1(d, e, 1 if d[0] <= 1 else -1) for d, e in f) or any(mix(d, e, -1) for d, e in g))

def on(G1, G2, x, c, mv):
    o = off(G1, G2, x, c)
    return [at_a(x, c, o, q) for q in mv]
