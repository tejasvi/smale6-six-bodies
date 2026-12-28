cr = lambda w: [abs(w) ** (1 / 3) * np.exp(1j * (np.angle(w) + 2 * np.pi * k) / 3) for k in range(3)]
sq = lambda w: [np.sqrt(complex(w)), -np.sqrt(complex(w))]

def starts(e):
    a = 1 + e
    b = -m3 * a / (m1 * a + m2)
    M = m1 * a + m2
    out = []
    for x in (a, -a):
        for y in cr(-(m1 + m2 * x ** 3 / a) * b / m3):
            for p in sq(a * x ** 2 / ((a - 1) * (x ** 2 - a))):
                for q in sq(b * y ** 2 / ((b - 1) * (y ** 2 - b))):
                    for r in sq(a * b * x ** 2 * y ** 2 / ((b - a) * (a * y ** 2 - b * x ** 2))):
                        out.append((0, (x, y, p, q, r)))
    for y in cr(-m1 * b / m3):
        k1 = b * y ** 2 * M * a ** 2
        for q in sq(b * y ** 2 / ((b - 1) * (y ** 2 - b))):
            k2 = -q ** 3 * m3 * a * (b ** 2 - y ** 2)
            for x in sq(-(k2 / k1) ** 2 * (a - 1) ** 3):
                p = (x ** 2 * k2 / k1) / (-x ** 2 / (a - 1))
                for r in sq(b * x ** 2 / (b - a)):
                    out.append((1, (x, y, p, q, r)))
    for w in cr(-m2 * b / (m3 * a)):
        for p in sq(a / (a - 1)):
            for q in sq(b / (b - 1)):
                for kap in sq(a * b * w ** 2 / ((b - a) * (a * w ** 2 - b))):
                    x = p ** 3 * b * w ** 2 * M / (kap ** 3 * m3 * a * (a ** 2 * w ** 2 - b ** 2))
                    out.append((2, (x, w * x, p, q, kap * x)))
    for w in sq(b / a):
        for x in cr(-m1 / (m2 / a + m3 * w ** 3 / b)):
            y = w * x
            for p in sq(a * x ** 2 / ((a - 1) * (x ** 2 - a))):
                for r in cr(-p ** 3 * b * y ** 2 * M * (a ** 2 - x ** 2) / (m3 * a * (a ** 2 * y ** 2 - b ** 2 * x ** 2))):
                    y1 = np.sqrt((b * x ** 2 + a * b * x ** 2 * y ** 2 / ((b - a) * r ** 2)) / a)
                    y1 = y1 if abs(y1 - y) < abs(y1 + y) else -y1
                    for q in sq(b * y ** 2 / ((b - 1) * (y ** 2 - b))):
                        out.append((3, (x, y1, p, q, r)))
    for y in sq(b):
        for x in cr(-(m1 + m3 * y ** 3 / b) * a / m2):
            for p in sq(a * x ** 2 / ((a - 1) * (x ** 2 - a))):
                for q in cr(-p ** 3 * b * y ** 2 * M * (a ** 2 - x ** 2) / (m3 * a * x ** 2 * (b ** 2 - y ** 2))):
                    y1 = np.sqrt(b + b * y ** 2 / ((b - 1) * q ** 2))
                    y1 = y1 if abs(y1 - y) < abs(y1 + y) else -y1
                    for r in sq(a * b * x ** 2 * y ** 2 / ((b - a) * (a * y ** 2 - b * x ** 2))):
                        out.append((4, (x, y1, p, q, r)))
    return np.array([g for g, _ in out]), np.array([v for _, v in out], dtype=complex)

def FJ(v, e):
    x, y, p, q, r = v.T
    a = 1 + e
    M = m1 * a + m2
    b = -m3 * a / M
    n = len(x)
    f = np.stack([p ** 2 * e * (x ** 2 - a) - a * x ** 2, q ** 2 * (b - 1) * (y ** 2 - b) - b * y ** 2,
                  r ** 2 * (b - a) * (a * y ** 2 - b * x ** 2) - a * b * x ** 2 * y ** 2,
                  p ** 3 * b * y ** 2 * M * (a - x) * (a + x) + q ** 3 * m3 * a * x ** 2 * (b ** 2 - y ** 2) + r ** 3 * m3 * a * (a ** 2 * y ** 2 - b ** 2 * x ** 2),
                  m1 + m2 * x ** 3 / a + m3 * y ** 3 / b], 1)
    J = np.zeros((n, 5, 5), dtype=complex)
    J[:, 0, 0], J[:, 0, 2] = p ** 2 * e * 2 * x - 2 * a * x, 2 * p * e * (x ** 2 - a)
    J[:, 1, 1], J[:, 1, 3] = q ** 2 * (b - 1) * 2 * y - 2 * b * y, 2 * q * (b - 1) * (y ** 2 - b)
    J[:, 2, 0], J[:, 2, 1] = -r ** 2 * (b - a) * 2 * b * x - 2 * a * b * x * y ** 2, r ** 2 * (b - a) * 2 * a * y - 2 * a * b * x ** 2 * y
    J[:, 2, 4] = 2 * r * (b - a) * (a * y ** 2 - b * x ** 2)
    J[:, 3, 0] = -2 * x * p ** 3 * b * y ** 2 * M + q ** 3 * m3 * a * 2 * x * (b ** 2 - y ** 2) - r ** 3 * m3 * a * 2 * b ** 2 * x
    J[:, 3, 1] = 2 * y * p ** 3 * b * M * (a ** 2 - x ** 2) - 2 * y * q ** 3 * m3 * a * x ** 2 + 2 * y * r ** 3 * m3 * a ** 3
    J[:, 3, 2], J[:, 3, 3] = 3 * p ** 2 * b * y ** 2 * M * (a ** 2 - x ** 2), 3 * q ** 2 * m3 * a * x ** 2 * (b ** 2 - y ** 2)
    J[:, 3, 4] = 3 * r ** 2 * m3 * a * (a ** 2 * y ** 2 - b ** 2 * x ** 2)
    J[:, 4, 0], J[:, 4, 1] = 3 * m2 * x ** 2 / a, 3 * m3 * y ** 2 / b
    return f, J

def newton(v, e, it=12):
    st = np.ones(len(v))
    for _ in range(it):
        f, J = FJ(v, e)
        s = np.abs(v)
        J = J * s[:, None, :]
        m = np.abs(J).max(axis=2)
        J, f = J / m[:, :, None], f / m
        try:
            d = np.linalg.solve(J, -f[:, :, None])[:, :, 0]
        except np.linalg.LinAlgError:
            return v, np.ones(len(v))
        st = np.abs(d).max(axis=1)
        k = np.minimum(1, 0.3 / np.maximum(st, 1e-300))
        v = v + k[:, None] * d * s
    return v, st

def reps(g, v):
    keep = []
    for i in range(len(v)):
        w = v[i]
        if not any(min(np.max(np.abs(w - v[j]) / (np.abs(w) + np.abs(v[j]))), np.max(np.abs(w * [1, 1, -1, -1, -1] - v[j]) / (np.abs(w) + np.abs(v[j])))) < 1e-6 for j in keep):
            keep.append(i)
    return g[keep], v[keep]
