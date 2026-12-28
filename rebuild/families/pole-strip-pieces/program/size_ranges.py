"""Range of start masses for each disc of a finished piece (floats)."""
import re, sys, os, math, multiprocessing as MP
NUM = re.compile('(\\w+) := (?:\\(\\((-?\\d+|\\(-\\d+\\)) : ℚ\\) / (\\d+)\\)|(-?\\d+)|\\((-\\d+)\\))(?=[,\\s}])')

def fields(t):
    return {m.group(1): int(m.group(2).strip('()')) / int(m.group(3)) if m.group(3) else float(m.group(4) or m.group(5)) for m in NUM.finditer(t)}
OUTS = re.compile('\\((\\d+), (\\(-\\d+\\)|\\d+), (\\(-\\d+\\)|\\d+), (\\d+), (\\d+)\\)')
TW = 2.0 ** 64

def load(s):
    out = []
    k = 1
    while 'def N%d :' % k in s:
        i = s.index('def N%d :' % k)
        j = s.index('}', i)
        N = fields(s[i:j + 1])
        i2 = s.index('def D%d :' % k)
        o = s.index('outs := [', i2)
        e = s.index(']', o)
        L = {}
        for m in OUTS.finditer(s[o + 8:e]):
            L.setdefault(len(L), tuple((int(x.strip('()')) for x in m.groups())))
        j2 = s.index('N := N%d' % k, i2)
        D = fields(s[e:j2])
        out.append((N, D, L))
        k += 1
    return out
lo = lambda o: (math.hypot(o[1], o[2]) - o[4]) / TW
up = lambda o: (math.hypot(o[1], o[2]) + o[4]) / TW

def der(N):
    W = 1 + N['th'] ** 2
    q = 1 - N['th'] ** 4
    Md = N['M1'] + N['M2'] * N['a2'] ** 3 + N['M3'] * N['be'] ** 3
    Mx = N['M1'] + N['M2'] * N['a2'] + N['M3'] * N['be']
    Mj = N['M2'] * N['a2'] * N['A2'] + N['M3'] * N['be'] * N['A3']
    Ky = N['mu5'] * N['Y1'] + N['tau'] * (N['M1'] * N['Ya'] + N['M2'] * N['Yb'] + N['M3'] * N['Yc'])
    t3 = N['tau'] ** 3
    KB = 12 * Ky * N['g'] + 24 * (N['mu5'] * (N['sV'] + N['xH'] * (N['c2'] / 2)) + t3 * (N['M1'] * (N['c2'] / 2) + N['M2'] * (N['sv2'] + N['c2'] / 2) + N['M3'] * (N['sv3'] + N['c2'] / 2))) + 4 * t3 * (N['M1'] * N['W1'] + N['M2'] * N['W2'] + N['M3'] * N['W3'])
    X1 = N['tH'] * (2 * N['th'] ** 4 + 3 * N['th'] ** 2 + 1) + (N['th'] ** 4 + 3 * N['th'] ** 2 + 2)
    L3 = q ** 2 * (q ** 2 * (28 * N['m']) - N['tH'] * KB) - N['tH'] * (4 * W ** 2 * (t3 * Md * X1))
    K2 = 12 * N['mu5'] * W ** 5 * (Md * (N['th'] ** 5 + 1))
    Kb = (N['th'] ** 4 + 1) * (W ** 3 * N['mu5'] * N['Y1'] + N['tH'] * Ky) * N['x3'] * N['w5'] / (q * N['Om'] ** 2)
    Ke = N['mu5'] + (N['N21'] * N['A2'] + N['N32'] * N['A3'])
    K10 = 12 * W ** 4 * (N['Hu'] * N['xH'] * (W * Mx * Ke + N['th'] ** 2 * Mj) + N['HJ'])
    K00 = 12 * W ** 4 * (Ky * Mx * N['Hu'])
    return dict(W=W, q=q, Ky=Ky, L3=L3, K2=K2, Kb=Kb, K10=K10, K00=K00)

def ranges(N, D, L):
    M = der(N)
    f = lambda T: (lambda r: N['tau'] ** 3 * M['K2'] / r + M['Kb'] * M['K10'] / r ** 2 + M['Kb'] * M['K00'] / r ** 3)(T * N['L5'] / M['W'])
    a, b = (1e-06, 10000.0)
    if f(b) >= M['L3']:
        return (1000000000.0, 0.0)
    for _ in range(80):
        m = math.sqrt(a * b)
        a, b = (a, m) if f(m) < M['L3'] else (m, b)
    y1, hk, x3, w5, om = (lo(L[22]), lo(L[38]), lo(L[15]), lo(L[35]), up(L[9]))
    b0 = M['q'] ** 2 * N['L5'] * y1 - N['tH'] * M['Ky']
    B1 = M['q'] * b0 * x3 * w5 / (M['W'] ** 2 * om ** 2)
    Zm = D['kx'] * N['xH'] ** 2 + D['ku'] * N['tH']
    Sup = N['tau'] * (N['M1'] + N['M2'] + N['M3']) + N['mu5']
    if min(b0, hk, x3, w5) <= 0:
        return (b, 0.0)
    R = (B1 * hk) ** 3
    g = lambda T: N['tau'] ** 5 * Zm ** 3 * (M['W'] * N['tH'] * (T * Sup) ** 4 + N['mu5'] * M['W'] ** 3 * (T * Sup) ** 3)
    c, d = (1e-09, 1000000000000.0)
    for _ in range(120):
        m = math.sqrt(c * d)
        c, d = (m, d) if g(m) < R else (c, m)
    return (b, c)
