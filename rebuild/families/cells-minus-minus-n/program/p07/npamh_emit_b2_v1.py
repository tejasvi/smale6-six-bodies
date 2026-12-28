from fractions import Fraction as Fr
# the steps along the wall were made with the power function of a C library, which is not always the exact power rounded once: data/powers.txt names the places on these ways where it is
# one unit beside (number, exponent, what came out), so that no library decides a digit
with open('@ROOT@/data/powers.txt') as f:
    BESIDE = {(x, int(n)): float.fromhex(v) for x, n, v in map(str.split, f)}

def power(x, n):
    return BESIDE.get((x.hex(), n)) or float(Fr(x) ** n)

SC = 2 ** 80
WALL = {'PNeP': {22, 23, 28, 29, 38, 39}, 'PNf': {48, 49, 50, 51, 52, 53}}
AB = {'PNeP': (0, -1), 'PNf': (1, -1)}

def vpow(t, k):
    for _ in range(k):
        t = ['mul', t, ['var', 7]]
    return t

def vpowC(t, k):
    for _ in range(k):
        t = ['mul', ['conj', ['var', 7]], t]
    return t

def homS(t, a2, a3):
    op = t[0]
    if op == 'cst':
        return ((0, 0), t)
    if op == 'var':
        k = int(t[1])
        if k == 5:
            return ((0, 0), ['add', ['cst', a2 * SC, 0], ['mul', ['mul', ['var', 7], ['var', 7]], ['var', 5]]])
        if k == 6:
            return ((0, 0), ['add', ['cst', a3 * SC, 0], ['mul', ['mul', ['var', 7], ['var', 7]], ['var', 6]]])
        if k == 7:
            return ((1, 0), ['cst', SC, 0])
        if k in (8, 9):
            return ((1, 0), ['var', k])
        return ((0, 0), ['var', k])
    if op == 'neg':
        dd, a = homS(t[1], a2, a3)
        return (dd, ['neg', a])
    if op == 'conj':
        (d, dc), a = homS(t[1], a2, a3)
        return ((dc, d), ['conj', a])
    if op == 'mul':
        (da, dca), a = homS(t[1], a2, a3)
        (db, dcb), b = homS(t[2], a2, a3)
        return ((da + db, dca + dcb), ['mul', a, b])
    if op in ('add', 'sub'):
        (da, dca), a = homS(t[1], a2, a3)
        (db, dcb), b = homS(t[2], a2, a3)
        D, Dc = (max(da, db), max(dca, dcb))
        return ((D, Dc), [op, vpowC(vpow(a, D - da), Dc - dca), vpowC(vpow(b, D - db), Dc - dcb)])
    raise ValueError(op)

def homKill(t, a2, a3):
    (d, dc), h = homS(t, a2, a3)
    M = max(d, dc)
    return vpowC(vpow(h, M - d), M - dc)

def b2_spec(TR, red_pnep, red_pnf, base_key):
    a2, a3 = AB[base_key]
    rd = red_pnep if base_key == 'PNeP' else red_pnf
    rows = []
    for i, r in enumerate(TR['kinds'][base_key]['rows']):
        rows.append(rd[str(i)]['ce'] if i in (2, 3, 4) else homS(r, a2, a3)[1])
    kills = {kid: homKill(ke, a2, a3) for kid, ke in TR['kinds'][base_key]['kills'].items()}
    return {'rows': rows, 'kills': kills, 'ex': homS(TR['kinds'][base_key]['ex'], a2, a3)[1], 'ey': homS(TR['kinds'][base_key]['ey'], a2, a3)[1], 'eL': ['var', 7]}

def par_of(key, w, q, t):
    n = 2 if key in ('PNf', 'PNf_B2QR') else 6
    return [power(w, n), power(q, n), t]
