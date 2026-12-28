"""cell_text.py: the long lists of numbers of a certified cell, printed as they stand in the Lean texts.
A cell is a dict: chart, wd (binary places a digit), cd and yd (degrees), pc and h (centre and half widths of the box), rad and rin (radii of the box of the zero, and of the inner box: n real parts, n imaginary parts),
X (n unknowns x (real, imaginary) x coefficients) and Y (n x n x (real, imaginary) x coefficients); whole numbers, unit 2^-64.
A mark in a text: ⟦field style number⟧; number = number of the cell in this file; style = name of a line form in styles.json, a text in which every # stands for one number."""
import re
MARK = re.compile('⟦(\\w+) (\\w+) (\\d+)⟧'); SCALE = 1 << 80
def digits(v, wd):
    """a polynomial as one whole number: coefficient number i takes the binary places wd i .. wd i + wd - 1, twice its size, plus one if it is negative"""
    w = wd // 8; return int.from_bytes(b''.join(((-q << 1) | 1 if q < 0 else q << 1).to_bytes(w, 'little') for q in v), 'little')
def places(x, wd, n):
    w = wd // 8; b = x.to_bytes(w * n, 'little'); o = []
    for i in range(n): f = int.from_bytes(b[w * i:w * i + w], 'little'); o.append(-(f >> 1) if f & 1 else f >> 1)
    return o
def floor_half(a, b): return a // b
def nearest(a, b):
    """a / b rounded to a whole number, a half goes to the even one (b > 0)"""
    q, r = divmod(a, b); return q + (2 * r > b or (2 * r == b and q & 1))
def disc(c):
    """the data of the band test: box, centre values, slopes and radii of the 2 n parts in the unit 2^-80, exact consequences of the cell"""
    n = len(c['X']); f = SCALE >> 64; pc, h = c['pc'], c['h']; cR, cI, rR, rI = [0] * n, [0] * n, [0] * n, [0] * n; V = [None] * (2 * n)
    for j in range(n):
        for part in (0, 1):
            s = c['X'][j][part]; rad = c['rad'][j + n * part]; l2 = sum(map(abs, s[4:])); v = [nearest(s[1 + t] * SCALE, h[t]) for t in range(3)]; err = sum(abs(s[1 + t] * SCALE - v[t] * h[t]) for t in range(3)); rr = -((-((rad + l2) * SCALE + err)) // (1 << 64)) + 1; V[j + n * part] = v
            if part: cI[j], rI[j] = s[0] * f, rr
            else: cR[j], rR[j] = s[0] * f, rr
    return dict(kpc=[p * f for p in pc], kh=[p * f for p in h], kcR=cR, kcI=cI, kV=[x for v in V for x in v], krR=rR, krI=rI)
def numbers(c, field):
    if field == 'cen': return [digits(p, c['wd']) for x in c['X'] for p in x]
    if field == 'inv': return [digits(p, c['wd']) for r in c['Y'] for e in r for p in e]
    if field == 'box': return [v for p in zip(c['pc'], c['h']) for v in p]
    if field in ('rad', 'rin'): return c[field]
    if 'disc' not in c: c['disc'] = disc(c)
    return c['disc'][field]
def fill(style, v):
    s = style.split('#'); assert len(s) == len(v) + 1, (len(s), len(v)); o = [s[0]]
    for a, b in zip(v, s[1:]): o.append(str(a)); o.append(b)
    return ''.join(o)
def expand(text, cells, styles):
    """the text with its marks replaced by the numbers of the cells"""
    return MARK.sub(lambda m: fill(styles[m.group(2)], numbers(cells[int(m.group(3))], m.group(1))), text)
