"""cell_text.py: the long lists of numbers of a certified cell, printed as they stand in the Lean texts.
A cell is a dict: chart, wd (binary places a digit), cd and yd (degrees), pc and h (centre and half widths of the box), rad (radii of the box of the zero: n real parts, n imaginary parts),
X (n unknowns x (real, imaginary) x coefficients) and Y (n x n x (real, imaginary) x coefficients); whole numbers, unit 2^-64; wy = 0.
If the text holds the inverse with short coefficients, wy is their number of binary places, sh the dropped places of every entry (row, column, real or imaginary part) and R the short coefficients of all entries.
A mark in a text: ⟦field form number⟧; number = number of the cell in this file; form = name of a line form in forms.json, a text in which every # stands for one number in decimal digits and every § for one in hexadecimal digits."""
import re
MARK = re.compile('⟦(\\w+) (\\w+) (\\d+)⟧'); SIGN = re.compile('([#§])')
def digits(v, wd):
    """a polynomial as one whole number: coefficient number i takes the binary places wd i .. wd i + wd - 1, twice its size, plus one if it is negative"""
    w = wd // 8; return int.from_bytes(b''.join(((-q << 1) | 1 if q < 0 else q << 1).to_bytes(w, 'little') for q in v), 'little')
def places(x, wd, n):
    w = wd // 8; b = x.to_bytes(w * n, 'little'); o = []
    for i in range(n): f = int.from_bytes(b[w * i:w * i + w], 'little'); o.append(-(f >> 1) if f & 1 else f >> 1)
    return o
def shift(p, wy):
    """for the coefficients p of one entry of the inverse: how many binary places are dropped, so that the largest one fits into wy - 1 places"""
    m = max(map(abs, p)); s = max(0, m.bit_length() - (wy - 1))
    while m and (m + (1 << s >> 1)) >> s >= 2 ** (wy - 1): s += 1
    return s
def short(v, s): q = (abs(v) + ((1 << s) >> 1)) >> s; return -q if v < 0 else q
def numbers(c, field):
    if field == 'cen': return [digits(p, c['wd']) for x in c['X'] for p in x]
    if field == 'inv' and c['wy']: return [int.from_bytes(bytes(c['sh']), 'little'), digits(c['R'], c['wy'])]      # all shifts, 8 places each; all short coefficients, wy places each
    if field == 'inv': return [digits(p, c['wd']) for r in c['Y'] for e in r for p in e]
    return c[field]
def fill(form, v):
    s = SIGN.split(form); assert len(s) == 2 * len(v) + 1, (len(s), len(v)); o = [s[0]]
    for a, k, b in zip(v, s[1::2], s[2::2]): o.append(str(a) if k == '#' else '0x%x' % a); o.append(b)
    return ''.join(o)
def expand(text, cells, forms):
    """the text with its marks replaced by the numbers of the cells"""
    return MARK.sub(lambda m: fill(forms[m.group(2)], numbers(cells[int(m.group(3))], m.group(1))), text)
