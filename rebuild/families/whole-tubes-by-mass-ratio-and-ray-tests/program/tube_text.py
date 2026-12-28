"""tube_text.py: Lean texts of leaves over tube pieces, taken apart into a template and tables of whole numbers, and written again byte for byte.  Python 3, standard library only.

A text holds blocks, one for each piece of a tube.  Nearly all of its size are numbers of two kinds:
  cenSt   the centre polynomials of the seven unknowns (real and imaginary part), total degree d <= 8 in three variables; every polynomial is written as ONE decimal number with a slot of 96 bits
          for each coefficient (the sign in the lowest bit), the coefficients by total degree, inside a degree the first variable falling;
  ys      nine digit lists (rho2, rho3, s, a2 and five unknowns) that follow from cenSt, from the radii radN and from the box by whole-number arithmetic: small coefficients go into the radius, the cube
          root of the first parameter is expanded in whole numbers; each list is one hexadecimal number with slots of 80 bits (offset 2^79).
The table keeps the coefficients of cenSt; ys, the list aL and its error are calculated and need no place; everything else of the text is the template.
"""
import re, sys, lzma, json
from math import comb
if hasattr(sys, 'set_int_max_str_digits'): sys.set_int_max_str_digits(0)        # the polynomials have some 5,000 decimal digits
W, S = 96, 80; HALF = 1 << (S - 1)
MON = {}
def mon(d):
    if d not in MON: MON[d] = [(n - i, i - j, j) for n in range(d + 1) for i in range(n + 1) for j in range(i + 1)]
    return MON[d]
def digits(n, m):
    """the m signed coefficients of a packed polynomial, or None when it has more slots"""
    b = n.to_bytes(12 * m, 'little') if n.bit_length() <= W * m else None
    if b is None: return None
    o = []
    for i in range(0, 12 * m, 12): d = int.from_bytes(b[i:i + 12], 'little'); o.append(-(d >> 1) if d & 1 else d >> 1)
    return o
def packed(v): return int.from_bytes(b''.join((2 * x if x >= 0 else -2 * x + 1).to_bytes(12, 'little') for x in v), 'little')
def icbrt(n):
    x = 1 << ((n.bit_length() + 2) // 3)
    while True:
        y = (2 * x + n // (x * x)) // 3
        if y >= x: return x
        x = y
def cube_root(c0, h0, D=5):
    """whole numbers a_0 .. a_D and e with |s - sum a_n u^n / 2^64| <= e / 2^64 for s^3 = (c0 + h0 u) / 2^64, |u| <= 1"""
    P = 60; a0 = icbrt(c0 << (128 + 3 * P)); co = []; num = den = 1
    for n in range(D + 1):
        v = a0 * num * h0 ** n; d = den * c0 ** n; co.append((2 * v + d * (1 << P)) // (2 * d * (1 << P)) if v >= 0 else -((-2 * v + d * (1 << P)) // (2 * d * (1 << P)))); num *= 1 - 3 * n; den *= 3 * (n + 1)
    a3 = [0] * (3 * D + 1)
    for i, p in enumerate(co):
        for j, q in enumerate(co):
            for k, r in enumerate(co): a3[i + j + k] += p * q * r
    R = [-v for v in a3]; R[0] += c0 << 128; R[1] += h0 << 128; M = co[0] - sum(map(abs, co[1:])); return co, -(-sum(map(abs, R)) // (M * M)) + 1
def trim(p, r, frac=.02):
    """the smallest coefficients go into the radius, their sum at most frac of it"""
    lim = int(r * frac); s = 0; drop = set()
    for k in sorted(p, key=lambda k: max(abs(p[k][0]), abs(p[k][1]))):
        t = abs(p[k][0]) + abs(p[k][1])
        if s + t > lim: break
        s += t; drop.add(k)
    return {k: v for k, v in p.items() if k not in drop}, r + s
def hexa(d, ts):
    b = bytearray(10 * len(ts))
    for i, m in enumerate(ts): b[10 * i:10 * i + 10] = (d.get(m, 0) + HALF).to_bytes(10, 'little')
    return '0x%x' % int.from_bytes(b, 'little')
def lists(cen, rad, box, dc):
    """the nine digit lists out of the centre polynomials, the radii and the box, as they stand in the text; also aL and its error"""
    ts = mon(dc); X = []
    for j in range(7): A, B = cen[2 * j], cen[2 * j + 1]; p, r = trim({k: (x, y) for k, x, y in zip(ts, A, B) if x or y}, max(rad[j], rad[7 + j])); X.append((p, r + 8))
    a, e = cube_root(box[0], box[1]); s = ({(n, 0, 0): (v, 0) for n, v in enumerate(a)}, e + 8); a2 = ({(0, 0, 0): (box[2], box[4]), (0, 1, 0): (box[3], 0), (0, 0, 1): (0, box[5])}, 8)
    N = [X[0], X[1], s, a2] + X[2:]; return ',\n  '.join('(%s, %s, %d)' % (hexa({k: v[0] for k, v in p.items()}, ts), hexa({k: v[1] for k, v in p.items()}, ts), r) for p, r in N), a, e
il = lambda v: '(%d)' % v if v < 0 else '%d' % v
CEN = re.compile(r'(noncomputable def cenSt : List \(List \(ℕ × ℕ\)\) := \[)(\[\(\d+, \d+\)\](?:,\n  \[\(\d+, \d+\)\]){6})(\]\n)')
RAD = re.compile(r'noncomputable def radN : List ℕ := \[([0-9, ]+)\]\n'); AL = re.compile(r'noncomputable def aL : List ℤ := \[([-0-9, ()]+)\]\n')
YS = re.compile(r'(noncomputable def ys : List \(R0SC\.Box\.Dig × R0SC\.Box\.Dig × ℕ\) := ysOf 80 ts\d \[)(\(0x[0-9a-f]+, 0x[0-9a-f]+, \d+\)(?:,\n  \(0x[0-9a-f]+, 0x[0-9a-f]+, \d+\)){8})(\]\n)')
ENV = re.compile(r'envT2 K\d+ 96 ts(\d) (\d+) (\d+) (\(-?\d+\)|\d+) (\d+) (\(-?\d+\)|\d+) (\d+) ')
num = lambda t: int(t.strip('()'))
def apart(text):
    """template (marks \\x01 cenSt, \\x02 ys, \\x03 aL) and the list of (degree, 14 polynomials); a block whose lists do not follow as said keeps them in the template;
    a block without ys (families that need no digit lists) gives its polynomials alone, with the smallest degree that has room for them"""
    o, T, at = [], [], 0
    for m in CEN.finditer(text):
        n = CEN.search(text, m.end()); end = n.start() if n else len(text); e = ENV.search(text, m.end(), end); r = RAD.search(text, m.end(), end)
        P = [int(v) for v in re.findall(r'\d+', m.group(2))]; dc = int(e.group(1)) if e and r else next((d for d in range(1, 10) if max(P).bit_length() <= W * comb(d + 3, 3)), 0); cen = [digits(v, comb(dc + 3, 3)) for v in P]
        if not dc or None in cen or [packed(v) for v in cen] != P: continue
        o += [text[at:m.start(2)], '\x01']; at = m.end(2); T.append((dc, cen))
        if not e or not r: continue
        rad = [int(v) for v in r.group(1).split(',')]; box = [num(e.group(i)) for i in range(2, 8)]; ys, a, er = lists(cen, rad, box, dc)
        l = AL.search(text, at, end)
        if l and l.group(1) == ', '.join(map(il, a)): o += [text[at:l.start(1)], '\x03']; at = l.end(1)
        y = YS.search(text, at, end)
        if y and y.group(2) == ys: o += [text[at:y.start(2)], '\x02']; at = y.end(2)
    o.append(text[at:]); return ''.join(o), T
def together(tpl, T):
    """the text again"""
    o = []; at = 0; k = 0; cur = None
    for m in re.finditer('[\x01\x02\x03]', tpl):
        o.append(tpl[at:m.start()]); at = m.end(); c = m.group()
        if c == '\x01':
            dc, cen = T[k]; k += 1; q = [packed(v) for v in cen]; o.append(',\n  '.join('[(%d, %d)]' % (q[2 * j], q[2 * j + 1]) for j in range(7))); n = tpl.find('\x01', at); end = n if n >= 0 else len(tpl)
            if tpl.find('\x02', at, end) < 0 and tpl.find('\x03', at, end) < 0: continue
            e = ENV.search(tpl, at, end); r = RAD.search(tpl, at, end); cur = lists(cen, [int(v) for v in r.group(1).split(',')], [num(e.group(i)) for i in range(2, 8)], dc)
        elif c == '\x02': o.append(cur[0])
        else: o.append(', '.join(map(il, cur[1])))
    o.append(tpl[at:]); return ''.join(o)
# ---- a block of texts as one packed file: header line (names, lengths of the templates, degrees), templates, coefficients by columns and bytes (hexadecimal)
def xz(b, lc, lp, pb, p): return lzma.compress(b, format=lzma.FORMAT_XZ, filters=[dict(id=lzma.FILTER_LZMA2, preset=p, dict_size=1 << 26, lc=lc, lp=lp, pb=pb)])
def numbers(b): return xz(b.hex().encode(), 3, 1, 1, 6)        # the columns stand as hexadecimal text: a table of plain bytes would hold words by chance
def pack(items):
    """items = [(module, text)]"""
    A = [(m,) + apart(t) for m, t in items]
    for (m, t), (_, tpl, T) in zip(items, A): assert together(tpl, T) == t, m
    tp = [a[1].encode() for a in A]; P = [t for a in A for t in a[2]]; hd = dict(names=[a[0] for a in A], tpl=[len(b) for b in tp], pieces=[len(a[2]) for a in A], deg=''.join(str(d) for d, _ in P)); num_ = []
    for d in sorted({d for d, _ in P}):
        L = [c for e, c in P if e == d]; n = comb(d + 3, 3); raw = [b''.join((2 * x if x >= 0 else -2 * x - 1).to_bytes(12, 'little') for v in c for x in v) for c in L]; z = b''.join(raw); w = 12 * 14 * n
        num_ += [z[i::w] for i in range(w)]        # byte by byte, all pieces of the block side by side
    return xz(json.dumps(hd, separators=(',', ':')).encode() + b'\n' + b''.join(tp), 3, 0, 0, 9), numbers(b''.join(num_))
def open_block(a, b, want=None):
    """{module: text} of a block (only the modules of `want`, if given)"""
    a = lzma.decompress(a); i = a.index(b'\n'); hd = json.loads(a[:i]); a = a[i + 1:]; b = bytes.fromhex(lzma.decompress(b).decode()); P = [None] * len(hd['deg']); at = 0
    for d in sorted(set(hd['deg'])):
        L = [k for k, e in enumerate(hd['deg']) if e == d]; d = int(d); n = comb(d + 3, 3); w = 12 * 14 * n; z = bytearray(len(L) * w)
        for i in range(w): z[i::w] = b[at:at + len(L)]; at += len(L)
        for q, k in enumerate(L): P[k] = (d, bytes(z[q * w:(q + 1) * w]))
    o = {}; at = k = 0
    for m, l, c in zip(hd['names'], hd['tpl'], hd['pieces']):
        if want is None or m in want:
            T = []
            for d, z in P[k:k + c]: n = comb(d + 3, 3); v = [int.from_bytes(z[i:i + 12], 'little') for i in range(0, len(z), 12)]; v = [-(x + 1 >> 1) if x & 1 else x >> 1 for x in v]; T.append((d, [v[j * n:(j + 1) * n] for j in range(14)]))
            o[m] = together(a[at:at + l].decode(), T)
        at += l; k += c
    return o
