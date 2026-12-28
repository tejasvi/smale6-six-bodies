"""rec.py: THE NUMBERS OF THE RECORDS IN A TEXT, taken out and put back.

A record encloses one branch of zeros z(p) of a polynomial system over a box of three parameters. Its centre polynomial, its approximate inverse and the
derivatives of that inverse follow in double precision from the equations, the box and the 14 doubles of the root at the centre (crec.py). take() replaces
these numbers by marks and returns, for every record, the root, 14 radii, 14 small differences of the rectangle and (heavy forms) 14 more integers;
fill() is the inverse. A number that does not come out the same stays in the text, so fill(take(text)) is the text in every case."""
import re, sys
import crec as C
getattr(sys, 'set_int_max_str_digits', lambda n: None)(0)
A, Z = '\x01', '\x02'                       # a mark is A + name + Z; neither sign stands in a Lean text
SC = C.SC
_CH = {}


# ---------------------------------------------------------------- equations
_TOK = re.compile(r'\((?:CE)?\.(\w+)|\((-?\d+)\)|(\d+)|(\))')
_SHIFT = re.compile(r'\(CE\.add \(CE\.var (\d+)\) Q\d\)')


def _rows(s):
    """[term, term, ..] in either spelling, (CE.add a b) or (.add a b), as nested tuples"""
    st, out, cur = [], [], None
    for m in _TOK.finditer(s):
        if m[1]: st.append([m[1]])
        elif m[2] or m[3]: st[-1].append(int(m[2] or m[3]))
        else:
            e = tuple(st.pop())
            if st: st[-1].append(e)
            else: out.append(e)
    return out


def _lower(e):
    return ('var', e[1] - 1 if e[1] > 3 else e[1]) if e[0] == 'var' else e if e[0] == 'cst' else (e[0],) + tuple(_lower(x) for x in e[1:])


def chart(s, four=False):
    """the system written in s (a list of seven terms), kept for the next record; four: an old form with a fourth parameter that is 0"""
    c = _CH.get((s, four))
    if c is None:
        rows = _rows(_SHIFT.sub(r'(CE.var \1)', s))
        if four: rows = [_lower(e) for e in rows]
        c = C.Chart(rows) if len(rows) == 7 else 0
        if len(_CH) > 90: _CH.clear()
        _CH[s, four] = c
    return c


KEY = re.compile(r'/-- [^\n]* -/\n(?:noncomputable )?def (k\w+) : Key where\n\s*F := (\[.*?\])\n', re.S)


def keys(text):
    """the systems of a module of light keys: name -> text of the list"""
    return {m[1]: m[2] for m in KEY.finditer(text)}


# ---------------------------------------------------------------- numbers of one record
def deviation(F, h):
    """bound of the polynomial part over the box, 14 integers"""
    up, W, D = C._up, C.WPOS, C.C3POS
    o = []
    for f in F:
        o.append(sum(up(abs(f[1 + t]) * h[t]) for t in range(3)) + sum(up(up(abs(v) * h[p[0]]) * h[p[1]]) for p, v in zip(W, f[4:10]))
                 + sum(up(up(up(abs(v) * h[p[0]]) * h[p[1]]) * h[p[2]]) for p, v in zip(D, f[10:])))
    return o


def half(dev, r, rule):
    """14 half-widths of the rectangle without the last small difference"""
    d = [x + y for x, y in zip(dev, r)]
    if rule == 1: return [x + int((2 * x) * 0.01) + (1 << 20) for x in d]
    return [x + max(8, x // 1000) for x in d]


class Rec:
    __slots__ = ('F', 'Y', 'Y1', 'T', 'dev', 'c')

    def __init__(self, ch, pc, h, z):
        z0 = [complex(z[j], z[7 + j]) for j in range(7)]
        self.F, self.Y, self.Y1, self.T = C.numbers(ch, pc, h, z0)
        self.dev = deviation(self.F, h); self.c = [f[0] for f in self.F]


def dbl(c):
    x = c / SC
    return x if int(x * 2.0 ** 80) == c else None


def cube(f):
    a, b, c, d, e, g, i, j, k, l = f[10:]       # 000 001 011 002 012 022 111 112 122 222
    return [[[a, b, d], [0, c, e], [0, 0, g]], [[0, 0, 0], [0, i, j], [0, 0, k]], [[0, 0, 0], [0, 0, 0], [0, 0, l]]]


def value(R, name, pc, r, H, ell):
    c, more = R.c, [0] * (len(pc) - 3)
    if name == 'VL': return [f[1:4] + more for f in R.F]
    if name == 'YL': return R.Y
    if name == 'Y1L': return R.Y1 + [[[0] * 14] * 14 for _ in more]
    if name == 'WL': return [[[f[4], f[5], f[7]], [0, f[6], f[8]], [0, 0, f[9]]] for f in R.F]
    if name == 'C3L': return [cube(f) for f in R.F]
    if name == 'cRL': return c[:7]
    if name == 'cIL': return c[7:]
    if name == 'rRL': return r[:7]
    if name == 'rIL': return r[7:]
    if name == 'ellL': return ell
    if name == 'rlL': return [c[a] - H[a] for a in range(7)]
    if name == 'rhL': return [c[a] + H[a] for a in range(7)]
    if name == 'ilL': return [c[a] - H[a] for a in range(7, 14)]
    if name == 'ihL': return [c[a] + H[a] for a in range(7, 14)]
    raise KeyError(name)


def lst(x): return '(%d)' % x if isinstance(x, int) else '[%s]' % ', '.join(map(lst, x))
def flat(x): return [x] if isinstance(x, int) else [y for z in x for y in flat(z)]


def pack(xs, base, half_):
    w = base.bit_length() - 1
    assert base == 1 << w
    if w % 8 == 0: return int.from_bytes(b''.join((x + half_).to_bytes(w // 8, 'little') for x in xs), 'little')
    n = 0
    for i in range(0, len(xs), 32):
        q = 0
        for k, x in enumerate(xs[i:i + 32]): q |= (x + half_) << (w * k)
        n |= q << (w * i)
    return n


def unpack(n, base, half_, count):
    w = base.bit_length() - 1; M = base - 1
    return [((n >> (w * i)) & M) - half_ for i in range(count)]


# ---------------------------------------------------------------- heavy forms (modules B..)
LINE = re.compile(r'^((?:noncomputable )?def (pcL|hL|cRL|cIL|VL|WL|C3L|rRL|rIL|YL|Y1L|ellL|rlL|rhL|ilL|ihL|Q[0-6]) : [^\n=]* := )([^\n]*)$', re.M)
PK = re.compile(r'(NPTL1\.PACK2\.dec[234]? (\d+) (\d+) \d+ [^\n]*\(rawN% ")(\d+|\x01[^\x02]*\x02)("\))$')
INTS = re.compile(r'-?\d+')
BLOCK = re.compile(r'^namespace (\S+\.R\d+)\n', re.M)
FNAME = re.compile(r'F := fun r => (?:[\w.]+\.)?(\w+)\.getD r ')


def ints(s):
    m = PK.match(s)
    if m is None: return [int(x) for x in INTS.findall(s)] if s.startswith('[') else None
    n = int(m[4]); return unpack(n, int(m[2]), int(m[3]), 0) if n < 0 else _un(n, int(m[2]), int(m[3]))


def _un(n, base, half_):
    w = base.bit_length() - 1; k = -(-n.bit_length() // w)
    return unpack(n, base, half_, k)


def flist(text, block, name):
    for s in (block, text):
        m = re.search(r'def %s : List CE := (\[.*?\])\n\n' % name, s, re.S)
        if m: return m[1]
    return None


def write(old, name, val):
    """val in the form of old (a list, a packed number or a term)"""
    m = PK.match(old)
    if m: return m[1] + str(pack(flat(val), int(m[2]), int(m[3]))) + m[5]
    return val if isinstance(val, str) else lst(val)


def unit(p):
    n = abs(p).bit_length()
    return 1 << (n - 54) if n > 54 else 1


def near(old, name, val):
    """the mark for numbers that differ from the computed ones in the last places only: the differences in units of half the last place"""
    m = PK.match(old); new = write(old, name, val) if m is None else None
    a = _un(int(m[4]), int(m[2]), int(m[3])) if m else [int(x) for x in INTS.findall(old)]
    p = flat(val) if m else [int(x) for x in INTS.findall(new)]
    if m: a += [-int(m[3])] * (len(p) - len(a))
    if len(a) != len(p) or (m is None and INTS.sub('#', old) != INTS.sub('#', new)): return None
    q = []
    for x, y in zip(a, p):
        d, u = x - y, unit(y)
        if d % u or abs(d // u) > 1 << 40: return None
        q.append(d // u)
    s = ' '.join(map(str, q)); s = re.sub(r'\b0(?: 0)+\b', lambda z: 'z%d' % ((len(z[0]) + 1) // 2), s)
    return A + '~' + name + ':' + s + Z


def unnear(old, name, val):
    """old: a value with such a mark"""
    m = PK.match(old); s = (m[4] if m else old)[1:-1].split(':', 1)[1]; q = [int(x) for x in re.sub(r'z(\d+)', lambda z: ' '.join(['0'] * int(z[1])), s).split()]
    if m: return m[1] + str(pack([y + d * unit(y) for y, d in zip(flat(val), q)], int(m[2]), int(m[3]))) + m[5]
    new = val if isinstance(val, str) else lst(val); i = iter(q)
    return INTS.sub(lambda z: str(int(z[0]) + next(i) * unit(int(z[0]))), new)


def heavy_blocks(text):
    s = [m for m in BLOCK.finditer(text)]
    for i, m in enumerate(s):
        e = text.find('\nend ' + m[1] + '\n', m.end())
        yield m.start(), e if e >= 0 else (s[i + 1].start() if i + 1 < len(s) else len(text))


def take_heavy(text, stat):
    out, at, rows = [], 0, []
    for a, b in heavy_blocks(text):
        blk = text[a:b]; L = {m[2]: m for m in LINE.finditer(blk)}
        nm = FNAME.search(blk); fl = nm and flist(text, blk, nm[1])
        if not fl or not all(k in L for k in ('pcL', 'hL', 'cRL', 'cIL', 'rRL', 'rIL')): stat['no record'] = stat.get('no record', 0) + 1; continue
        g = {k: ints(L[k][3]) for k in ('pcL', 'hL', 'cRL', 'cIL', 'rRL', 'rIL', 'ellL', 'rlL', 'rhL', 'ilL', 'ihL') if k in L}
        c = g['cRL'] + g['cIL']; r = g['rRL'] + g['rIL']; z = [dbl(x) for x in c]; four = len(g['pcL']) == 4 and g['pcL'][3] == g['hL'][3] == 0; ch = chart(fl, four)
        if None in z or not ch or len(c) != 14 or len(r) != 14 or min(r) < 0: stat['root'] = stat.get('root', 0) + 1; continue
        R = Rec(ch, g['pcL'][:3], g['hL'][:3], z); ell = g.get('ellL'); H = None; dH = [0] * 14; rule = 0
        if all(k in g for k in ('rlL', 'rhL', 'ilL', 'ihL')):
            lo, hi = g['rlL'] + g['ilL'], g['rhL'] + g['ihL']
            if all(c[i] - lo[i] == hi[i] - c[i] for i in range(14)):
                H = [hi[i] - c[i] for i in range(14)]; q = []
                for ru in (1, 0): p = half(R.dev, r, ru); q.append((max(abs(x - y) for x, y in zip(H, p)), ru, [x - y for x, y in zip(H, p)]))
                big, rule, dH = min(q)
                if big >= 1 << 62: H = None; dH = [0] * 14; rule = 0
        if ell is None or len(ell) != 14 or min(ell) < 0: ell = [0] * 14; g.pop('ellL', None)
        new, p, good = [], 0, True
        for k in sorted(L.values(), key=lambda m: m.start()):
            n = k[2]
            if n in ('pcL', 'hL') or (n in ('rlL', 'rhL', 'ilL', 'ihL') and H is None) or (n == 'ellL' and n not in g): continue
            v = C.shift_term(R.T[int(n[1])], g['pcL']) if n[0] == 'Q' else value(R, n, g['pcL'], r, H, ell)
            try: w = write(k[3], n, v)
            except (AssertionError, OverflowError): w = None
            if w != k[3]:
                try: q = near(k[3], n, v)
                except (AssertionError, OverflowError): q = None
                if q is None: good = False; stat['differs ' + n] = stat.get('differs ' + n, 0) + 1; continue
                stat['near'] = stat.get('near', 0) + 1; m = PK.match(k[3]); new += [blk[p:k.start(3)], m[1] + q + m[5] if m else q]; p = k.end(3); continue
            m = PK.match(k[3]); new += [blk[p:k.start(3)], (m[1] + A + n + Z + m[5]) if m else A + n + Z]; p = k.end(3)
        new.append(blk[p:]); out += [text[at:a], ''.join(new)]; at = b
        rows.append((z, r, [2 * abs(x) + (x < 0) for x in dH], ell, rule)); stat['whole' if good else 'in part'] = stat.get('whole' if good else 'in part', 0) + 1
    out.append(text[at:])
    return ''.join(out), rows


def fill_heavy(text, rows):
    out, at, rows = [], 0, iter(rows)
    for a, b in heavy_blocks(text):
        blk = text[a:b]
        if A not in blk: continue
        L = {m[2]: m for m in LINE.finditer(blk)}; fl = flist(text, blk, FNAME.search(blk)[1])
        z, r, e, ell, rule = next(rows); pc, h = ints(L['pcL'][3]), ints(L['hL'][3]); R = Rec(chart(fl, len(pc) == 4), pc[:3], h[:3], z)
        H = [x - (y >> 1) if y & 1 else x + (y >> 1) for x, y in zip(half(R.dev, r, rule), e)]
        new, p = [], 0
        for k in sorted(L.values(), key=lambda m: m.start()):
            if A not in k[3]: continue
            n = k[2]; v = C.shift_term(R.T[int(n[1])], pc) if n[0] == 'Q' else value(R, n, pc, r, H, ell)
            new += [blk[p:k.start(3)], unnear(k[3], n, v) if A + '~' in k[3] else write(k[3], n, v)]; p = k.end(3)
        new.append(blk[p:]); out += [text[at:a], ''.join(new)]; at = b
    out.append(text[at:])
    return ''.join(out)


# ---------------------------------------------------------------- light form (modules L..)
CREC = re.compile(r'(def r(\d+) : KT4X\.CRec := ⟨nat_lit (0x[0-9a-f]+), nat_lit (0x[0-9a-f]+),\s+nat_lit )(0x[0-9a-f]+|\x01B[^\x02]*\x02)(⟩)')
USE = re.compile(r'theorem ok(\d+) : KT4[XS]\.c\w+ LK\.(k\w+) r(\d+) ')
PART = re.compile(r'(def ([rp])(\d+)(?:_\d+)? : KT4L\.Rec := ⟨nat_lit (0x[0-9a-f]+), nat_lit (0x[0-9a-f]+), )(\[[^\]]*\]|\x01P\x02)(, \[\]⟩)')
HEX = re.compile(r'0x[0-9a-f]+')
MONS = [(), (0,), (1,), (2,), (0, 0), (0, 1), (1, 1), (0, 2), (1, 2), (2, 2), (0, 0, 0), (0, 0, 1), (0, 1, 1), (0, 0, 2), (0, 1, 2), (0, 2, 2), (1, 1, 1), (1, 1, 2), (1, 2, 2), (2, 2, 2)]
MIXS = {m: i for i, m in enumerate(MONS)}
_MOVE = [(i, len(m), [([m[j] for j in range(len(m)) if not k >> j & 1], MIXS[tuple(sorted(m[j] for j in range(len(m)) if k >> j & 1))]) for k in range(1 << len(m))]) for i, m in enumerate(MONS)]
POW = [SC ** (3 - len(m)) for m in MONS]
OW = 1 << 191


def lanes(x, signed):
    M = (1 << 192) - 1
    return [((x >> (192 * i)) & M) - (OW if signed else 0) for i in range(3)]


def light(R, r, H, box=''):
    """the packed number; box: the 28 bounds of a rectangle that is no root plus or minus H, as they stand in the number"""
    n = C.light_number(R.F, R.Y, R.Y1, r, H)
    if box: n = n & ~(((1 << 3584) - 1) << 64) | int(box, 16) << 64
    return '0x%x' % n


def moved(F, r, D, h):
    """the 14 polynomials F moved by D, rounded, and the radii with the rounding errors over the box h: exact whole numbers"""
    rows, rad = [], []
    for k, rr in zip(F, r):
        a = [0] * 20
        for i, n, mv in _MOVE:
            if not k[i]: continue
            w = k[i] * SC ** (3 - n)
            for ds, to in mv:
                d = w
                for t in ds: d *= D[t]
                a[to] += d
        y = [(2 * a[i] + POW[i]) // (2 * POW[i]) for i in range(20)]; e = rr * SC ** 3
        for i, m in enumerate(MONS):
            w = abs(a[i] - y[i] * POW[i])
            for t in m: w *= h[t]
            e += w
        rows.append(y); rad.append(-(-e // SC ** 3))
    return rows, rad


def lane20(ys, r):
    return int.from_bytes(b''.join((y + OW).to_bytes(24, 'little') for y in ys), 'little') | r << 3840


def part_text(F, r, pc, m):
    q = lanes(int(m[4], 16), True); h = lanes(int(m[5], 16), False)
    return '[%s]' % ',\n  '.join('nat_lit 0x%x' % lane20(y, e) for y, e in zip(*moved(F, r, [q[t] - pc[t] for t in range(3)], h)))


def plain(m):
    """centre polynomials and radii of a record written out in full"""
    F, r = [], []
    for x in HEX.findall(m[6]):
        b = int(x, 16); F.append([((b >> (192 * i)) & ((1 << 192) - 1)) - OW for i in range(20)]); r.append(b >> 3840)
    return F, r, lanes(int(m[4], 16), True)


def take_light(text, K, stat):
    rows, done, use = [], {}, {m[3]: m[2] for m in USE.finditer(text)}; HALF = 1 << 127; I = int.from_bytes

    def one(m):
        b = bytes.fromhex(m[5][2:].zfill(22864)); s = K.get(use.get(m[2])); ch = chart(s) if s else 0
        if len(b) != 11432 or not ch: stat['length or key'] = stat.get('length or key', 0) + 1; return m[0]
        b = b[::-1]; c = [I(b[456 + 336 * a:472 + 336 * a], 'little') - HALF for a in range(14)]; z = [dbl(x) for x in c]
        if None in z: stat['root'] = stat.get('root', 0) + 1; return m[0]
        q = [I(b[8 + 16 * i:24 + 16 * i], 'little') - HALF for i in range(28)]; r = [I(b[776 + 336 * a:792 + 336 * a], 'little') for a in range(14)]
        H = [q[(a if a < 7 else a + 7) + 7] - c[a] for a in range(14)]; pc = lanes(int(m[3], 16), True)
        done[m[2]] = ([[I(b[456 + 336 * a + 16 * i:472 + 336 * a + 16 * i], 'little') - HALF for i in range(20)] for a in range(14)], r, pc)
        R = Rec(ch, pc, lanes(int(m[4], 16), False), z); s = []
        for ru in (1, 0): p = half(R.dev, r, ru); s.append((max(abs(x - y) for x, y in zip(H, p)), ru, [x - y for x, y in zip(H, p)]))
        big, rule, dH = min(s)
        try: same = big < 1 << 62 and light(R, r, H) == m[5]
        except (AssertionError, OverflowError): same = False
        if not same:
            box = '%x' % ((int(m[5], 16) >> 64) & ((1 << 3584) - 1))
            if light(R, r, [0] * 14, box) != m[5]: stat['light differs'] = stat.get('light differs', 0) + 1; return m[0]
            stat['own rectangle'] = stat.get('own rectangle', 0) + 1; rows.append((z, r, [0] * 14, None, 1)); return m[1] + A + 'B' + box + Z + m[6]
        stat['whole'] = stat.get('whole', 0) + 1; stat['dH'] = max(stat.get('dH', 0), big)
        rows.append((z, r, [2 * abs(x) + (x < 0) for x in dH], None, rule)); return m[1] + A + 'B' + Z + m[6]
    text = CREC.sub(one, text)
    for m in PART.finditer(text):
        if m[2] == 'r': done[m[3]] = plain(m); stat['written out'] = stat.get('written out', 0) + 1

    def two(m):
        if m[2] == 'r': return m[0]
        if m[3] not in done or part_text(*done[m[3]], m) != m[6]: stat['part differs'] = stat.get('part differs', 0) + 1; return m[0]
        stat['parts'] = stat.get('parts', 0) + 1; return m[1] + A + 'P' + Z + m[7]
    return PART.sub(two, text), rows


def fill_light(text, rows, K):
    rows, done, use = iter(rows), {}, {m[3]: m[2] for m in USE.finditer(text)}

    def one(m):
        pc = lanes(int(m[3], 16), True)
        if m[5][0] != A:
            b = int(m[5], 16); M = (1 << 128) - 1; done[m[2]] = ([[((b >> (3648 + 2688 * a + 128 * i)) & M) - (1 << 127) for i in range(20)] for a in range(14)], [(b >> (6208 + 2688 * a)) & M for a in range(14)], pc); return m[0]
        z, r, e, _, rule = next(rows); R = Rec(chart(K[use[m[2]]]), pc, lanes(int(m[4], 16), False), z); done[m[2]] = (R.F, r, pc)
        H = [x - (y >> 1) if y & 1 else x + (y >> 1) for x, y in zip(half(R.dev, r, rule), e)]
        return m[1] + (light(R, r, H) if m[5] == A + 'B' + Z else light(R, r, [0] * 14, m[5][2:-1])) + m[6]
    text = CREC.sub(one, text)
    if A + 'P' + Z not in text: return text
    for m in PART.finditer(text):
        if m[2] == 'r': done[m[3]] = plain(m)
    return PART.sub(lambda m: m[0] if m[6][0] != A else m[1] + part_text(*done[m[3]], m) + m[7], text)
