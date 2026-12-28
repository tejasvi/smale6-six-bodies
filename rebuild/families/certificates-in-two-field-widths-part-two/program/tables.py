"""tables.py: the texts of packed certificates as tables, and back, byte for byte.

A text holds a few very long decimal integers (one for each certificate) in a short frame.  Such an integer is a row of
signed fields side by side: n1 fields of W1 bits, then n2 fields of W2 bits, every field v written as v + 2^(W-1).
With k parameters and m complex unknowns:  n1 = 1 + 2k + 4m + 2km  (kind, box centre, half widths, root (real, imaginary),
radii (real, imaginary), slopes of the root) and n2 = 2 m^2 (1 + k)  (approximate inverse, its derivatives).
The tables keep of every field: sign and length (a symbol), and the binary digits below the leading one.  Fields that came
from doubles have at most 53 digits, the rest are zeros and are not kept.  Nothing is rounded.

A book is one file for some hundred texts, a text itself and packed with xz (four streams, one behind the other):
  line 1  CERTBOOK 2      line 2  the head (json): of every text its name, how many certificates, the widths, k, m, ways and lengths
  line 3  the symbols     line 4  the digits      then the texts, one U+0002 between them, one U+0001 for every long integer.
Symbols and digits are bytes; the byte b is written as the letter with number 256 + b, so that every tool can open a book as text.
Standard library only."""
import json, lzma, os, re, sys, tarfile

if hasattr(sys, 'set_int_max_str_digits'): sys.set_int_max_str_digits(0)
LONG = re.compile(r'(?<![0-9A-Za-z_])[1-9][0-9]{299,}(?![0-9A-Za-z_])')
MARK = '\x01'
SMALL = [{'id': lzma.FILTER_LZMA2, 'preset': 9 | lzma.PRESET_EXTREME, 'dict_size': 1 << 26, 'lc': 4, 'lp': 0, 'pb': 0}]
LETTERS = [{'id': lzma.FILTER_LZMA2, 'preset': 9, 'lc': 3, 'lp': 1, 'pb': 1}]
RANDOM = [{'id': lzma.FILTER_LZMA2, 'preset': 6, 'dict_size': 4096, 'lc': 0, 'lp': 1, 'pb': 1}]  # digits do not shrink; a small window is quick
xz = lambda b, f: lzma.compress(b, format=lzma.FORMAT_XZ, check=lzma.CHECK_CRC32, filters=f)


def letters(b):
    a = bytearray(2 * len(b)); a[0::2] = b; a[1::2] = b'\x01' * len(b); return a.decode('utf-16-le').encode('utf-8')


def unletters(u): return u.decode('utf-8').encode('utf-16-le')[::2]


def groups(k, m):
    """names and sizes of the runs of fields"""
    return [('kind', 1), ('centre', k), ('half', k), ('re', m), ('im', m), ('rre', m), ('rim', m), ('slope', 2 * k * m),
            ('inv', 2 * m * m), ('dinv', 2 * m * m * k)]


def sizes(k, m): return 1 + 2 * k + 4 * m + 2 * k * m, 2 * m * m * (1 + k)


# --- one integer <-> its fields -----------------------------------------------------------------------------------------
def fields(p, W1, n1, W2, n2):
    if W1 % 8 or W2 % 8:
        o = [((p >> (W1 * i)) & ((1 << W1) - 1)) - (1 << (W1 - 1)) for i in range(n1)]; p >>= W1 * n1
        return o + [((p >> (W2 * i)) & ((1 << W2) - 1)) - (1 << (W2 - 1)) for i in range(n2)]
    a, b, f = W1 // 8, W2 // 8, int.from_bytes; h1, h2 = 1 << (W1 - 1), 1 << (W2 - 1); e = a * n1; t = e + b * n2; s = p.to_bytes(t, 'little')
    return [f(s[i:i + a], 'little') - h1 for i in range(0, e, a)] + [f(s[i:i + b], 'little') - h2 for i in range(e, t, b)]


def integer(v, W1, n1, W2, n2):
    if W1 % 8 or W2 % 8:
        p = 0
        for i in range(n2 - 1, -1, -1): p = (p << W2) | (v[n1 + i] + (1 << (W2 - 1)))
        for i in range(n1 - 1, -1, -1): p = (p << W1) | (v[i] + (1 << (W1 - 1)))
        return p
    a, b = W1 // 8, W2 // 8; h1, h2 = 1 << (W1 - 1), 1 << (W2 - 1)
    return int.from_bytes(b''.join([(x + h1).to_bytes(a, 'little') for x in v[:n1]] + [(x + h2).to_bytes(b, 'little') for x in v[n1:]]), 'little')


# --- the fields of all certificates of one text <-> symbols and digits --------------------------------------------------------
# way of a run of fields:  0 all digits below the leading one   1 at most 53 digits, zeros below   2 zeros below, their number as a second symbol
def put(rows, k, m):
    """rows (lists of signed fields) -> ways, symbols (column after column), digits"""
    N = len(rows); cols = list(zip(*rows)); ways = []; sym = bytearray(); keep = []; j = 0
    for name, n in groups(k, m):
        C = cols[j:j + n]; j += n; full = part = odd = 0; double = True
        for c in C:
            for v in c:
                if v:
                    v = abs(v); L = v.bit_length(); z = (v & -v).bit_length() - 1; full += L - 1; part += min(L, 53) - 1; odd += max(0, L - z - 2) + 3
                    if L - z > 53: double = False
        w = 2 if odd < min(full, part if double else full) else 1 if double and part < full else 0; ways.append(w)
        for c in C:
            sym += bytes([2 * abs(v).bit_length() + (v < 0) for v in c])
            if w == 2: sym += bytes([((v & -v).bit_length() - 1 if v else 0) for v in c])
        keep.append((w, n))
    out = []; W = [w for w, n in keep for _ in range(n)]
    for r in rows:
        acc = 0; at = 0
        for w, v in zip(W, r):
            v = abs(v); L = v.bit_length()
            if L < 2: continue
            if w == 0: nb = L - 1; x = v ^ (1 << nb)
            elif w == 1:
                nb = L - 1; x = v ^ (1 << nb)
                if L > 53: x >>= L - 53; nb = 52
            else:
                z = (v & -v).bit_length() - 1; nb = L - z - 2
                if nb < 1: continue
                x = (v ^ (1 << (L - 1))) >> (z + 1)
            acc |= x << at; at += nb
        out.append(acc.to_bytes((at + 7) // 8, 'little'))
    return ways, bytes(sym), b''.join(out)


def get(N, k, m, ways, sym, at, dig, pos):
    """the inverse of put: rows, and the places reached in sym and dig"""
    cols = []
    for w, (name, n) in zip(ways, groups(k, m)):
        for _ in range(n):
            s = sym[at:at + N]; at += N
            if w == 2: cols.append((w, s, sym[at:at + N])); at += N
            else: cols.append((w, s, None))
    rows = []
    for r in range(N):
        plan = []; bits = 0
        for w, s, t in cols:
            x = s[r]; L = x >> 1; z = 0
            if L < 2: nb = 0
            elif w == 0: nb = L - 1
            elif w == 1: nb = 52 if L > 53 else L - 1
            else: z = t[r]; nb = max(0, L - z - 2)
            plan.append((w, x & 1, L, z, nb)); bits += nb
        ln = (bits + 7) // 8; acc = int.from_bytes(dig[pos:pos + ln], 'little'); pos += ln; row = []
        for w, neg, L, z, nb in plan:
            if L == 0: row.append(0); continue
            v = 1 << (L - 1)
            if nb:
                x = acc & ((1 << nb) - 1); acc >>= nb
                if w == 0: v |= x
                elif w == 1: v |= x << (L - 53) if L > 53 else x
                else: v |= x << (z + 1)
            if w == 2 and z < L - 1: v |= 1 << z
            row.append(-v if neg else v)
        rows.append(row)
    return rows, at, pos


# --- texts <-> frames and integers -------------------------------------------------------------------------------------------
def layout(P, text):
    """(W1, W2, k, m) of the integers of a text, from the two widths named in its head and the length of the integers; None if none fits"""
    w = re.search(r'W1 = (\d+),\s*W2 = (\d+)', text)
    if not w: return None
    W1, W2 = int(w.group(1)), int(w.group(2)); B = max(p.bit_length() for p in P); best = None
    for k in (1, 2, 3, 4):
        for m in range(3, 16):
            n1, n2 = sizes(k, m); b = W1 * n1 + W2 * n2
            if 0 <= b - B < W2 and (best is None or b - B < best[0]): best = (b - B, k, m)
    return (W1, W2, best[1], best[2]) if best else None


def write_book(path, items):
    """items: (module, text)"""
    head = []; frames = []; syms = []; digs = []
    for name, text in items:
        assert MARK not in text; P = [int(x) for x in LONG.findall(text)]; frame = LONG.sub(MARK, text); e = [name, len(P)]
        if P:
            q = layout(P, text)
            if q:
                W1, W2, k, m = q; n1, n2 = sizes(k, m); rows = [fields(p, W1, n1, W2, n2) for p in P]
                assert all(integer(r, W1, n1, W2, n2) == p for r, p in zip(rows, P)); ways, s, d = put(rows, k, m); e += [W1, W2, k, m, ways, len(d)]
            else:
                s = b''; b = [p.to_bytes((p.bit_length() + 7) // 8, 'little') for p in P]; d = b''.join(b); e += [[len(x) for x in b], len(d)]
            syms.append(s); digs.append(d)
        frames.append(frame); head.append(e)
    save(path, head, frames, b''.join(syms), b''.join(digs))


def save(path, head, frames, sym, dig):
    with open(path, 'wb') as f:
        f.write(xz(b'CERTBOOK 2\n' + json.dumps(head, separators=(',', ':')).encode() + b'\n', SMALL) + xz(letters(sym) + b'\n', LETTERS))
        f.write(xz(letters(dig) + b'\n', RANDOM) + xz('\x02'.join(frames).encode('utf-8'), SMALL))


def whole(path):
    """the bytes of a book: the file in data/, or the same file out of one of the tar files of DATA.tsv that lie in this folder; so nothing has to be unpacked"""
    if os.path.exists(path):
        with open(path, 'rb') as f: return f.read()
    home = os.path.dirname(os.path.dirname(os.path.abspath(path))); name = 'data/' + os.path.basename(path)
    for t in sorted(x for x in os.listdir(home) if x.endswith('.tar')):
        with tarfile.open(os.path.join(home, t)) as T:
            try: return T.extractfile(name).read()
            except KeyError: pass
    raise SystemExit('%s is not here: it lies in one of the tar files that DATA.tsv names; they belong into the folder %s' % (name, home))


def load(path):
    """head, frames, symbols, digits of a book"""
    b = lzma.decompress(whole(path))
    a = b.index(b'\n'); h = b.index(b'\n', a + 1); s = b.index(b'\n', h + 1); d = b.index(b'\n', s + 1)
    if b[:a] != b'CERTBOOK 2': raise ValueError('not a book: ' + path)
    return json.loads(b[a + 1:h]), b[d + 1:].decode('utf-8').split('\x02'), unletters(b[h + 1:s]), unletters(b[s + 1:d])


def read_book(path, want=None):
    """yields (module, text) for all texts of a book, or only for the module wanted"""
    head, frames, sym, dig = load(path); at = pos = 0
    for e, frame in zip(head, frames):
        name, N = e[0], e[1]; mine = want is None or name == want
        if N == 0:
            if mine: yield name, frame
            continue
        if len(e) == 4:
            P = []; p = pos; pos += e[3]
            if mine:
                for x in e[2]: P.append(int.from_bytes(dig[p:p + x], 'little')); p += x
        else:
            W1, W2, k, m, ways, ld = e[2:]; n1, n2 = sizes(k, m); ns = N * sum(n * (2 if w == 2 else 1) for w, (_, n) in zip(ways, groups(k, m)))
            if mine: rows, a, p = get(N, k, m, ways, sym, at, dig, pos); assert (a, p) == (at + ns, pos + ld); P = [integer(r, W1, n1, W2, n2) for r in rows]
            at += ns; pos += ld
        if mine:
            t = frame.split(MARK); assert len(t) == N + 1; o = [t[0]]
            for p, x in zip(P, t[1:]): o.append(str(p)); o.append(x)
            yield name, ''.join(o)
            if want is not None: return
