"""table.py: reads the tables data/tables/<number>.tab.gz (hexadecimal digits, packed with gzip) and gives the texts of their files, one after the other.

A table begins with the length of its head (4 bytes) and the head, a list in JSON: row, bytes a number (0 = lines of text, 12 = numbers below 2^96), way of packing, planes (1 = first all lowest
bytes, then the next ones ..), packed length, number of its entries.  The rows follow, each packed on its own (LZMA2).  The row "how" says for every file what it is: 0 = a file with the data of a column,
4 = a file ..Glue, 1 = kept whole.  Trees that occur at least three times in a table stand once in a dictionary, the others where they occur."""
import array, json, lzma, re, struct
import cells as Z, column as K, join as G
O = 1 << 90
FILT = {'a': (3, 0, 0), 'b': (0, 2, 2), 'c': (0, 0, 0), 'd': (1, 1, 1), 'e': (4, 0, 0)}
def filt(k): lc, lp, pb = FILT[k]; return [{'id': lzma.FILTER_LZMA2, 'dict_size': 1 << 26, 'lc': lc, 'lp': lp, 'pb': pb, 'mode': lzma.MODE_NORMAL, 'nice_len': 273, 'mf': lzma.MF_BT4, 'depth': 512}]
def unplanes(b, w):
    n = len(b) // w; o = bytearray(len(b))
    for i in range(w): o[i::w] = b[i * n:(i + 1) * n]
    return bytes(o)
class In:
    def __init__(s, b, only=None):
        n, = struct.unpack_from('<I', b); at = 4 + n; s.S = {}; s.p = {}
        for k, w, f, p, z, c in json.loads(b[4:at]):
            y = b[at:at + z]; at += z
            if only and k != only: continue
            x = lzma.decompress(y, format=lzma.FORMAT_RAW, filters=filt(f)); s.p[k] = 0
            if w == 0: s.S[k] = x.decode().split('\n')
            else: x = unplanes(x, w) if p else x; s.S[k] = array.array({1: 'B', 2: 'H', 4: 'I'}[w], x) if w < 12 else [int.from_bytes(x[i:i + 12], 'little') for i in range(0, len(x), 12)]
    def one(s, k): i = s.p[k]; s.p[k] = i + 1; return s.S[k][i]
    def many(s, k, n):
        if not n: return []
        i = s.p[k]; s.p[k] = i + n; return s.S[k][i:i + n]
FK = re.compile(r'BulkRoots2\.rootBox(M?) (\d+) (\d+)(?: (\d+))? \(\x03 \* (\d+) \+ i\)')
def number(x): return int(x.rsplit('J', 1)[1])
def roots(f, x, n):
    """the boxes of the n roots of the column x, by the formula that stands in its frame; none, when there is no formula"""
    m = FK.search(f); u = m and int(m[2])
    if not m or u not in Z.HX: return None
    return tuple(Z.root(u, int(m[3]), int(m[4] or 1), number(x) * int(m[5]) + i) for i in range(n))
def stem(n): return re.sub(r'(D|Glue)$', '', n)
def names(b): return In(b, 'name').S['name']
def texts(b, want=None):
    s = In(b); one, many = s.one, s.many; F = [json.loads(x) for x in s.S.get('frames', [])]; N = [x - O for x in s.S.get('d.num', [])]; D = s.S.get('d.tree', []); box = lambda: tuple(N[one('R%d' % i)] for i in range(10))
    for n in s.S['name']:
        w = want is None or want(n); h = one('how'); x = stem(n)
        if h == 1:
            t = one('whole')
            if w: yield n, json.loads(t)
            continue
        f = F[one('frame')]
        if h == 0:
            form = one('form'); nr = one('nr'); k = one('n'); B = [box() for _ in range(nr)] if one('k.root') else None; tr = [D[i - 1] if i else one('d.new') for i in many('tree', k)]
            if w: yield n, K.write(f, x, B or roots(f, x, nr), tr, form)
        else:
            p = one('c.p'); nr = one('c.nr'); a = one('c.nn'); rn = one('c.rn'); ends = R = None
            if p: ends = []; e = 0; [ends.append(e := e + y) for y in many('c.e', p - 1)]; ends.append(a)
            else: R = many('c.r', rn)
            if w: yield n, G.chain(n, f, ends, R, nr, a, rn)
