"""table.py: reads the tables data/tables/<number>.tab.gz (hexadecimal digits, packed with gzip) and gives the texts of their files, one after the other.

A table begins with the length of its head (4 bytes) and the head, a list in JSON: row, bytes a number (0 = lines of text, 12 = numbers below 2^96), way of packing, planes (1 = first all lowest
bytes, then the next ones ..), packed length, number of its entries.  The rows follow, each packed on its own (LZMA2).  lines.py says what they mean."""
import array, json, lzma, struct
import lines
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
def names(b): return In(b, 'name').S['name']
def texts(b, want=None):
    """all pairs (module, text) of a table, or only those with want(module)"""
    return lines.decode(In(b), want)
