"""tube_tables.py: tables of tubes. One block holds all leaves of one kind: the frames of the texts, for each tube its name and box, a start value (unit 2^-12), the radii, the numbers of the
sign conditions, and the differences between the stored coefficients and those that ptm_numbers computes from box and start value (unit = the last kept place). Whole numbers only."""
import json, lzma, re, struct
from fractions import Fraction as Fr
ONE = 1 << 60; NN = re.compile(r'\(nathex% "([0-9a-f]+)"\)|\(nat_lit (\d+)\)')
def kept(d): return [(a, b, c) for a in range(d + 1) for b in range(d + 1 - a) for c in range(d + 1 - a - b)]
def comp(x):                               # stored whole number -> coefficients
    w = x & 127; L = (x >> 7) & 127; c = (x >> 14) & ((1 << L) - 1); x >>= 14 + L; m = (1 << w) - 1; h = 1 << (w - 1); return [((x >> (w * t)) & m) - h for t in range(c)]
def uncomp(v):                             # coefficients -> stored whole number (as narrow as possible)
    c = len(v)
    while c and v[c - 1] == 0: c -= 1
    v = v[:c]; mx = max([abs(q) for q in v] + [0]); w = max(1, mx.bit_length() + 1 if mx else 1); L = c.bit_length(); s = 14 + L; h = 1 << (w - 1); b = 0
    for q in reversed(v): b = (b << w) | (q + h)
    return w | (L << 7) | (c << 14) | (b << s)
def lit(x): return '(nat_lit %d)' % x if x < 1 << 64 else '(nathex%% "%x")' % x
def intlit(x): return '(Int.ofNat %s)' % lit(x) if x >= 0 else '(Int.negSucc %s)' % lit(-x - 1)
RA = re.compile(r'\(nathex% "([0-9a-f]+)"\)|(\d+)')
def radii(s): return [int(a, 16) if a else int(b) for a, b in RA.findall(s)]
def radius(x): return str(x) if x < 1 << 64 else lit(x)
def nats(s): return [int(a, 16) if a else int(b) for a, b in NN.findall(s)]
def box_ints(box): v = [Fr(x) for x in box.split(',')]; return [int((v[2 * i] + v[2 * i + 1]) / 2 * ONE) for i in range(3)], [int((v[2 * i + 1] - v[2 * i]) / 2 * ONE) for i in range(3)]
def tube_text(cen, rad, inv, atoms, m):    # lists of coefficient lists (real, imaginary in turn)
    p = lambda v: ', '.join('(%s, %s)' % (lit(uncomp(v[2 * k])), lit(uncomp(v[2 * k + 1]))) for k in range(len(v) // 2))
    return '⟨0, [%s], [%s], [%s], [], [%s], []⟩' % (p(cen), ', '.join(map(radius, rad)), ', '.join('[' + p(inv[2 * m * i:2 * m * (i + 1)]) + ']' for i in range(m)), atoms)
def planes(v, w): b = b''.join(int(x).to_bytes(w, 'little', signed=True) for x in v); return b''.join(b[k::w] for k in range(w))
def unplanes(b, w): n = len(b) // w; t = bytearray(len(b)); [t.__setitem__(slice(k, None, w), b[k * n:(k + 1) * n]) for k in range(w)]; return [int.from_bytes(t[i * w:i * w + w], 'little', signed=True) for i in range(n)]
def varint(o, x):
    x = 2 * x if x >= 0 else -2 * x - 1
    while x > 127: o.append(x & 127 | 128); x >>= 7
    o.append(x)
def varints(b):
    o = []; x = s = 0
    for c in b:
        x |= (c & 127) << s; s += 7
        if c < 128: o.append(x >> 1 if x & 1 == 0 else -(x >> 1) - 1); x = s = 0
    return o
FL = [dict(id=lzma.FILTER_LZMA2, preset=9 | lzma.PRESET_EXTREME, dict_size=1 << 26, lc=0, lp=0, pb=0)]; FT = [dict(id=lzma.FILTER_LZMA2, preset=9 | lzma.PRESET_EXTREME, dict_size=1 << 26)]
def squeeze(b, f=FL): return lzma.compress(bytes(b), format=lzma.FORMAT_RAW, filters=f)
def widen(b, f=FL): return lzma.decompress(b, format=lzma.FORMAT_RAW, filters=f)
def seven(b):                              # seven bits a byte, highest bit set: length in 5 bytes, then groups of 7 bytes as 8
    n = len(b); b = bytes(b) + bytes(-n % 7); o = [bytes((n >> 7 * i) & 127 | 128 for i in range(5))]
    for i in range(0, len(b), 7):
        x = int.from_bytes(b[i:i + 7], 'little'); x = (x & 0xfffffff) | (x & 0xfffffff0000000) << 4; x = (x & 0x3fff00003fff) | (x & 0xfffc0000fffc000) << 2; x = (x & 0x7f007f007f007f) | (x & 0x3f803f803f803f80) << 1; o.append((x | 0x8080808080808080).to_bytes(8, 'little'))
    return b''.join(o)
def eight(b):                              # back
    n = sum((b[i] & 127) << 7 * i for i in range(5)); o = []
    for x in struct.unpack('<%dQ' % ((len(b) - 5) // 8), b[5:]):
        x &= 0x7f7f7f7f7f7f7f7f; x = (x & 0x7f007f007f007f) | (x & 0x7f007f007f007f00) >> 1; x = (x & 0x3fff00003fff) | (x & 0x3fff00003fff0000) >> 2; o.append(((x & 0xfffffff) | (x & 0xfffffff00000000) >> 4).to_bytes(7, 'little'))
    return b''.join(o)[:n]
def positions(d, dY): K = kept(d); return len(K), [i for i, a in enumerate(K) if sum(a) <= dY]
def write_block(h, start, rad, nums, drops, dc, dy, esc):
    """h: dict; start, rad, nums: whole numbers in order; drops, dc, dy: byte strings, place by place; esc: whole numbers"""
    e = bytearray(); [varint(e, x) for x in esc]; w = [max([(abs(x).bit_length() + 8) // 8 for x in v] + [1]) for v in (start, rad, nums)]; S = [squeeze(planes(v, k)) for v, k in zip((start, rad, nums), w)] + [squeeze(drops), squeeze(dc), squeeze(dy), squeeze(e)]; h = dict(h, len=[len(s) for s in S], width=w); H = squeeze(json.dumps(h, ensure_ascii=False, separators=(',', ':')).encode(), FT)
    return struct.pack('<I', len(H)) + H + b''.join(S), [len(H)] + [len(s) for s in S]
def read_block(b):
    k = struct.unpack_from('<I', b)[0]; h = json.loads(widen(b[4:4 + k], FT)); at = 4 + k; S = []
    for n in h['len']: S.append(b[at:at + n]); at += n
    w = h.get('width', [4, 8, 9]); return h, unplanes(widen(S[0]), w[0]), unplanes(widen(S[1]), w[1]), unplanes(widen(S[2]), w[2]), widen(S[3]), widen(S[4]), widen(S[5]), varints(widen(S[6]))
