"""tube_texts.py: the texts I23PL.<unit>.L<number> out of tables. One block holds the files of one unit: frames of the texts, and for each certificate its name, its box, a start value of the root
(unit 2^-16), the radii, and the few units of the last place in which slopes and inverse differ from the exact ones."""
import json, lzma, re, struct
import root_numbers as R
FL = [dict(id=lzma.FILTER_LZMA2, preset=9 | lzma.PRESET_EXTREME)]
def squeeze(b): return lzma.compress(bytes(b), format=lzma.FORMAT_RAW, filters=FL)
def widen(b): return lzma.decompress(b, format=lzma.FORMAT_RAW, filters=FL)
def planes(v, w): b = b''.join(int(x).to_bytes(w, 'little', signed=True) for x in v); return b''.join(b[k::w] for k in range(w))
def unplanes(b, w): n = len(b) // w; t = bytearray(len(b)); [t.__setitem__(slice(k, None, w), b[k * n:(k + 1) * n]) for k in range(w)]; return [int.from_bytes(t[i * w:i * w + w], 'little', signed=True) for i in range(n)]
def seven(b):                              # seven bits a byte, highest bit set
    n = len(b); b = bytes(b) + bytes(-n % 7); o = [bytes((n >> 7 * i) & 127 | 128 for i in range(5))]
    for i in range(0, len(b), 7):
        x = int.from_bytes(b[i:i + 7], 'little'); x = (x & 0xfffffff) | (x & 0xfffffff0000000) << 4; x = (x & 0x3fff00003fff) | (x & 0xfffc0000fffc000) << 2; x = (x & 0x7f007f007f007f) | (x & 0x3f803f803f803f80) << 1; o.append((x | 0x8080808080808080).to_bytes(8, 'little'))
    return b''.join(o)
def eight(b):
    n = sum((b[i] & 127) << 7 * i for i in range(5)); o = []
    for x in struct.unpack('<%dQ' % ((len(b) - 5) // 8), b[5:]):
        x &= 0x7f7f7f7f7f7f7f7f; x = (x & 0x7f007f007f007f) | (x & 0x7f007f007f007f00) >> 1; x = (x & 0x3fff00003fff) | (x & 0x3fff00003fff0000) >> 2; o.append(((x & 0xfffffff) | (x & 0xfffffff00000000) >> 4).to_bytes(7, 'little'))
    return b''.join(o)[:n]
def write_block(h, start, rad, off): S = [squeeze(planes(start, 4)), squeeze(planes(rad, 10)), squeeze(off)]; H = squeeze(json.dumps(dict(h, len=[len(s) for s in S]), ensure_ascii=False, separators=(',', ':')).encode()); return seven(struct.pack('<I', len(H)) + H + b''.join(S))
def read_block(b):
    b = eight(b); k = struct.unpack_from('<I', b)[0]; h = json.loads(widen(b[4:4 + k])); at = 4 + k; S = []
    for n in h['len']: S.append(widen(b[at:at + n])); at += n
    return h, unplanes(S[0], 4), unplanes(S[1], 10), S[2]
PAD = 1 << 34
def whole(x): a, b = float(x).as_integer_ratio(); return (a << 80) // b if (a << 80) % b == 0 else round((a << 80) / b)
def li(v): return '[' + ', '.join('(%d)' % x for x in v) + ']'
def lli(M): return '[' + ', '.join(li(r) for r in M) + ']'
class Unit:
    """h: unit, chart, n, files [[number, first record, count, class]], heads, frames; a record: [words of the name, its short sum, middle, half widths, frame] and, where the comment gives the box rounded, [middle, half widths] in units"""
    def __init__(s, block, systems): s.h, s.start, s.rad, s.off = read_block(block); s.S = systems[s.h['chart']]; s.far = {(i, j): v for i, j, v in s.h['far']}; s.first = {}; k = 0; s.places()
    def places(s, k=0):
        for f, i, n, c in s.h['files']: s.first[f] = (k, i, n, c); k += n
    def numbers(s, k):
        n = s.h['n']; w, sha, mid, half, fr = s.h['records'][k][:5]; pc = [whole(x) for x in mid]; h = [whole(x) + PAD for x in half]; pc, h = (s.h['records'][k][5:] or [[pc, h]])[0]; st = s.start[k::n]; a, b, V, Y, _ = R.certificate(s.S, pc, list(zip(st[:6], st[6:]))); f = a + b + [x for r in V for x in r] + [x for r in Y for x in r]
        for j, d in enumerate(s.off[k::n]):
            if d: f[j] += s.far[k, j] if d == 128 else d - 256 if d > 128 else d
        Y = [f[60 + 12 * i:72 + 12 * i] for i in range(12)]; r = s.rad[k::n]
        return {'\x05': li(pc), '\x06': li(h), '\x07': li(f[:6]), '\x08': li(f[6:12]), '\x0e': lli([f[12 + 4 * i:16 + 4 * i] for i in range(12)]), '\x0f': li(r[:6]), '\x10': li(r[6:]), '\x11': lli(Y), '\x12': lli(R.back(Y))}
    def text(s, number):
        k, i, n, c = s.first[number]; mod = 'I23PL.%s.L%s' % (s.h['unit'], number); o = []; ax = []
        for q in range(n):
            w, sha, mid, half, fr = s.h['records'][k + q][:5]; nm = w + sha[:8]; t = s.h['frames'][fr].replace('\x02', str(i[q])).replace('\x03', sha).replace('\x04', str(mid)).replace('\x13', str(half))
            for a, b in s.numbers(k + q).items(): t = t.replace(a, b)
            o.append(t.replace('\x01', nm)); ax.append('#print axioms ISO23SL.%s_sk\n' % nm)
        return s.h['heads'][c][0].replace('\x01', mod).replace('\x02', str(i[0])).replace('\x03', str(i[-1])) + ''.join(o) + s.h['heads'][c][1] + ''.join(ax)
