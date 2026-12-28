"""leaf_texts.py: the texts PoleY.<pack>.<P or N><sheet>.M<number> out of tables and the program chart_numbers. One block holds the files of one sheet of one pack: frames of the texts and, for each
box, its middle and half widths (unit 2^-40), the start zero (unit 2^-12), the radii, the scales, and the few numbers in which the text differs from the computed ones."""
import json, lzma, re, struct, subprocess
WZ = [32 if g <= 1 else 24 if g <= 3 else 16 for g in range(7) for a in range(g + 1) for b in range(g - a + 1)]; WY = [24] * 4
def fields(x, ws):                         # packed whole number -> signed numbers, and what is left
    o = []
    for w in ws: f = x & ((1 << w) - 1); x >>= w; m = f >> 1; o.append(-m if f & 1 else m)
    return o, x
def packed(rows, ws):                      # lists of signed numbers -> one whole number
    b = bytearray(); assert all(w % 8 == 0 for w in ws)
    for r in rows:
        for v, w in zip(r, ws): b += (2 * abs(v) + (v < 0)).to_bytes(w // 8, 'little')
    return int.from_bytes(b, 'little')
FL = [dict(id=lzma.FILTER_LZMA2, preset=9 | lzma.PRESET_EXTREME)]
def squeeze(b): return lzma.compress(bytes(b), format=lzma.FORMAT_RAW, filters=FL)
def widen(b): return lzma.decompress(b, format=lzma.FORMAT_RAW, filters=FL)
def planes(v, w): b = b''.join(int(x).to_bytes(w, 'little', signed=True) for x in v); return b''.join(b[k::w] for k in range(w))
def unplanes(b, w): n = len(b) // w; t = bytearray(len(b)); [t.__setitem__(slice(k, None, w), b[k * n:(k + 1) * n]) for k in range(w)]; return [int.from_bytes(t[i * w:i * w + w], 'little', signed=True) for i in range(n)]
def seven(b):                              # seven bits a byte, highest bit set
    n = len(b); b = bytes(b) + bytes(-n % 7); o = [bytes((n >> 7 * i) & 127 | 128 for i in range(5))]
    for i in range(0, len(b), 7): x = int.from_bytes(b[i:i + 7], 'little'); o.append(bytes((x >> 7 * k) & 127 | 128 for k in range(8)))
    return b''.join(o)
def eight(b):
    n = sum((b[i] & 127) << 7 * i for i in range(5)); o = []
    for i in range(5, len(b), 8): o.append(sum((b[i + k] & 127) << 7 * k for k in range(8)).to_bytes(7, 'little'))
    return b''.join(o)[:n]
def write_block(h, box, zero, rad):
    S = [squeeze(planes(box, 6)), squeeze(planes(zero, 4)), squeeze(planes(rad, 6))]; H = squeeze(json.dumps(dict(h, len=[len(s) for s in S]), ensure_ascii=False, separators=(',', ':')).encode()); return seven(struct.pack('<I', len(H)) + H + b''.join(S))
def read_block(b):
    b = eight(b); k = struct.unpack_from('<I', b)[0]; h = json.loads(widen(b[4:4 + k])); at = 4 + k; S = []
    for n, w in zip(h['len'], (6, 4, 6)): S.append(unplanes(widen(b[at:at + n]), w)); at += n
    return h, S[0], S[1], S[2]
class Numbers:
    def __init__(s, prog, charts): s.p = subprocess.Popen([prog, charts], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
    def __call__(s, side, box, SZ, SY, zero):
        s.p.stdin.write(' '.join(map(str, [side] + box + [SZ, SY] + zero)) + '\n'); s.p.stdin.flush(); a = s.p.stdout.readline().split()
        if len(a) != 2480: raise SystemExit('chart_numbers gave no answer')
        return list(map(int, a))
def natlist(v): return '[' + ', '.join(map(str, v)) + ']'
class Sheet:
    """h: set, side, n (boxes), files [[number as in the name, count, class]], classes [[head, tail, record frame]], scales [[LW, SZ, SY]], scale (one a box, or 0), ells {box: list}, off {box: [[place, difference]]}"""
    def __init__(s, block, ask): s.h, s.box, s.zero, s.rad = read_block(block); s.ask = ask; s.first = {}; s.places()
    def places(s, k=0):
        for f, n, c in s.h['files']: s.first[f] = (k, n, c); k += n
    def record(s, i):
        h, n = s.h, s.h['n']; LW, SZ, SY = h['scales'][h['scale'][i] if h['scale'] else 0]; b = s.box[i::n]; a = s.ask(h['side'], b, SZ, SY, s.zero[i::n])
        for p, d in h['off'].get(str(i), []): a[p] += d
        rd = s.rad[i::n]; el = h['ells'].get(str(i)) or [int(.9 * r) for r in rd]; z = packed(([a[168 * j + 2 * m + q] for m in range(84)] for j in range(10) for q in (0, 1)), WZ); y = packed(([a[1680 + 8 * j + 2 * m + q] for m in range(4)] for j in range(100) for q in (0, 1)), WY)
        return {'\x02': natlist(b[:3]), '\x03': natlist(b[3:]), '\x04': natlist(rd), '\x05': natlist(el), '\x06': str(z), '\x07': str(y), '\x08': str(LW), '\x0e': str(SZ), '\x0f': str(SY)}
    def text(s, number):                   # number as it stands in the name, for instance '007'
        k, n, c = s.first[number]; head, tail, rec = s.h['classes'][c]; mod = '%s.M%s' % (s.h['set'], number); o = [head]
        for i in range(n):
            t = rec.replace('\x10', str(i))
            for a, b in s.record(k + i).items(): t = t.replace(a, b)
            o.append(t)
        return (''.join(o) + tail).replace('\x01', mod)
