"""tiles.py: the tile certificates of a Lean text, as whole numbers, and back. A certificate is written in one fixed way: { x2c := .., hw2 := .., x3c := .., hw3 := .., zCub := { z0 .. z6 }, Y0 .. Y6, rCert, rTube,
sc0 .. sc6, killKind }. X = 7 unknowns x 10 coefficients (complex), Y = 7 x 7 entries x 3 coefficients (complex)."""
import re, struct, subprocess
N, NX, NY = 7, 10, 3; P = 2 * N * NX + 2 * N * N * NY; NUM = re.compile(r':= (-?\d+)'); BLOCK = re.compile(r'\{ x2c := .*?killKind := \d+ \}', re.S)
def shape():
    c = lambda n: ', '.join('a%d := { re := #, im := # }' % i for i in range(n))
    return ('{ x2c := #, hw2 := #, x3c := #, hw3 := #,\n  zCub := { ' + ', '.join('z%d := { %s, e := # }' % (i, c(NX)) for i in range(N)) + ' },\n  ' + ', '.join('Y%d := { %s }' % (i, ', '.join('r%d := { %s }' % (j, c(NY)) for j in range(N))) for i in range(N))
            + ',\n  rCert := #, rTube := #,\n  ' + ', '.join('sc%d := #' % i for i in range(7)) + ', killKind := # }')
SHAPE = shape(); COUNT = SHAPE.count('#')
XT = [4 + 21 * i + 2 * k + s for i in range(N) for s in (0, 1) for k in range(NX)]; Y0 = 4 + 21 * N; YT = [Y0 + 6 * (N * i + j) + 2 * k + s for i in range(N) for j in range(N) for s in (0, 1) for k in range(NY)]
PLACES = XT + YT; ROOT = [4 + 21 * i + s for i in range(N) for s in (0, 1)]; R0 = Y0 + 6 * N * N; REST = [0, 1, 2, 3] + [4 + 21 * i + 20 for i in range(N)] + list(range(R0, COUNT)); assert len(PLACES) == P and COUNT == P + len(REST)
BITS = SHAPE.split('#')
def read(text):
    """text -> (the text with \\x01 in the place of every certificate, list of certificates, 455 numbers each)"""
    C = []
    def f(m):
        b = m.group(0)
        if NUM.sub(':= #', b) != SHAPE: return b
        C.append([int(x) for x in NUM.findall(b)]); return '\x01'
    s = BLOCK.sub(f, text); return s, C
ROW = re.compile(r'0x([0-9a-f]{2000,})')
def row_of(v):                                         # a certificate as one whole number: the width of the widest field in 8 bits, then the 455 fields, each n >= 0 as 2 n, n < 0 as -2 n - 1
    z = [x << 1 if x >= 0 else (-x << 1) - 1 for x in v]; w = max(x.bit_length() for x in z); s = bytearray(); n = 0
    for x in reversed(z): n = n << w | x
    return n << 8 | w
def of_row(n):
    w = n & 255; n >>= 8; m = (1 << w) - 1; b = bin(n)[2:].zfill(w * COUNT); return None if w == 0 or len(b) > w * COUNT else [-(x + 1 >> 1) if x & 1 else x >> 1 for x in (int(b[len(b) - w * (i + 1):len(b) - w * i], 2) for i in range(COUNT))]
def read_rows(text):
    """the same for texts that hold their certificates as such numbers: \x03 in the place of every row"""
    C = []
    def f(m):
        n = int(m.group(1), 16); v = of_row(n)
        if v is None or not all(v[COUNT - 8:COUNT - 1]) or '%x' % n != m.group(1) or row_of(v) != n: return m.group(0)      # a row of another kind, with fewer numbers, has no seven scales
        C.append(v); return '\x03'
    s = ROW.sub(f, text); return s, C
def write_rows(skeleton, C):
    s = skeleton.split('\x03'); assert len(s) == len(C) + 1; o = [s[0]]
    for v, r in zip(C, s[1:]): o += ['0x%x' % row_of(v), r]
    return ''.join(o)
def write(skeleton, C):
    s = skeleton.split('\x01'); assert len(s) == len(C) + 1; o = [s[0]]
    for v, r in zip(C, s[1:]): o.append(BITS[0]); [o.extend((str(x), b)) for x, b in zip(v, BITS[1:])]; o.append(r)
    return ''.join(o)
def word(g): return g & 15 | (g & 128) << 1 | (g >> 4 & 7) << 9      # a tile's byte: number of the program, 16 x the way of the products, 128 for a symmetric tile
def call(exe, programs, mode, data): r = subprocess.run([exe, programs, '3', '1', '80', mode], input=data, stdout=subprocess.PIPE); assert r.returncode == 0, 'tile_numbers ended with %d' % r.returncode; return r.stdout
i16 = lambda v: v.to_bytes(16, 'little', signed=True)
def differences(exe, programs, G, C):
    d = call(exe, programs, 'differences', b''.join(struct.pack('<i', word(g)) + b''.join(i16(v[k]) for k in (0, 2, 1, 3)) + b''.join(i16(v[k]) for k in PLACES) for g, v in zip(G, C))); n = len(C); D = struct.unpack_from('<%dq' % (n * P), d); z, = struct.unpack_from('<q', d, 8 * n * P)
    return D, [(struct.unpack_from('<q', d, 8 * n * P + 8 + 24 * i)[0], int.from_bytes(d[8 * n * P + 16 + 24 * i:8 * n * P + 32 + 24 * i], 'little', signed=True)) for i in range(z)]
def numbers(exe, programs, G, A, D, E):
    """A = for each tile the REST numbers and then the root; D, E as from differences -> all certificates"""
    n = len(G); m = len(REST); d = struct.pack('<qq', n, len(E)) + b''.join(struct.pack('<i', word(G[i])) + b''.join(i16(A[i][k]) for k in (0, 2, 1, 3)) + b''.join(i16(x) for x in A[i][m:]) + struct.pack('<%dq' % P, *D[i * P:(i + 1) * P]) for i in range(n)) + b''.join(struct.pack('<q', w) + i16(e) for w, e in E)
    o = call(exe, programs, 'numbers', d); C = []
    for i in range(n):
        v = [0] * COUNT; b = o[16 * P * i:16 * P * (i + 1)]
        for k, w in zip(REST, A[i]): v[k] = w
        for j, k in enumerate(PLACES): v[k] = int.from_bytes(b[16 * j:16 * j + 16], 'little', signed=True)
        C.append(v)
    return C
def mirrored(v): X = lambda i, k, s: v[4 + 21 * i + 2 * k + s]; return all(X(i, k, 1) == 0 for i in (0, 1, 6) for k in range(NX)) and all(X(i + 1, k, 0) == X(i, k, 0) and X(i + 1, k, 1) == -X(i, k, 1) for i in (2, 4) for k in range(NX))      # the zero is its own mirror image, number for number: 128 is added to the program's number
def names(programs): return [l.split()[1] for l in open(programs) if l.startswith('P ')]
