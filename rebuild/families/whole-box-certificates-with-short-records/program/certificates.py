"""The numbers of the certificates, out of the tables, and the text of a file L.

A certificate belongs to a box of three real parameters and to one solution of seven complex equations over it.  Its numbers are whole, in units of 2^-64:
  the centre: seven polynomials of degree at most six in u in [-1, 1]^3 (the place in the box), 84 coefficients of the real and 84 of the imaginary part;
  an approximate inverse of the matrix of derivatives: 49 polynomials of degree at most three, 20 + 20 coefficients;
  radii of two kinds, 14 each.
Centre and inverse are the least-squares fit, in double precision, to the solution at 729 nodes of the box.  fit_numbers.cpp computes this fit from the box and a rounded solution, with the same result on every processor.
The first computation went another way through the same formulas, and its last digits depended on the processor; the tables hold the differences to it, in units of the last place of a double.

A block of data/cells-<number>.xz is an xz stream of its own.  Its first line (JSON) says n = number of certificates, p = number of byte planes, o = the column of each certificate (they are sorted by the size of their differences),
k = a letter for each column (which of the three matrices data/matrix_<letter>.txt.xz: the first computation multiplied in blocks whose length depended on the processor), r = {column: [shift of the rounded solution, steps out to
the nodes]} where these are not 44 and 1, e = {column: [[place, whole number], ..]} for numbers that are kept as they are.  Behind it stand, in bytes of seven bits (see eight), the 48 whole numbers of every certificate (16 bytes each, two's complement, lowest byte first,
byte b of number j of column i at (16 j + b) n + i): middle and half widths of the box, 14 numbers of the rounded solution, radN, rinN; then the differences, place by place, in p planes of bytes, the lowest first
(difference j of column i at j n + i of its plane; 2 d stands for d >= 0 and -2 d - 1 for d < 0)."""
import json, lzma, os, shutil, subprocess, sys
HERE = os.path.dirname(os.path.abspath(__file__)); DATA = os.path.join(os.path.dirname(HERE), 'data')
N, CENTRE, INVERSE = 7, 84, 20; WHOLE = 6 + 6 * N; PLACES = 2 * N * CENTRE + 2 * N * N * INVERSE
LOW = bytes(x & 127 for x in range(256)); HIGH = [bytes(128 * (x >> i & 1) for x in range(256)) for i in range(7)]


def eight(b, n):
    """n bytes out of their form in the tables, bytes of seven bits with the highest bit set: first the low seven bits of every byte, then the highest bits, seven to a byte, the first one lowest"""
    out, top = bytearray(n), b[n:]
    for i in range(7):
        low = b[i:n:7].translate(LOW); out[i::7] = (int.from_bytes(low, 'little') | int.from_bytes(top[:len(low)].translate(HIGH[i]), 'little')).to_bytes(len(low), 'little')
    return bytes(out)


class Block:
    def __init__(self, raw):
        k = raw.index(b'\n'); h = json.loads(raw[:k]); self.n, self.p, self.columns, self.kinds, self.rounded, self.kept = h['n'], h['p'], h['o'], h['k'], h.get('r', {}), h.get('e', {}); size = self.n * (WHOLE * 16 + self.p * PLACES)
        if len(raw) - k - 1 != size + (size + 6) // 7: sys.exit('a block of the wrong size')
        self.raw = eight(raw[k + 1:], size)

    def certificate(self, i):
        """(kind, shift, steps, whole numbers, differences, numbers kept)"""
        n, raw, first = self.n, self.raw, self.n * WHOLE * 16; i = self.columns[i]; w = raw[i:first:n]; z = [0] * PLACES
        for q in range(self.p - 1, -1, -1): z = [a << 8 | b for a, b in zip(z, raw[first + q * n * PLACES + i:first + (q + 1) * n * PLACES:n])]
        shift, steps = self.rounded.get(str(i), (44, 1))
        return self.kinds[i], shift, steps, [int.from_bytes(w[16 * j:16 * j + 16], 'little', signed=True) for j in range(WHOLE)], [-((a + 1) >> 1) if a & 1 else a >> 1 for a in z], self.kept.get(str(i), [])


def compiled(folder):
    """fit_numbers.cpp compiled into the folder, the matrices unpacked beside it"""
    cc = next((c for c in (os.environ.get('CXX'), 'g++', 'c++', 'clang++') if c and shutil.which(c)), None)
    if not cc: sys.exit('a C++ compiler is needed: g++ or clang++, or its name in CXX')
    exe = os.path.join(folder, 'fit_numbers'); call = [cc, '-O3', '-std=c++17', '-ffp-contract=off', '-o', exe, os.path.join(HERE, 'fit_numbers.cpp')]
    if subprocess.run(call + ['-march=native'], capture_output=True).returncode:                         # only the speed depends on it
        r = subprocess.run(call, capture_output=True, text=True)
        if r.returncode: sys.exit('the C++ program was not compiled:\n' + r.stderr[-2000:])
    for k in 'abc':
        with lzma.open(os.path.join(DATA, 'matrix_%s.txt.xz' % k)) as f, open(os.path.join(folder, k), 'wb') as g: shutil.copyfileobj(f, g)


class Fit:
    """one running fit_numbers for each kind of matrix"""
    def __init__(self, folder): self.folder, self.run = folder, {}

    def ask(self, kind, steps, box, root):
        if kind not in self.run: self.run[kind] = subprocess.Popen([os.path.join(self.folder, 'fit_numbers'), os.path.join(DATA, 'equations.txt'), os.path.join(self.folder, kind)], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
        p = self.run[kind]; p.stdin.write(' '.join(['ChPFe@%d' % steps if steps != 4 else 'ChPFe'] + [float(v).hex() for v in box + root]) + '\n'); p.stdin.flush(); line = p.stdout.readline()
        if line.startswith('BAD') or not line: sys.exit('fit_numbers: ' + line.strip())
        return [int(v) for v in line.split()]


def fields(v):
    """whole numbers as fields of 96 bits of one number, lowest first; a field is 2 |v|, plus 1 for a negative v"""
    return int.from_bytes(b''.join((2 * abs(x) + (x < 0)).to_bytes(12, 'little') for x in v), 'little')


def numbers(certificate, fit):
    """-> box (three middles, three half widths), radN, rinN, 14 packed centres, 98 packed entries of the inverse"""
    kind, shift, steps, w, d, kept = certificate; box, root = w[:6], w[6:6 + 2 * N]; v = fit.ask(kind, steps, [a * 2.0 ** -64 for a in box], [a * 2.0 ** (shift - 64) for a in root])
    v = [a + (b << max(abs(a).bit_length() - 53, 0)) for a, b in zip(v, d)]
    for j, x in kept: v[j] = int(x)
    k = 2 * N * CENTRE; return box, w[6 + 2 * N:6 + 4 * N], w[6 + 4 * N:], [fields(v[i:i + CENTRE]) for i in range(0, k, CENTRE)], [fields(v[i:i + INVERSE]) for i in range(k, PLACES, INVERSE)]


def number(x): return 'nat_lit 0x%x' % x if x > 1 << 60 else str(x)
def pair(a, b): return '[(%s, %s)]' % (number(a), number(b))


def certificate_file(base, certificates):
    """L: the text with all certificates of one class of solutions over one box"""
    name = 'NPAMMF3F.L' + base; box_name, number_ = base.rsplit('_', 1); n = len(certificates); D = 'noncomputable def '; P = 'List (List (Nat × Nat))'
    out = ['import PKL.CertF\nimport NPAMMF3F.ChPFe\nimport NPAMMF3F.ChPFeJ\n\nset_option autoImplicit false\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n\n/-! # %s: light whole-box certificates (pkl_emit_v2.py)' % name
           + ''.join('\n* C%d: cert_%s_PFe_%s_p%dof%d.json' % (i, box_name, number_, i, n) for i in range(n)) + ' -/\n\nnamespace %s\nopen MixTM5 MixTMKitsW192\n' % name]
    for i, (box, rad, rin, cen, inv) in enumerate(certificates):
        out.append('namespace C%d\n' % i + D + 'radN : List Nat := [%s]\n' % ', '.join(map(number, rad)) + D + 'rinN : List Nat := [%s]\n' % ', '.join(map(number, rin))
                   + D + 'pcs : List (List ((Nat × Nat × Nat) × Int)) := [%s]\n' % ', '.join('[((0, 0, 0), (%d)), ((%d, %d, %d), (%d))]' % (box[a], a == 0, a == 1, a == 2, box[3 + a]) for a in range(3))
                   + D + 'parSt : %s := [[], [], [], [], [], [], []]\n' % P + D + 'lamSt : %s := []\n' % P + D + 'cenSt : %s := [%s]\n' % (P, ',\n  '.join(pair(cen[2 * a], cen[2 * a + 1]) for a in range(N)))
                   + D + 'ySt : List (%s) := [%s]\n' % (P, ',\n  '.join('[' + ', '.join(pair(inv[2 * (N * a + b)], inv[2 * (N * a + b) + 1]) for b in range(N)) + ']' for a in range(N)))
                   + 'theorem ok : PKL.Fast.certOKF K8 K6 10 6 96 (monos 6) (monos 3) pcs parSt lamSt cenSt ySt radN rinN 7 NPAMMF3F.ChPFe.body NPAMMF3F.ChPFe.outB NPAMMF3F.ChPFeJ.prog2 NPAMMF3F.ChPFeJ.out2 = true := by decide +kernel\nend C%d\n' % i)
    return '\n'.join(out + ['end %s\n' % name])
