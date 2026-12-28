"""boxes.py: the boxes of the files C143FoldHCZ.., HP.., HC12X.., HR45.. and the texts of these files.

A band is a family of boxes along one curve.  data/bands/<band>.xz holds, line by line:
  1 - 5   its cells: the sizes l2, l3 (half widths 2^l2, 2^l3 in units of 2^-60), the places i2, i3 (middle = place times half width; each as the difference to the cell before), and
          the start pair of each cell, a line of data/seeds.xz
  6 ..    its files: the end of the name, 0 or 1 (the form of the last digits, see fold.c), and the boxes: the step from the last cell to this one, then a point and one digit for
          each halving: 0, 1, 2, 3 = lower or upper half in m2 (0, 1 against 2, 3) and in m3 (0, 2 against 1, 3)
data/radii/<band>.xz holds the twelve radii of every box, in the order of the files: for each radius the first bytes of all boxes, then the second ones, .. (eight); every byte is changed by
the first byte of the file (exclusive or), so that no run of bytes looks like a word by chance."""
import ctypes, lzma, os, struct
from array import array

DATA = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'data')
NS = 'Smale6AllMasses.C143NonReal.'
TOP = 'C143FoldH'
LIB, SEEDS, BANDS = None, None, {}
OTHER = (0, 1, 3, 4, 5)                      # the numbers of V that are unknown; V2 = 1


def start(library):
    global LIB
    LIB = ctypes.CDLL(library); D = ctypes.POINTER(ctypes.c_double); d = ctypes.c_double; I = ctypes.POINTER(ctypes.c_int64)
    LIB.numbers.argtypes = [D, d, d, d, d, ctypes.c_int, D]
    LIB.certificate.argtypes = [ctypes.c_int64, ctypes.c_int64, D, I, ctypes.c_char_p]
    LIB.inside.argtypes = [D, I, D, D, d, d]; LIB.inside.restype = d


def read(*path):
    with lzma.open(os.path.join(DATA, *path)) as f: return f.read()


def planes(b, width, n):
    """n whole numbers of `width` bytes, the first bytes of all of them, then the second ones, .."""
    r = bytearray(8 * n)
    for k in range(width): r[k::8] = b[k * n:(k + 1) * n]
    return r


def seeds():
    """the start pairs: m2, m3 and the twelve numbers of a pair of solutions there"""
    global SEEDS
    if SEEDS is None:
        b = read('seeds.xz'); n = len(b) // 112; SEEDS = [array('d') for _ in range(14)]
        for k in range(14): SEEDS[k].frombytes(bytes(planes(b[8 * n * k:8 * n * (k + 1)], 8, n)))
    return SEEDS


class Box:
    __slots__ = ('m2', 'h2', 'm3', 'h3', 'c', 'r', 'R')


class Band:
    def __init__(self, name):
        L = read('bands', name + '.xz').decode('ascii').split('\n')[:-1]; col = [list(map(int, l.split())) for l in L[:5]]
        for k in (2, 3):
            s = 0
            for i, x in enumerate(col[k]): s += x; col[k][i] = s
        self.cells = list(zip(*col)); self.files = {}; n = 0
        for l in L[5:]:
            f, form, *w = l.split(); c = 0; B = []
            for x in w:
                a, _, p = x.partition('.'); c += int(a or 0); B.append((c, p))
            self.files[f] = int(form), n, B; n += len(B)
        self.count = n; self.radii = None

    def radius(self, i):
        if self.radii is None: b = read('radii', self.name + '.xz'); b = b[1:].translate(bytes(x ^ b[0] for x in range(256))); n = self.count; self.radii = [struct.unpack('<%dq' % n, planes(b[8 * n * k:8 * n * (k + 1)], 8, n)) for k in range(12)]
        r = [int(c[i]) for c in self.radii]; return r[:9] + [1] + r[9:]

    def box(self, f, k):
        """the box number k of the file f: 78 coefficients, 13 radii, 144 numbers of the inverse matrix, in units of 2^-60"""
        form, first, B = self.files[f]; c, path = B[k]; l2, l3, i2, i3, s = self.cells[c]; b = Box(); b.h2, b.h3 = 1 << l2, 1 << l3; b.m2, b.m3 = i2 * b.h2, i3 * b.h3
        for q in map(int, path): b.h2 >>= 1; b.h3 >>= 1; b.m2 += (2 * (q >> 1) - 1) * b.h2; b.m3 += (2 * (q & 1) - 1) * b.h3
        S = seeds(); out = (ctypes.c_double * 222)()
        if LIB.numbers((ctypes.c_double * 14)(*[x[s] for x in S]), b.m2 / 2 ** 60, b.m3 / 2 ** 60, b.h2 / 2 ** 60, b.h3 / 2 ** 60, form, out): raise ValueError('no pair of solutions')
        b.c = out[:78]; b.R = out[78:]; b.r = self.radius(first + k); return b


class Given:
    """the ten files whose start pairs are not known: their numbers are stored"""
    def __init__(self):
        self.files = {}
        for l in read('given.xz').decode('ascii').split('\n')[:-1]: f, *v = l.split(); self.files.setdefault(f, []).append(list(map(int, v)))

    def box(self, f, k): v = self.files[f][k]; b = Box(); b.m2, b.h2, b.m3, b.h3 = v[:4]; b.c = v[4:82]; b.r = v[82:95]; b.R = v[95:]; return b


def split(module):
    """C143FoldHCZ2E1L0b0000M0 -> band CZ2E1, file L0b0000M0"""
    s = module[len(TOP):]; i = s.index('L', 3); return s[:i], s[i:]


def band(name):
    if name not in BANDS:
        if name in ('C12XB', 'R45BB'): g = Given(); B = Band.__new__(Band); B.box = lambda f, k: g.box(name + f, k); B.files = {f[len(name):]: (0, 0, L) for f, L in g.files.items() if f.startswith(name)}
        else: B = Band(name); B.name = name
        BANDS[name] = B
    return BANDS[name]


def member(module, k): b, f = split(module); return band(b).box(f, k)


def lit(n): return '%d' % n if n >= 0 else '(%d)' % n
def ci(x): return '(CInt.mk %s 0)' % lit(int(x))
def v6(v): return '(Vec6CInt.mk %s)' % ' '.join(map(ci, v))


def one(b):
    r = b.r
    return '\n'.join(['  FoldBoxCert7.mk %d %d %d %d (FoldPairCert.mk 7 2' % (b.m2, b.h2, b.m3, b.h3)] + ['    ' + v6(b.c[6 * k:6 * k + 6]) for k in range(13)]
                     + ['    (Vec6Int.mk %s)' % ' '.join(map(lit, r[:6])), '    %d' % r[6], '    (Vec6Int.mk %s)' % ' '.join(map(lit, r[7:])),
                        '    [[' + '],\n    ['.join(', '.join(map(ci, b.R[12 * i:12 * i + 12])) for i in range(12)) + ']]', '    1)'])


def text(module):
    n, f = split(module); B = band(n); m = len(B.files[f][2]); fold = n[3:] if n[:2] == 'CZ' else n[2:] if n[0] == 'P' else 'B'
    L = ['import C143FoldHPackDef7V1', '', 'set_option Elab.async false', '', '/-', '%s: %d chart-7 fold boxes of fold %s; packed:' % (module, m, fold.lstrip('S') if n[:4] == 'CZ1S' else fold),
         'one data list D, one decide +kernel theorem c_k per box, summary all_ok : D.all checkFoldBox7 = true.', 'Soundness (Four over the cut box, seam forms): C143FoldHPackSound7V2.four_of_mem / zwit_of_mem / absorb_of_mem.', '-/', '',
         'namespace ' + NS + module, ''] + ['open ' + NS + x for x in ('FastCheckV2', 'TM2CheckV1', 'FoldPairCheckC7cV1', 'FoldHPack7')] + ['', 'noncomputable def D : List FoldBoxCert7 := [', ',\n'.join(one(B.box(f, k)) for k in range(m)), '  ]', '']
    for i in range(m): L += ['theorem c_%d : checkFoldBox7 (D.getD %d dfltBox) = true := by decide +kernel' % (i, i), '']
    L += ['theorem len_D : D.length = %d := rfl' % m, '', 'theorem all_ok : D.all checkFoldBox7 = true :=', '  all_of_getD (fun k hk => by', '    rw [len_D] at hk', '    match k, hk with']
    L += ['    | %d, _ => exact c_%d' % (i, i) for i in range(m)] + ['    | k + %d, h => exact absurd h (by omega))' % m, '', 'end ' + NS + module]
    return '\n'.join(L) + '\n'


def certificate(B, x, y):
    """the pair of solutions at the point (x, y) of the boxes B, as a certificate, and for each box how well it lies inside of its tube (more than 0: inside)"""
    b = B[0]; s = (x - b.m2) / b.h2; t = (y - b.m3) / b.h3; q = (1, s, t, s * s, s * t, t * t)
    z = [sum(b.c[6 * m + i] * q[m] for m in range(6)) for i in range(6)] + [sum(b.c[36 + m] * q[m] for m in range(6))] + [sum(b.c[42 + 6 * m + i] * q[m] for m in range(6)) for i in OTHER]
    z = (ctypes.c_double * 12)(*[v / 2.0 ** 60 for v in z]); rad = (ctypes.c_int64 * 12)(); buf = ctypes.create_string_buffer(20000)
    if LIB.certificate(x, y, z, rad, buf): raise ValueError('no pair of solutions at the point')
    return buf.value.decode('ascii'), [LIB.inside(z, rad, (ctypes.c_double * 78)(*a.c), (ctypes.c_double * 13)(*a.r), (x - a.m2) / a.h2, (y - a.m3) / a.h3) for a in B]
