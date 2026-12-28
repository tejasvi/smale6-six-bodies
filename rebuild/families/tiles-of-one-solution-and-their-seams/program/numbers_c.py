"""numbers.py: the C program tiles.c, compiled once and called from Python"""
import ctypes, hashlib, os, shutil, struct, subprocess, sys, tempfile
from settings import DATA

HERE = os.path.dirname(os.path.abspath(__file__))
SOURCES = ['tiles.c', 'fixed_linear.c', 'base.h', 'fit.h', 'rows_near.h', 'rows_far.h']
OPTIONS = ['-O2', '-ffp-contract=off', '-shared', '-fPIC']


def library():
    """the compiled program; it is kept in the folder for temporary files under the sum of its sources, or stands where TILES_LIBRARY says"""
    if os.environ.get('TILES_LIBRARY'):
        return os.environ['TILES_LIBRARY']
    h = hashlib.sha256()
    for name in SOURCES:
        with open(os.path.join(HERE, name), 'rb') as f:
            h.update(f.read())
    path = os.path.join(tempfile.gettempdir(), 'tiles_%s_%d.so' % (h.hexdigest()[:16], os.getuid()))
    if not os.path.exists(path):
        cc = os.environ.get('CC') or next((c for c in ('cc', 'gcc', 'clang') if shutil.which(c)), None)
        if not cc:
            sys.exit('a C compiler is needed (CC=... names it)')
        part = '%s.%d' % (path, os.getpid())            # several calls may do this at once: each builds its own, the last step is one rename
        subprocess.run([cc] + OPTIONS + ['-o', part] + [os.path.join(HERE, n) for n in SOURCES[:2]] + ['-lm'], check=True)
        os.replace(part, path)
    return path


D = ctypes.c_double
LIB = ctypes.CDLL(library())
for f, n in ((LIB.tile, 6), (LIB.seam, 9)):
    f.restype = ctypes.c_int
LIB.tile.argtypes = [ctypes.POINTER(D), ctypes.POINTER(D), ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.POINTER(D)]
LIB.seam.argtypes = [ctypes.POINTER(D), D, D, ctypes.c_int, D, D, ctypes.c_int, ctypes.c_int, ctypes.POINTER(D)]


def powers():
    """data/powers.tsv: the numbers s for which numpy's power of an array is not that of the C library, with AVX-512; the unit of the last place for s^8 and s^16"""
    S, W = [], []
    with open(os.path.join(DATA, 'powers.tsv')) as f:
        for line in f:
            s, a, b = line.split()
            S.append(struct.unpack('>d', bytes.fromhex(s))[0])
            W += [int(a), int(b)]
    s, w = (D * len(S))(*S), (ctypes.c_byte * len(W))(*W)
    LIB.odd_powers(s, w, len(S))
    return s, w                                         # the C program keeps only their places


KEEP = powers()
OUT72, OUT84 = D * 504, D * 84


def tile(box, centre, real, far, form):
    """the coefficients of the solution, 6 x 6 pairs, and those of the inverse, 6 x 6 x 6 pairs, in units of 2^-60; box = s0, s1, sigma0, sigma1, centre = 12 real numbers"""
    o = OUT72()
    if LIB.tile((D * 4)(*box), (D * 12)(*centre), real, far, form, o):
        raise RuntimeError('no solution')
    v = [int(x) for x in o]
    p = [(v[i], v[i + 1]) for i in range(0, 504, 2)]
    return [p[42 * k:42 * k + 6] for k in range(6)], [[p[42 * k + 6 + 6 * i:42 * k + 12 + 6 * i] for i in range(6)] for k in range(6)]


def as_known():
    """four tiles with known numbers (data/known.tsv): does this machine give their last digits"""
    with open(os.path.join(DATA, 'known.tsv')) as f:
        for line in f:
            far, form, *x, h = line.split()
            x = [float.fromhex(v) for v in x]
            if hashlib.sha256(repr(tile(x[:4], x[4:], False, int(far), int(form))).encode()).hexdigest()[:16] != h:
                sys.stderr.write('this processor or its C library gives other last digits than the published texts have\n')
                return False
    return True


def seam(coef, a, b, conj, s, g, far, form):
    """solution and inverse at the point (s, g), started from the polynomial of a tile at the point (a, b) of its box"""
    o = OUT84()
    if LIB.seam((D * 72)(*[x / 2 ** 60 for row in coef for z in row for x in z]), a, b, conj, s, g, far, form, o):
        raise RuntimeError('no solution at a seam')
    v = [int(x) for x in o]
    p = [(v[i], v[i + 1]) for i in range(0, 84, 2)]
    return p[:6], [p[6 + 6 * i:12 + 6 * i] for i in range(6)]
