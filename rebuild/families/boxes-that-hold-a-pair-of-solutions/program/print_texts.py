#!/usr/bin/env python3
"""print_texts.py: writes the Lean texts of the package PZPB out of the tables in ../data.  Needs Python 3.9 or newer (no further packages) and a C++ compiler.

  python3 print_texts.py MODULE OUT        one module, at OUT/PZPB/<name>.lean
  python3 print_texts.py all OUT [LANES]   all modules, LANES processes side by side
  python3 print_texts.py names             the names of all modules, with the SHA-256 of their texts

THE BOX TEXTS.  A box text is a certificate for one box of three real parameters: around a centre there is exactly one solution of a system of 20 equations with 20 unknowns.  It consists of one pattern
(data/pattern.txt, the same for all of them) and of these numbers, all of them whole numbers in the unit 2^-64:
  radii     40 radii (real and imaginary part of every unknown)
  box       three polynomials: the three parameters over the cube [-1, 1]^3
  centre    20 polynomials of degree 8 in three variables, 165 complex coefficients each
  inverse   20 x 20 polynomials of degree 3, 20 complex coefficients each: an approximate inverse of the Jacobian matrix
The coefficients of one polynomial stand in the text as two long numbers (real parts, imaginary parts) with one field of 96 binary digits for each coefficient, the lowest first: 2 |v|, plus 1 for a negative v.

HOW THE 22,600 COEFFICIENTS OF A TEXT ARE KEPT.  They were found by a search in double precision.  The program coefficients.cpp computes them once more from the box and the root (the constant terms of the
20 centre polynomials), with nothing but additions, subtractions, multiplications and divisions in a fixed order, so that every machine gets the same doubles.  They differ from the coefficients of the text in the
last places only (another order of the operations, other rounding errors); these differences are what the tables hold.  They matter: the text has to come out byte for byte.
A book (data/books, packed with xz) holds about 100 texts:
  head             one line, JSON: n = names, c = numbers of the system, r = radii, b = boxes, x = roots, k = which matrices of the fit (data/fit_a.xz, fit_b.xz, fit_c.xz: three kinds of processors), z = lengths of the last parts
  lengths          for every place of the 22,600 coefficients (centre first, then inverse) one byte for every text of the book: 128 + the number of binary digits of the difference in units of the last place
  digits           for every text one string of binary digits, seven in a byte (its highest digit is always 1): for every difference that is not 0 its sign and its digits behind the leading 1
THE OTHER TEXTS (data/others) stand as they are, some hundred in one xz file."""
import hashlib, json, lzma, os, struct, subprocess, sys, tempfile
if hasattr(sys, 'set_int_max_str_digits'):        # newer Pythons refuse long decimal numbers otherwise
    sys.set_int_max_str_digits(0)
HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(os.path.dirname(HERE), 'data')
N, NC, NY = 20, 165, 20             # unknowns, coefficients of a centre polynomial, coefficients of an entry of the inverse
PLACES = 2 * N * NC + 2 * N * N * NY
ONE = 2.0 ** 64
RUN = {}


def program():
    """the compiled program coefficients; it is compiled once, beside its source or, if that place cannot be written, in a new folder"""
    e = os.environ.get('COEFFICIENTS') or HERE + '/coefficients'
    if not os.path.exists(e):
        if not os.access(HERE, os.W_OK):
            e = tempfile.mkdtemp() + '/coefficients'
        t = '%s.%d' % (e, os.getpid())
        try:
            subprocess.run([os.environ.get('CXX', 'c++'), '-O3', '-std=c++17', '-ffp-contract=off', '-o', t, HERE + '/coefficients.cpp'], check=True)
        except FileNotFoundError:
            raise SystemExit('a C++ compiler is needed: c++, or the one named in CXX')
        os.replace(t, e)
        os.environ['COEFFICIENTS'] = e
    return e


def computed(kind, system, box, root):
    """the 22,600 doubles that the program gives for a box and a root"""
    if (os.getpid(), kind) not in RUN:
        p = RUN[os.getpid(), kind] = subprocess.Popen([program(), DATA + '/systems.txt'], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
        p.stdin.write(bytes.fromhex(lzma.open('%s/fit_%s.xz' % (DATA, kind), 'rt').read()))        # hexadecimal digits of the doubles, lowest byte first
    p = RUN[os.getpid(), kind]
    r = struct.pack('<i', system)
    for b in box:
        r += struct.pack('<i', len(b)) + b''.join(struct.pack('<iiid', a, c, d, v / ONE) for a, c, d, v in sorted(b, key=lambda t: (t[1] + t[2], t[0])))
    p.stdin.write(r + struct.pack('<%dd' % (2 * N), *(v / ONE for v in root)))
    p.stdin.flush()
    a = p.stdout.read(8 * PLACES)
    if len(a) != 8 * PLACES:
        raise SystemExit('the program coefficients gave no answer')
    return struct.unpack('<%dd' % PLACES, a)


def join(v):
    """whole numbers as fields of 96 binary digits of one number"""
    return int.from_bytes(b''.join((2 * abs(x) + (x < 0)).to_bytes(12, 'little') for x in v), 'little')


def pairs(v, n):
    """the pair (real parts, imaginary parts) of one polynomial with n coefficients, as Lean writes a list with one pair"""
    return '[(%d, %d)]' % (join(v[:n]), join(v[n:2 * n]))


SEVEN = {i: bin(i)[3:] for i in range(128, 256)}


class Book:
    def __init__(s, path):
        s.b = lzma.open(path).read()
        a = s.b.index(b'\n') + 1
        s.head = json.loads(s.b[:a])
        s.count = len(s.head['n'])
        s.lengths = s.b[a:a + s.count * PLACES]
        s.start = a + s.count * PLACES

    def numbers(s, k):
        """the 22,600 coefficients of the k-th text"""
        h = s.head
        a = s.start + sum(h['z'][:k])
        d = ''.join(map(SEVEN.__getitem__, s.b[a:a + h['z'][k]]))
        v, i = [], 0
        for c, y in zip(s.lengths[k::s.count], computed(h['k'][k], h['c'][k], h['b'][k], h['x'][k])):
            w = round(y * ONE)
            if c > 128:
                c -= 128
                x = int('1' + d[i + 1:i + c], 2) << max(0, abs(w).bit_length() - 53)
                w = w - x if d[i] == '1' else w + x
                i += c
            v.append(w)
        for j, w in enumerate(h['x'][k]):
            v[NC * j] = w
        return v

    def text(s, k, pattern):
        h, v = s.head, s.numbers(k)
        o = 2 * N * NC
        centre = ',\n  '.join(pairs(v[2 * NC * j:2 * NC * (j + 1)], NC) for j in range(N))
        inverse = ',\n  '.join('[' + ', '.join(pairs(v[o + 2 * NY * (N * i + j):o + 2 * NY * (N * i + j + 1)], NY) for j in range(N)) + ']' for i in range(N))
        r = h['r'][k]
        box = ',\n  '.join('[' + ', '.join('((%d, %d, %d), (%d))' % tuple(t) for t in p) + ']' for p in h['b'][k])
        t = pattern
        for w, x in (('<<NAME>>', h['n'][k]), ('<<CHART>>', 'ChartR20J%d' % h['c'][k]), ('<<RADII>>', ', '.join(map(str, r if len(r) == 2 * N else r + r))), ('<<BOX>>', box), ('<<CENTRE>>', centre), ('<<INVERSE>>', inverse)):
            t = t.replace(w, x)
        return t


def index():
    """name -> (file, place, SHA-256); place = number in a book, or offset and length in a file of others"""
    d = {}
    for l in lzma.open(DATA + '/index.tsv.xz', 'rt'):
        n, f, p, h = l.rstrip('\n').split('\t')
        d[n] = (f, p, h)
    return d


def write(out, name, text, sha):
    b = text.encode()
    if hashlib.sha256(b).hexdigest() != sha:
        raise SystemExit('PZPB.%s: this text does not have its published sum, nothing is written (was coefficients.cpp compiled with -ffp-contract=off?)' % name)
    os.makedirs(out + '/PZPB', exist_ok=True)
    with open('%s/PZPB/%s.lean' % (out, name), 'wb') as f:
        f.write(b)


def part(job):
    """all wanted texts of one file"""
    out, f, L = job
    if f.startswith('books/'):
        pattern = open(DATA + '/pattern.txt', encoding='utf-8').read()
        B = Book(DATA + '/' + f)
        for n, p, h in L:
            write(out, n, B.text(int(p), pattern), h)
    else:
        b = lzma.open(DATA + '/' + f).read()
        for n, p, h in L:
            a, z = map(int, p.split('+'))
            write(out, n, b[a:a + z].decode(), h)
    return len(L)


def main():
    if len(sys.argv) < 2 or sys.argv[1] in ('-h', '--help'):
        raise SystemExit(__doc__)
    I = index()
    if sys.argv[1] == 'names':
        for n in I:
            print('PZPB.%s\t%s' % (n, I[n][2]))
        return
    want, out, lanes = sys.argv[1], sys.argv[2], int(sys.argv[3]) if len(sys.argv) > 3 else 1
    names = list(I) if want == 'all' else [want.replace('/', '.').removeprefix('PZPB.')]
    if names[0] not in I:
        raise SystemExit('no module ' + want + ' in these tables')
    J = {}
    for n in names:
        f, p, h = I[n]
        J.setdefault(f, []).append((n, p, h))
    J = [(out, f, L) for f, L in J.items()]
    if any(f.startswith('books/') for _, f, _ in J):
        program()
    if lanes > 1:
        import multiprocessing as mp
        with mp.Pool(lanes) as pool:
            k = sum(pool.imap_unordered(part, J, chunksize=1))
    else:
        k = sum(map(part, J))
    print('texts written: %d, every one with its SHA-256' % k)


if __name__ == '__main__':
    main()
