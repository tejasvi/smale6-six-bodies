#!/usr/bin/env python3
"""write.py MODULE [MODULE ..] OUT       writes the Lean texts of these modules to OUT/<their path>.lean
write.py all OUT [LANES]              writes all of them; OUT = - writes nothing and compares each with data/sums.tsv.xz (with the environment variable SUMS_OUT a file with module and SHA-256 of
                                      every text as it was written)
The program pieces has to be there: environment variable PIECES, or in ../build (make.sh compiles it).

data/texts.xz: the texts, each with a line "module TAB length" in front, and with signs in place of the long numbers: byte 1, a letter, a place, byte 2.  Letter d = the number of a piece in decimal digits,
h = in hexadecimal digits, v = the piece as a Lean expression (box, centre polynomials, scales, two radii).  Place: + = the piece after the one of the sign before, = = the same, else its number.
data/pieces.txt.xz: the pieces in this order.  A line "S CHART FLOOR s0 hs" begins a new chart or slab; then one line a piece:
  tr ti rt  DEGREES  r rs q  WAY FORM start         disc: centre and radius, m^e = m 2^e in the unit 2^-60; degrees of centre, inverse and the two checks; radius r as fraction, rs in the unit 2^-64, factor q
                                                    in 2^-20; kind of the last step and form of the linear systems (head of pieces.cpp); start for the solution over the centre, twelve numbers
  = NUMBER                                          a piece that is kept as it is, in hexadecimal digits"""
import hashlib, lzma, math, multiprocessing, os, re, subprocess, sys
H = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
if hasattr(sys, 'set_int_max_str_digits'): sys.set_int_max_str_digits(0)
SIGN = re.compile(b'\x01([dhv])([0-9]+|[+=])\x02')
TABLE, RUN, DONE = [], None, {}


def table():
    """the requests for the program pieces, one a piece (or the number itself)"""
    whole = lambda s: int(s.split('^')[0]) << int(s.split('^')[1]) if '^' in s else int(s)
    chart = floor = slab = None
    for l in lzma.open(os.path.join(H, 'data', 'pieces.txt.xz'), 'rt'):
        f = l.split()
        if f[0] == 'S':
            chart, floor, slab = f[1], f[2], ' '.join(str(whole(v)) for v in f[3:5])
        elif f[0] == '=':
            TABLE.append(int(f[1], 16))
        else:
            r = f[4].split('/')
            rs, q = int(f[5]), int(f[6])
            a, b = math.gcd(rs, 1 << 64), math.gcd(q, 1 << 20)
            TABLE.append(' '.join([chart, f[7], f[8], slab, *(str(whole(v)) for v in f[:3]), *f[3].split(','), '0', *r, str(rs // a), str((1 << 64) // a), str(q // b), str((1 << 20) // b), floor, *f[9:]]))


def piece(i):
    """the whole number of piece i"""
    global RUN
    if i in DONE: return DONE[i]
    t = TABLE[i]
    if isinstance(t, int): return t
    if RUN is None:
        RUN = subprocess.Popen([os.environ.get('PIECES') or os.path.join(H, 'build', 'pieces'), os.path.join(H, 'data', 'rows.txt')], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
    RUN.stdin.write(t + '\n')
    RUN.stdin.flush()
    a = RUN.stdout.readline().strip()
    if a in ('', '-'): raise RuntimeError('no number for piece %d' % i)
    return int(a, 16)


def view(n):
    """the piece as a Lean expression"""
    p = 0

    def field():
        nonlocal n
        l = n & 127
        z = n >> 7 & (1 << l) - 1
        n >>= 7 + l
        return z >> 1 if z % 2 == 0 else -(z >> 1) - 1
    h = [field() for _ in range(70)]
    C = [[[(field(), field()) for _ in range(field())] for _ in range(field())] for _ in range(6)]
    c = ', '.join('[' + ', '.join('[' + ', '.join('(%d, %d)' % v for v in r) + ']' for r in p) + ']' for p in C)
    return '⟨(%d, 0), %d, (%d, %d), %d, [%s], [%s], (%d / %d : ℚ), (%d / %d : ℚ)⟩' % (h[3], h[4], h[5], h[6], h[7], c, ', '.join(map(str, h[8:14])), *h[14:18])


def fill(text):
    """the text with its numbers"""
    last, mine = -1, {}

    def one(m):
        nonlocal last
        k = m.group(2)
        last = last + 1 if k == b'+' else last if k == b'=' else int(k)
        if last not in mine: mine[last] = piece(last)
        n = mine[last]
        return (view(n) if m.group(1) == b'v' else hex(n) if m.group(1) == b'h' else str(n)).encode()
    return SIGN.sub(one, text)


def texts(want=None):
    with lzma.open(os.path.join(H, 'data', 'texts.xz')) as f:
        for l in f:
            m, n = l.decode().split('\t')
            t = f.read(int(n))
            if want is None or m in want: yield m, t


def job(a):
    m, t, out = a
    b = fill(t)
    if out:
        p = os.path.join(out, *m.split('.')) + '.lean'
        os.makedirs(os.path.dirname(p), exist_ok=True)
        q = '%s.part%d' % (p, os.getpid())
        with open(q, 'wb') as f: f.write(b)
        os.replace(q, p)
    return m, hashlib.sha256(b).hexdigest()


def number(i): return i, piece(i)


def main():
    a = sys.argv[1:]
    if len(a) < 2: sys.exit(__doc__)
    sums = dict(l.split('\t') for l in lzma.open(os.path.join(H, 'data', 'sums.tsv.xz'), 'rt').read().split('\n') if l)
    table()
    if a[0] == 'all':
        out = None if a[1] == '-' else a[1]
        lanes = int(a[2]) if len(a) > 2 else os.cpu_count()
        with multiprocessing.Pool(lanes) as p: DONE.update(p.imap_unordered(number, range(len(TABLE)), 8))         # every piece once; the texts show them several times
        with multiprocessing.Pool(lanes) as p: got = list(p.imap_unordered(job, ((m, t, out) for m, t in texts()), 1))
    else:
        want = set(a[:-1])
        for m in want:
            if m not in sums: sys.exit('no such module: ' + m)
        got = [job((m, t, a[-1])) for m, t in texts(want)]
    if 'SUMS_OUT' in os.environ:
        with open(os.environ['SUMS_OUT'], 'w') as f: f.write(''.join('%s\t%s\n' % x for x in sorted(got)))
    bad = [m for m, s in got if sums[m] != s]
    print('texts %d, with another sum than in the list %d' % (len(got), len(bad)), *bad[:10])
    if a[0] == 'all' and len(got) != len(sums): sys.exit('%d texts are missing' % (len(sums) - len(got)))
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
