"""cells.py MODULE OUT           the Lean text of one module, written to OUT/<its path>.lean
cells.py all OUT [LANES]      the texts of all modules
cells.py part NAME OUT        the texts of one part of the tables (used by 'all')

Each module holds one or more boxes.  The frame of its text (imports, boxes, end of the proof) comes from
data/<part>.text.zst; the two lists of numbers of each box are computed (tube.py) from the box and the approximate zero in
data/<part>.start.zst; the radii of the tubes come from data/<part>.radii.zst.  Modules without boxes (trees of cuts) are
kept as texts, in the parts whose name begins with t.  data/files.tsv.zst has one line a module: name, part, number of its
first box in the part, number of its boxes, the boxes (counted from 0) for which the older rule of tube.at_nodes holds
("-" = none), and the first 16 digits of the SHA-256 of the published text.  The name of a part says the kind of last digits
(a, b or c, see tube.py), the chart (charts.py) and a number.  Every text is held against its sum; if it came out otherwise, it is written all the same, the program says
so and ends with code 3.

Needed: Python 3.8 or later (no packages), a C compiler, zstd."""
import hashlib, os, re, subprocess, sys
from array import array
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(os.path.dirname(HERE), 'data')
sys.path.insert(0, HERE)


def table(name):
    return subprocess.run(['zstd', '-dcq', os.path.join(DATA, name)], stdout=subprocess.PIPE, check=True).stdout


def column(b, t):
    """20 numbers a box; in the table the first number of all boxes comes first, and the lowest byte of all numbers before the next one"""
    b = bytes.fromhex(b.decode())
    n, o = len(b) // 8, bytearray(len(b))
    for i in range(8): o[i::8] = b[i * n:(i + 1) * n]
    v = array(t, bytes(o))
    if sys.byteorder == 'big': v.byteswap()
    return [v[i::n // 20].tolist() for i in range(n // 20)]


def load(part):
    """frames, start values and radii of a part"""
    text = table(part + '.text.zst').decode()
    if part[0] == 't': return text, [], []
    global tube
    import charts, tube
    tube.setup(part[0], charts.CHART[part.split('-')[1]], table('fit.txt.zst').decode())
    return text, column(table(part + '.start.zst'), 'd'), [r[:10] + [(u + v) % 2 ** 64 for u, v in zip(r[:10], r[10:])] for r in column(table(part + '.radii.zst'), 'Q')]


def number(v):
    return 'nat_lit 0x%x' % v if v >= 10 ** 18 else '%d' % v


def fill(frame, x, r, two):
    """x, r: the rows of start values and radii of the boxes of this module; two: its boxes with the older rule"""
    out, i, unit = [], -1, 2 ** 64
    for s in re.split('(%[CYcyDRL])', frame):
        if s in ('%C', '%c'):
            i += 1
            w = [Fraction(v) for v in re.findall('centre (.*), half widths (.*) -/', out[-1])[-1] for v in v.split()]
            p, h = w[:3], w[3:]
            C, Y = tube.numbers([float(v) for v in p], [float(v) for v in h], x[i], str(i) in two)
        if s[:1] != '%':
            out.append(s)
            continue
        f = number if s in ('%C', '%Y') else str
        if s in ('%C', '%c'): s = ',\n  '.join('[(%s, %s)]' % (f(a), f(b)) for a, b in C)
        elif s in ('%Y', '%y'): s = ',\n  '.join('[' + ', '.join('[(%s, %s)]' % (f(a), f(b)) for a, b in q) + ']' for q in Y)
        elif s == '%D': s = ', '.join('fun b => [%s].getD b 0' % ', '.join('(%d)' % (v * unit) for v in q) for q in (p, h))
        elif s == '%R': s = ', '.join(str(v) for v in r[i])
        else: s = '⟨%s⟩' % ', '.join('(%s)' % ', '.join('%d' % ((a + t * b) * unit) for a, b in zip(p, h)) for t in (-1, 1))
        out.append(s)
    return ''.join(out)


def write(module, text, out, digits):
    """False when the text is not the published one"""
    f = os.path.join(out, *module.split('.')) + '.lean'
    os.makedirs(os.path.dirname(f), exist_ok=True)
    part = '%s.part%d' % (f, os.getpid())
    with open(part, 'wb') as g: g.write(text.encode())
    os.replace(part, f)
    if hashlib.sha256(text.encode()).hexdigest()[:16] == digits: return True
    print(module + ': other last digits than in the published text (README.md, "Same bytes")', file=sys.stderr)
    return False


def main(a):
    files = [l.split('\t') for l in table('files.tsv.zst').decode().split('\n') if l]
    if a[0] == 'part':
        text, x, r = load(a[1])
        line = {f[0]: f for f in files if f[1] == a[1]}
        good = True
        for q in text.split('%M ')[1:]:
            module, frame = q.split('\n', 1)
            n, k = int(line[module][2]), int(line[module][3])
            good &= write(module, fill(frame, x[n:n + k], r[n:n + k], line[module][4].split(',')), a[2], line[module][5])
        return 0 if good else 3
    if a[0] == 'all':
        from concurrent.futures import ThreadPoolExecutor
        import tube
        os.environ['TUBE_LIB'] = tube.compiled()
        run = lambda p: subprocess.run([sys.executable, '-I', '-B', os.path.abspath(__file__), 'part', p, a[1]]).returncode
        with ThreadPoolExecutor(int(a[2]) if len(a) > 2 else 1) as e: return max(e.map(run, sorted({f[1] for f in files})))
    for module, part, first, count, two, digits in files:
        if module == a[0]:
            text, x, r = load(part)
            n, k = int(first), int(count)
            frame = re.search('%M ' + re.escape(module) + '\n([^%]*(?:%[CYcyDRL][^%]*)*)', text).group(1)
            return 0 if write(module, fill(frame, x[n:n + k], r[n:n + k], two.split(',')), a[1], digits) else 3
    sys.exit('not one of these modules: ' + a[0])


if __name__ == '__main__':
    if len(sys.argv) < 3: sys.exit(__doc__)
    sys.exit(main(sys.argv[1:]))
