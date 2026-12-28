"""cells.py MODULE OUT           the Lean text of one module, written to OUT/<its path>.lean
cells.py all OUT [LANES]      the texts of all modules
cells.py part NAME OUT        the texts of one part of the tables (used by 'all')

Each module holds some ten boxes.  The frame of its text (imports, boxes, theorems) comes from data/<part>.text.zst.  In it stand
%C for the centre polynomials and %Y for the inverse, computed by tube.py from the box (the list pcs in the frame) and the
approximate zero in data/<part>.start.zst, and %R, %S for the outer and the inner radii from data/<part>.radii.zst.  For boxes whose
approximate zero is not kept to the last digit data/<part>.change.zst has the differences in the last places (number of the box in
the part, differences).  The modules of the charts stand as texts in the parts whose name begins with t.
data/files.tsv.zst has one line a module: name, part, number of its first box in the part, number of its boxes, the boxes
(counted from 0) for which the later rule of tube.at_nodes holds ("-" = none), and the first 16 digits of the SHA-256 of the
published text.  The name of a part says the kind of last digits (a, b or c, see tube.py), the chart (charts.py) and a number.
Every text is held against its sum; if it came out otherwise, it is written all the same, the program says so and ends with code 3.

Needed: Python 3.8 or later (no packages), a C compiler, zstd."""
import hashlib, os, re, subprocess, sys
from array import array

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(os.path.dirname(HERE), 'data')
sys.path.insert(0, HERE)


def table(name):
    return subprocess.run(['zstd', '-dcq', os.path.join(DATA, name)], stdout=subprocess.PIPE, check=True).stdout


def column(b, t, k):
    """k numbers a box; in the table the first number of all boxes comes first, and the lowest byte of all numbers before the next one"""
    b = bytes.fromhex(b.decode())
    n, o = len(b) // 8, bytearray(len(b))
    for i in range(8): o[i::8] = b[i * n:(i + 1) * n]
    v = array(t, bytes(o))
    if sys.byteorder == 'big': v.byteswap()
    return [v[i::n // k].tolist() for i in range(n // k)]


def load(part):
    """frames, start values and radii of a part.  Of the radii the second half (imaginary parts) is stored as difference to the first"""
    text = table(part + '.text.zst').decode()
    if part[0] == 't': return text, [], [], {}
    global tube
    import charts, tube
    n = charts.UNKNOWNS
    tube.setup(part[0], charts.CHART[part.split('-')[1]], n, table('fit.txt.zst').decode())
    whole = lambda q: q[:n] + [(u + v) % 2 ** 64 for u, v in zip(q[:n], q[n:])]
    change = {}
    if os.path.exists(os.path.join(DATA, part + '.change.zst')): change = {int(i): s for i, s in (l.split('\t') for l in table(part + '.change.zst').decode().split('\n') if l)}
    return text, column(table(part + '.start.zst'), 'd', 2 * n), [(whole(q[:2 * n]), whole(q[2 * n:])) for q in column(table(part + '.radii.zst'), 'Q', 4 * n)], change


def long(v):
    return 'nat_lit 0x%x' % v if v >= 10 ** 18 else '%d' % v


def box(text):
    """centre and half widths of the last list pcs in a piece of the frame"""
    p, h = [], []
    for row in text[text.rindex('def pcs'):].split('],')[:3]:
        q = {k: float(int(s + v, 0)) / 2 ** 64 for k, s, v in re.findall(r'\(\((\d, \d, \d)\), \((-?)(?:nat_lit )?(0x[0-9a-f]+|\d+)\)\)', row)}
        p.append(q.pop('0, 0, 0', 0.))
        h.append(sum(q.values()))
    return p, h


def fill(frame, x, r, later, change):
    """x, r: the rows of start values and radii of the boxes of this module; later: its boxes with the later rule; change: a list with
    the differences of each box, or None"""
    out, i = [], 0
    for s in re.split('(%[CYRScyrs])', frame):
        number = str if s[1:].islower() else long            # files of the first form have all numbers in decimal digits
        if s in ('%R', '%S', '%r', '%s'): s = ', '.join(map(number, r[i][s in ('%S', '%s')]))
        elif s in ('%C', '%c'):
            C, Y = tube.numbers(*box(out[-1]), x[i], str(i) not in later, change[i])
            i += 1
            s = ',\n  '.join('[(%s, %s)]' % (number(a), number(b)) for a, b in C)
        elif s in ('%Y', '%y'): s = ',\n  '.join('[' + ', '.join('[(%s, %s)]' % (number(a), number(b)) for a, b in q) + ']' for q in Y)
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
        text, x, r, d = load(a[1])
        line = {f[0]: f for f in files if f[1] == a[1]}
        good = True
        for q in text.split('%M ')[1:]:
            module, frame = q.split('\n', 1)
            n, k = int(line[module][2]), int(line[module][3])
            good &= write(module, fill(frame, x[n:n + k], r[n:n + k], line[module][4].split(','), [d.get(i) for i in range(n, n + k)]), a[2], line[module][5])
        return 0 if good else 3
    if a[0] == 'all':
        from concurrent.futures import ThreadPoolExecutor
        import tube
        os.environ['TUBE_LIB'] = tube.compiled()
        run = lambda p: subprocess.run([sys.executable, '-I', '-B', os.path.abspath(__file__), 'part', p, a[1]]).returncode
        with ThreadPoolExecutor(int(a[2]) if len(a) > 2 else 1) as e: return max(e.map(run, sorted({f[1] for f in files})))
    for module, part, first, count, later, digits in files:
        if module == a[0]:
            text, x, r, d = load(part)
            n, k = int(first), int(count)
            frame = re.search('%M ' + re.escape(module) + '\n([^%]*(?:%[CYRScyrs][^%]*)*)', text).group(1)
            return 0 if write(module, fill(frame, x[n:n + k], r[n:n + k], later.split(','), [d.get(i) for i in range(n, n + k)]), a[1], digits) else 3
    sys.exit('not one of these modules: ' + a[0])


if __name__ == '__main__':
    if len(sys.argv) < 3: sys.exit(__doc__)
    sys.exit(main(sys.argv[1:]))
