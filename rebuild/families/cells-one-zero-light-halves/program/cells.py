"""cells.py: writes the Lean text of a file  BA2RL.<list>L<number>  below OUT, from the tables data/cells/.
   python3 cells.py MODULE OUT                      one file
   python3 cells.py --list LIST OUT [K N]           all files of one list (part K of N)
   python3 cells.py --many NAMES OUT PROCESSES      all files named in the file NAMES, one a line
   python3 cells.py --sums SUMS K N [LIST]          part K of N of all files (or of one list), nothing written: SHA-256 against the table SUMS (module TAB sum); a line for each that differs"""
import hashlib, lzma, os, re, sys
import numpy as np
import kernel, light, chart_near, chart_far

HERE = os.path.dirname(os.path.abspath(__file__)); DATA = os.path.join(HERE, '..', 'data', 'cells'); CHARTS = os.path.join(HERE, '..', 'data', 'charts'); TEXTS = os.path.join(HERE, '..', 'data', 'texts'); PER = 500      # a table holds the files k * PER .. k * PER + PER - 1 of a list
CHART = {'E3P': chart_near, 'E3F': chart_far}; TWO64 = 2.0 ** 64; _kernel = {}


def files(table):
    """the files of one table: (number, kind, way, chart, cells); a cell = (number, orders, middle, half widths, start value, signs)"""
    e = None
    with lzma.open(table, 'rt') as f:
        for line in f:
            t = line.split()
            if t[0] == 'file':
                if e: yield e
                e = (int(t[1]), t[2], t[3], t[4], [])
            else: n = 24 if e[3] == 'E3P' else 22; e[4].append((int(t[0]), tuple(map(int, t[1].split(','))), t[2:5], t[5:8], t[8:8 + n], t[8 + n] if len(t) > 8 + n else ''))
    if e: yield e


def text(lst, e):
    no, kind, way, chart, cells = e; names = []; certs = []
    for n, (*orders, width), c, h, x, signs in cells:
        k = (chart, *orders, kind)
        if k not in _kernel: _kernel[k] = kernel.Kernel(CHART[chart], *orders, kind)
        x = np.array([float(v) for v in x]); r = _kernel[k].cell([int(v) / TWO64 for v in c], [int(v) / TWO64 for v in h], x[::2] + 1j * x[1::2], certout=True, wd=width, wide='w' in way, scaled=signs)
        if r['rc'] != 0: raise SystemExit('BA2RL.%sL%04d: the test of cell %d fails: %s' % (lst, no, n, r.get('why', 'radii')))
        names.append('%sC%05d' % (lst, n)); certs.append(r['cert'])
    return light.file_text(lst, no, chart, names, certs)


def write(module, s, out):
    p = os.path.join(out, *module.split('.')) + '.lean'; os.makedirs(os.path.dirname(p), exist_ok=True); q = '%s.%d.part' % (p, os.getpid())
    with open(q, 'w') as f: f.write(s)
    os.replace(q, p)


def tables(lst=None):
    return sorted(f for f in os.listdir(DATA) if f.endswith('.xz') and (lst is None or f.rsplit('.', 2)[0] == lst))


def copied(m):
    """the text of a file that the folder holds as it is, else None"""
    p = os.path.join(CHARTS, *m.split('.')) + '.lean'; q = os.path.join(TEXTS, m + '.lean.xz')
    return open(p).read() if os.path.exists(p) else lzma.open(q, 'rt').read() if os.path.exists(q) else None


def some(t):
    """a share of a table for --many: writes its files and returns what did not work"""
    lst, k, numbers, out = t; bad = []; left = set(numbers); p = os.path.join(DATA, '%s.%d.xz' % (lst, k))
    for e in files(p) if os.path.exists(p) else ():
        if e[0] not in left: continue
        left.discard(e[0]); m = 'BA2RL.%sL%04d' % (lst, e[0])
        try: write(m, text(lst, e), out)
        except (Exception, SystemExit) as x: bad.append('%s: %r' % (m, x))
    return bad + ['BA2RL.%sL%04d: no such file here' % (lst, n) for n in sorted(left)]


def many(names, out, processes):
    import collections, multiprocessing
    T = collections.defaultdict(list); bad = []
    for m in sorted({l.strip() for l in open(names)} - {''}):
        c = copied(m) if re.fullmatch(r'BA2RL\.\w+', m) else None
        if c is not None: write(m, c, out)
        elif re.fullmatch(r'BA2RL\.\w+L\d{4}', m): T[m[6:-5], int(m[-4:]) // PER].append(int(m[-4:]))
        else: bad.append(m + ': no such file here')
    W = [(lst, k, z[i:i + 40], out) for (lst, k), z in sorted(T.items()) for i in range(0, len(z), 40)]
    with multiprocessing.get_context('fork').Pool(processes) as pool:
        for b in pool.imap_unordered(some, W): bad += b
    if bad: raise SystemExit('%d files not written, for instance %s' % (len(bad), bad[0]))


def main(a):
    if a[:1] == ['--list'] and len(a) in (3, 5):
        k, n = (int(a[3]), int(a[4])) if len(a) == 5 else (0, 1); T = tables(a[1]); X = [f[:-8] for f in sorted(os.listdir(TEXTS)) if re.fullmatch(r'BA2RL\.%sL\d{4}\.lean\.xz' % a[1], f)]
        if not T and not X: raise SystemExit('no list ' + a[1])
        for m in X:
            if int(m[-4:]) % n == k: write(m, lzma.open(os.path.join(TEXTS, m + '.lean.xz'), 'rt').read(), a[2])
        for f in T:
            for e in files(os.path.join(DATA, f)):
                if e[0] % n == k: write('BA2RL.%sL%04d' % (a[1], e[0]), text(a[1], e), a[2])
    elif a[:1] == ['--many'] and len(a) == 4: many(a[1], a[2], int(a[3]))
    elif a[:1] == ['--sums'] and len(a) in (4, 5):
        want = dict(l.split()[:2] for l in open(a[1])); k, n = int(a[2]), int(a[3]); i = same = other = none = 0
        for f in tables(a[4] if len(a) == 5 else None):
            lst = f.rsplit('.', 2)[0]
            for e in files(os.path.join(DATA, f)):
                i += 1
                if i % n != k: continue
                m = 'BA2RL.%sL%04d' % (lst, e[0])
                if m not in want: none += 1; print('NOT IN THE TABLE', m, flush=True); continue
                try: s = hashlib.sha256(text(lst, e).encode()).hexdigest()
                except SystemExit as x: s = str(x)
                if s == want[m]: same += 1
                else: other += 1; print('OTHER', m, s, flush=True)
        print('part %d of %d: same %d, other %d, not in the table %d' % (k, n, same, other, none))
    elif len(a) == 2 and re.fullmatch(r'BA2RL\.\w+', a[0]) and os.path.exists(os.path.join(CHARTS, *a[0].split('.')) + '.lean'):      # the five files on charts, as texts
        write(a[0], open(os.path.join(CHARTS, *a[0].split('.')) + '.lean').read(), a[1])
    elif len(a) == 2 and re.fullmatch(r'BA2RL\..+L\d{4}', a[0]):
        lst, no = a[0][6:-5], int(a[0][-4:]); t = os.path.join(DATA, '%s.%d.xz' % (lst, no // PER))
        for e in files(t) if os.path.exists(t) else ():
            if e[0] == no: write(a[0], text(lst, e), a[1]); return
        t = os.path.join(TEXTS, a[0] + '.lean.xz')      # the few files for which the start value of a cell is lost: kept as texts
        if os.path.exists(t): write(a[0], lzma.open(t, 'rt').read(), a[1]); return
        raise SystemExit('no such file here: ' + a[0])
    else: raise SystemExit(__doc__)


if __name__ == '__main__': main(sys.argv[1:])
