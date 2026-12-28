"""make.py MODULE OUT | --all OUT PROCESSES | --compare SUMS PROCESSES | --sums FILE PROCESSES | --list

MODULE OUT       writes the Lean text of one file to OUT/<its path>.lean
--all            writes all files
--compare        writes nothing: every text is made and its SHA-256 held against SUMS (a line: module TAB sum); prints what differs and the counts
--sums           writes no text; FILE gets a line for every text: module TAB SHA-256
--list           the names

Exit code 3: a text has other digits than the published one (it is named).
"""
import hashlib
import json
import lzma
import os
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(os.path.dirname(HERE), 'data')
OTHER, GIVEN = [], {}


def table():
    """the lines of data/files.tsv.xz: module, class, chart, number of the zero, first certificate, kind of processor (one letter for all
    certificates, or one for each), start values, certificates, module of the keys of the pole charts, first 16 digits of the SHA-256 of
    the published text"""
    with lzma.open(os.path.join(DATA, 'files.tsv.xz'), 'rt') as f:
        return [line.rstrip('\n').split('\t') for line in f]


def given(module, number, degrees):
    """a certificate whose way is not known any more: its numbers out of data/given.json.xz"""
    if not GIVEN:
        with lzma.open(os.path.join(DATA, 'given.json.xz'), 'rt') as f:
            GIVEN.update(json.load(f))
    radii, inner, parameters, centre, inverse = GIVEN['%s %d' % (module, number)]
    pair = lambda p: (int(p[0], 16), int(p[1], 16))
    return dict(degrees=tuple(degrees), radii=[int(x) for x in radii], inner=[int(x) for x in inner], parameters=[[(t, int(c)) for t, c in q] for q in parameters], centre=[pair(p) for p in centre], inverse=[[pair(p) for p in row] for row in inverse])


def work(out):
    """the lines on the standard input, one after the other; out = a folder, or - : only the sums"""
    from certificate import KINDS, Certifier
    from leanfile import certificate_text, closing_text, end, head
    from zeros import Charts, Zeros, box, middle_and_half
    charts, zeros, certifiers = Charts(os.path.join(DATA, 'charts.json')), {}, {}
    with open(os.path.join(DATA, 'starts.json')) as f:
        starts = json.load(f)
    for line in sys.stdin:
        module, klass, chart, number, first, kinds, name, certificates, letter = line.rstrip('\n').split('\t')[:9]
        certificates = json.loads(certificates)
        if name not in zeros:
            zeros[name] = Zeros(charts, starts[name])
        text = head(module, chart, int(klass), int(number), letter)
        try:
            for j, kind, c in zip(range(int(first), 10 ** 9), kinds if len(kinds) > 1 else kinds * len(certificates), certificates):
                rectangle, test, test_name, margin, cuts, degrees, b, way, cell, old, between = c
                if way == 'given':
                    C = given(module, j, degrees)
                else:
                    z = zeros[name].follow(KINDS[kind][0], way, old, chart, int(number), box(cell), [box(x) for x in between] + [box(b)])
                    key = (kind, chart) + tuple(degrees)
                    if key not in certifiers:
                        certifiers[key] = Certifier(charts.rows(chart), tuple(degrees), kind)
                    p, h = middle_and_half(box(b), charts.power(chart))
                    C = certifiers[key].certificate(p, h, z)
                text += certificate_text(C, j, chart) + closing_text(C, j, module, chart, letter, rectangle, test, test_name, margin, cuts)
        except ArithmeticError as e:                                          # say it, go on
            print('%s: %s' % (module, e), file=sys.stderr)
            continue
        text += end(module)
        if out != '-':
            path = os.path.join(out, module.replace('.', '/') + '.lean')
            os.makedirs(os.path.dirname(path), exist_ok=True)
            with open(path + '.part', 'w', encoding='utf-8') as f:
                f.write(text)
            os.replace(path + '.part', path)
        print(module, hashlib.sha256(text.encode()).hexdigest(), sep='\t', flush=True)


def run(rows, out):
    p = subprocess.run([sys.executable, '-I', '-B', os.path.abspath(__file__), '--work', out], input='\n'.join('\t'.join(r) for r in rows).encode() + b'\n', stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    sums = dict(line.split('\t') for line in p.stdout.decode().splitlines())
    for r in rows:
        if r[0] in sums and not sums[r[0]].startswith(r[9]):
            print('OTHER DIGITS than in the published text:', r[0], file=sys.stderr, flush=True)
            OTHER.append(r[0])
    missing = [r[0] for r in rows if r[0] not in sums]
    if missing:
        print('NOT MADE: %d files, the first %s; last words: %s' % (len(missing), missing[0], (p.stderr.decode().strip().splitlines() or ['?'])[-1]), file=sys.stderr, flush=True)
    return sums


def groups(rows, size=60):
    """files of one kind and one class of zeros together: they share the tables of a chart"""
    g = {}
    for r in rows:
        g.setdefault((r[5], int(r[1])), []).append(r)
    return [v[i:i + size] for k, v in sorted(g.items()) for i in range(0, len(v), size)]


def main(a):
    from certificate import unpack
    from numbers_c import compile_into
    if a[:1] == ['--work']:
        return work(a[1])
    if a == ['--list']:
        return print('\n'.join(r[0] for r in table()))
    if len(a) not in (2, 3) or (len(a) == 3) != a[0].startswith('--'):
        sys.exit(__doc__)
    rows = table()
    if a[0] == '--compare':
        with open(a[1]) as f:
            want = dict(line.split()[:2] for line in f if line.strip())
        rows = [r for r in rows if r[0] in want]
    elif not a[0].startswith('--'):
        rows = [r for r in rows if r[0] == a[0]]
        if not rows:
            sys.exit('not in the table: ' + a[0])
    folder = tempfile.mkdtemp()
    try:
        if not os.environ.get('BOXES_LIB'):
            compile_into(folder)
            unpack(folder)
            os.environ['BOXES_LIB'] = folder
        out, sums = '-' if a[0] in ('--compare', '--sums') else os.path.abspath(a[1]), {}
        with ThreadPoolExecutor(int(a[2]) if len(a) == 3 else 1) as pool:
            for s in pool.map(lambda g: run(g, out), groups(rows)):
                sums.update(s)
        if a[0] == '--compare':
            other = [m for m in sums if sums[m] != want[m]]
            print(''.join('OTHER\t%s\n' % m for m in other) + 'compared %d, the same %d, other %d, not made %d' % (len(sums), len(sums) - len(other), len(other), len(rows) - len(sums)))
        elif len(a) == 3:
            if a[0] == '--sums':
                with open(a[1], 'w') as f:
                    f.write(''.join('%s\t%s\n' % (r[0], sums[r[0]]) for r in rows if r[0] in sums))
            print('made %d of %d, with other digits than the published text %d' % (len(sums), len(rows), len(OTHER)))
        return None if len(sums) == len(rows) and not OTHER else sys.exit(3 if OTHER else 1)
    finally:
        shutil.rmtree(folder)


if __name__ == '__main__':
    sys.path.insert(0, HERE)
    main(sys.argv[1:])
