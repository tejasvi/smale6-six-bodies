#!/usr/bin/env python3
"""print_texts.py: writes the Lean texts of the package Q2SM.  Needs Python 3.9 or newer (no further packages) and, for the closing modules, g++ on an x86-64 processor with AVX2 and fused multiply-add.

  python3 print_texts.py MODULE OUT        one module, at OUT/Q2SM/...lean; for a part of a long line all modules of the line at once
  python3 print_texts.py all OUT [LANES]   all modules, LANES searches side by side
  python3 print_texts.py names             all modules: name, SHA-256 of the text, seconds that its search took on one processor
  SEARCH_THREADS=16 in front of a call     the pieces of a line whose ranges are cut first are searched side by side (it helps for Q2SM.C.T0V1M299_c28)

A closing module is found again by the search: the numbers of its line (data/lines.tsv.xz) go to one of the three programs in search/, once for the line and once for its sign partner; each answers with a tree in words, and closers.py
writes the Lean text of both trees.  The tables hold no part of the trees.  Every text is compared with its published SHA-256 (data/sums.tsv.xz) before it is written; if it differs, nothing is written and the exit code is 3."""
import hashlib, lzma, multiprocessing, os, resource, signal, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(os.path.dirname(HERE), 'data')
sys.path.insert(0, HERE)
sys.dont_write_bytecode = True
import closers
if hasattr(sys, 'set_int_max_str_digits'):
    sys.set_int_max_str_digits(0)

# what a line is searched with: (program, equations of the chart, tag, options)
SMALL = 'szm=1.15 mgw=1.13 mgf=1.06 mgn=1.03 cbr=1.06 dmg=1.06'          # smaller reserves than in OPTIONS below
SEARCH = {
    'h1': ('a', 'first.charts', 'sml', 'siz=1 szm=1.2'), 'h2': ('a', 'first.charts', 'sml', 'siz=2 szm=1.4'), 'j': ('a', 'first.charts', 'sml', 'siz=3 szm=1.4'),
    't': ('b', 'second.charts', 'smt', 'siz=3 szm=1.4'), 'u': ('c', 'second_exact_ratio.charts', 'smt', 'siz=3 szm=1.4'), 'w': ('c', 'third.charts', 'smv', 'siz=3 szm=1.4'),
    'x': ('c', 'third.charts', 'smv', 'siz=3 szm=1.2 mgw=1.15 mgf=1.08 mgn=1.04 dmg=1.08 cbr=1.08 asp=2'),
    # one formula more for the coefficients of the labels
    'b1': ('c', 'second_exact_ratio.charts', 'smt', 'siz=3 b3n=1 mgb=1.04 ' + SMALL), 'b2': ('c', 'second_exact_ratio.charts', 'smt', 'siz=3 b3n=1 mgb=1.08 xmn=.1 ' + SMALL),
    'b3': ('c', 'second_exact_ratio.charts', 'smt', 'siz=3 szm=1.4 b3n=1'),
    # the start tube of the line cut in halves, first; zcut = letters and parts (0 real, 1 imaginary) in the order in which they are cut; these searches need a small budget
    'n1': ('a', 'first.charts', 'sml', 'siz=3 szm=1.4 zcut=3031 zov=0 pbud=4000'), 'n2': ('a', 'first.charts', 'sml', 'siz=3 szm=1.4 zcut=30316061 zov=0 pbud=4000'),
    's1': ('c', 'first.charts', 'sml', 'siz=3 szm=1.4 zcut=30 zov=.5 tri=0 pbud=4000'), 's2': ('c', 'first.charts', 'sml', 'siz=3 szm=1.4 zcut=3031 zov=.5 tri=0 pbud=4000'),
    's3': ('c', 'first.charts', 'sml', 'siz=3 zcut=3130 zov=.5 tri=0 pbud=4000 ' + SMALL), 's4': ('c', 'first.charts', 'sml', 'siz=3 szm=1.4 zcut=303150516061 zov=.5 zad=1 tri=0 pbud=2000'),
    'f1': ('c', 'first.charts', 'sml', 'siz=3 szm=1.4 zcut=3031 zov=0 fre=1 pbud=4000'), 'f2': ('c', 'first.charts', 'sml', 'siz=3 szm=1.4 zcut=3031 zov=0 fre=1 zad=1 pbud=1000')}
OPTIONS = ('lean=1 uk=0 uni=0 tube=7 sw=1 yown=1 part=2 dep=40 hv=1 top=.97 aff=3 verb=2 rdep=50 hvy=0 alm=3 hvp=1 efb=2 cn=0 cc=0 lgt=1 rc=0 rn=1 mass=0 rk=1 dmg=1.15 cbr=1.15 '
           'tdep=30 kwn=1 rnm=2 asp=8 c3=2 crat=.3 ali=0 rsp=0 ord=0 mpt=0 mir=1 rd=0 mgw=1.3 mgf=1.15 mgn=1.08 pbud=1000000')


class Other(Exception):
    pass


def table(name):
    with lzma.open(os.path.join(DATA, name), 'rt') as f:
        for l in f:
            if not l.startswith('#'):
                yield l.rstrip('\n').split('\t')


def lines():
    """(kind of the data module, line) -> class, form, search of the line, search of the partner, size of the parts (0: one module), letter behind the line in the names of its parts, seconds, 66 numbers"""
    return {(a[0], a[1]): (int(a[2]), a[3], a[4], a[5], float(a[6]), a[7].strip('-'), float(a[8]), [int(x) for x in a[9].split()]) for a in table('lines.tsv.xz')}


def build():
    """the three programs, assembled and linked once: beside this file or, if that place cannot be written, in a temporary folder"""
    d = os.environ.get('SEARCH_PROGRAMS') or os.path.join(HERE, 'build')
    if all(os.path.exists(os.path.join(d, 'search_' + x)) for x in 'abc'):
        return d
    if os.uname().machine != 'x86_64':
        raise SystemExit('the search programs are for x86-64 processors with AVX2 and fused multiply-add')
    try:
        os.makedirs(d, exist_ok=True)
        t = tempfile.mkdtemp(dir=d)
    except OSError:
        d = tempfile.mkdtemp()
        t = tempfile.mkdtemp(dir=d)
    try:
        subprocess.run([os.environ.get('CC', 'gcc'), '-std=gnu2x', '-O2', '-march=x86-64-v3', '-ffp-contract=off', '-c', os.path.join(HERE, 'search', 'fixed_digits.c'), '-o', t + '/digits.o'], check=True)
        for x in 'abc':
            with open(t + '/%s.s' % x, 'wb') as f:
                f.write(lzma.open(os.path.join(HERE, 'search', 'search_%s.s.xz' % x)).read())
            subprocess.run([os.environ.get('CXX', 'g++'), '-fopenmp', '-o', t + '/' + x, t + '/%s.s' % x, t + '/digits.o', '-lm'], check=True)
            os.replace(t + '/' + x, os.path.join(d, 'search_' + x))
    except FileNotFoundError as e:
        raise SystemExit('g++ and gcc are needed (or the compilers named in CXX and CC): %s' % e)
    for f in os.listdir(t):
        os.remove(os.path.join(t, f))
    os.rmdir(t)
    os.environ['SEARCH_PROGRAMS'] = d
    return d


def deep_stack():
    hard = resource.getrlimit(resource.RLIMIT_STACK)[1]
    resource.setrlimit(resource.RLIMIT_STACK, (hard, hard))


def search(line, cls, how, copy, numbers):
    """one side of a line -> its tree in words"""
    x, charts, tag, options = SEARCH[how]
    with tempfile.TemporaryDirectory() as t:
        with open(t + '/side', 'w') as f:
            f.write(' '.join([line, '%s%dp' % (tag, cls), copy, '0'] + [str(v) for v in closers.side(numbers)]) + '\n')
        subprocess.run([os.path.join(build(), 'search_' + x), os.path.join(DATA, 'charts', charts), t + '/side', t + '/row'] + OPTIONS.split() + options.split(),
                       stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, env=dict(os.environ, OMP_NUM_THREADS=os.environ.get('SEARCH_THREADS', '1'), OMP_STACKSIZE='256M'), preexec_fn=deep_stack)
        row = open(t + '/row').read().split('\n')[0].split('\t') if os.path.exists(t + '/row') else []
    if len(row) < 6 or row[4] != 'closed':
        raise Other('%s: the search did not close this line' % line)
    return row[-1]


def close(line, L, new):
    """the closing module of a line, with its parts: {module: text}"""
    kind = 'DT' if ('DT', line) in L else 'D'
    cls, form, s, n, split, mark, _, v = L[kind, line]
    q = closers.inclusion(v, new[line]) if form == 'W' else closers.wider(new[line]) if form in 'ZF' else None
    u = q['numbers'] if q else v
    m = 'Q2SM.%s.%s' % ('CT' if kind == 'DT' else 'C', line)
    t = closers.closer(line, cls, [x << 16 for x in u[:3]], [x << 16 for x in u[3:6]], form, search(line, cls, s, 'S', u), search(line, cls, n, 'N', u), q)
    return closers.parts(m, t, split, mark) if split else {m: t}


def place(out, module):
    return os.path.join(out, module.replace('.', '/') + '.lean')


def there(out, module, sums):
    """is the text there already, with its published sum?"""
    try:
        with open(place(out, module), 'rb') as f:
            return hashlib.sha256(f.read()).hexdigest() == sums[module]
    except OSError:
        return False


def write(out, texts, sums):
    """all texts have their sums, or nothing is written"""
    texts = {m: t.encode() for m, t in texts.items()}
    for m, b in texts.items():
        if hashlib.sha256(b).hexdigest() != sums[m]:
            raise Other('%s: other last digits than the published text, nothing is written' % m)
    for m, b in texts.items():
        p = place(out, m)
        os.makedirs(os.path.dirname(p), exist_ok=True)
        q = os.path.join(os.path.dirname(p), '.%s.part%d' % (os.path.basename(p), os.getpid()))
        with open(q, 'wb') as f:
            f.write(b)
        os.replace(q, p)


STATE = {}


def state():
    if not STATE:
        STATE.update(L=lines(), new={a[0]: [int(x) for x in a[1].split()] for a in table('second_records.tsv.xz')}, sums=dict(table('sums.tsv.xz')))
        STATE['line'] = {k[1] + v[5]: k[1] for k, v in STATE['L'].items() if v[4]}          # name in the parts -> line
    return STATE['L'], STATE['new'], STATE['sums']


def make(module):
    """one module and, for a long line, all its parts: {module: text}"""
    L, new, _ = state()
    w = module.split('.')
    stored = os.path.join(DATA, 'texts', module.replace('.', '/') + '.lean')
    if os.path.exists(stored):
        with open(stored, encoding='utf-8') as f:
            return {module: f.read()}
    if w[1] in ('D', 'DT'):
        cls, v = L[w[1], w[2]][0], L[w[1], w[2]][-1]
        return {module: closers.data_module(w[2], w[1], cls, v)}
    return close(STATE['line'][w[2]] if w[1] == 'PT' else w[2], L, new)


def job(a):
    out, module = a
    try:
        write(out, make(module), state()[2])
    except (Other, closers.Bad) as e:
        return '%s: %s' % (module, e)


def main():
    if len(sys.argv) < 2 or sys.argv[1] in ('-h', '--help'):
        raise SystemExit(__doc__)
    L, _, sums = state()
    seconds = {'Q2SM.%s.%s' % ('CT' if k[0] == 'DT' else 'C', k[1]): v[6] for k, v in L.items()}
    seconds.update({'Q2SM.PT.' + p: seconds['Q2SM.%s.%s' % ('CT' if ('DT', k) in L else 'C', k)] for p, k in STATE['line'].items()})
    if sys.argv[1] == 'names':
        signal.signal(signal.SIGPIPE, signal.SIG_DFL)
        for m in sums:
            print('%s\t%s\t%.1f' % (m, sums[m], seconds.get(m.rsplit('.', 1)[0] if '.PT.' in m else m, 0)))
        return
    want, out, lanes = sys.argv[1], sys.argv[2], int(sys.argv[3]) if len(sys.argv) > 3 else 1
    if want != 'all':
        if want not in sums:
            raise SystemExit('no module %s in these tables' % want)
        try:
            if not there(out, want, sums):
                write(out, make(want), sums)
        except (Other, closers.Bad) as e:
            print(e, file=sys.stderr)
            raise SystemExit(3)
        return
    build()
    todo = sorted((m for m in sums if '.PT.' not in m), key=lambda m: seconds.get(m, 0))
    quick = [m for m in todo if seconds.get(m, 0) < 3]
    todo = quick + todo[:len(quick) - 1:-1]                # the quick ones first, then the longest searches
    bad = []
    with multiprocessing.Pool(lanes) as pool:
        for e in pool.imap_unordered(job, [(out, m) for m in todo], chunksize=1):
            if e:
                bad.append(e)
                print(e, file=sys.stderr, flush=True)
    left = [m for m in sums if not there(out, m, sums)]
    print('texts written: %d of %d, every one with its published SHA-256' % (len(sums) - len(left), len(sums)))
    if bad or left:
        print('not written: ' + ' '.join(left[:20]), file=sys.stderr)
        raise SystemExit(3)


if __name__ == '__main__':
    main()
