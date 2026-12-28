#!/usr/bin/env python3
"""cells.py: writes the Lean texts C147E.<tree>c<n>, C147E.<tree>b<n> and C147E.<tree>bc<n>: certificates of up to a dozen boxes each, as whole numbers, with one test of each and what follows from it.

    python3 cells.py MODULE OUT                      writes OUT/<path of MODULE>.lean
    python3 cells.py --list NAMES OUT [LANES]        every name in the file NAMES (one a line)
    python3 cells.py --all OUT [LANES]               every module of the tables, on LANES processors
    python3 cells.py --sums [LANES] [FIRST NUMBER]   module TAB SHA-256 of its text, for NUMBER blocks from block FIRST on; writes nothing
    python3 cells.py --names                         the names of all modules

The numbers of a cell are not stored: they are computed from its box and a start root (tube_numbers.py, numbers.c), or computed from box and rounded root and corrected (fit_numbers.cpp and
tables.py).  Needs numpy, a C and a C++ compiler (environment CC, CXX)."""
import hashlib
import lzma
import multiprocessing
import os
import platform
import subprocess
import sys
import tempfile
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(os.path.dirname(HERE), 'data')
sys.path.insert(0, HERE)
try: import numpy
except ImportError: sys.exit('cells.py needs numpy (any version); if another python has it, name that one in the environment: PYTHON=..')
import cell_text, tables, tube_numbers


def machine():
    """a short name for this kind of processor: the compiled programs are made for it"""
    f = ''
    try:
        with open('/proc/cpuinfo') as c: f = next((l for l in c if l.startswith(('flags', 'Features'))), '')
    except OSError: pass
    return hashlib.sha256((platform.machine() + f).encode()).hexdigest()[:8]


def built(name, end, call):
    """a small C or C++ program, compiled at the first call; its file name holds the checksum of the source and the kind of the processor.  Place: the folder BUILD, else a folder
    below the temporary one (TMPDIR), never this folder; many calls at the same time do no harm"""
    with open(os.path.join(HERE, name), 'rb') as f: n = '%s-%s' % (name.split('.')[0], hashlib.sha256(f.read()).hexdigest()[:12])
    d = os.environ.get('BUILD')
    if d and os.path.exists(os.path.join(d, n + end)): return os.path.join(d, n + end)
    if not d: d = os.path.join(tempfile.gettempdir(), 'cells_%d' % os.getuid())
    p = os.path.join(d, '%s-%s%s' % (n, machine(), end))
    if not os.path.exists(p):
        os.makedirs(d, exist_ok=True)
        t = '%s.%d' % (p, os.getpid())
        r = None
        for own in (['-march=native'], []):
            try: r = subprocess.run(call + own + ['-o', t, os.path.join(HERE, name), '-lm'], stderr=subprocess.PIPE, text=True)
            except OSError: sys.exit('cells.py: no compiler %s; name one in the environment (CC, CXX)' % call[0])
            if r.returncode == 0: break
        else: sys.exit('cells.py: %s does not compile:\n%s' % (name, r.stderr[-2000:]))
        os.replace(t, p)
    return p


def numbers(): return built('numbers.c', '.so', [os.environ.get('CC', 'cc'), '-O3', '-ffp-contract=off', '-shared', '-fPIC'])
def fit_numbers(): return built('fit_numbers.cpp', '', [os.environ.get('CXX', 'c++'), '-O3', '-std=c++17', '-ffp-contract=off'])


class Maker:
    def __init__(s):
        s.charts, s.fit, s.near = tube_numbers.Charts(os.path.join(DATA, 'charts.txt')), tube_numbers.Fit(DATA, numbers()), None

    def exact(s, way, chart, c, h, root):
        return s.fit.numbers(s.charts[chart], [a / 2. ** 64 for a in c], [a / 2. ** 64 for a in h], root[::2] + 1j * root[1::2], way.lower(), way.isupper())

    def approximate(s, chart, c, h, root, steps):
        """the numbers of fit_numbers for box and rounded root"""
        if steps == 9: return [0] * tables.COUNT
        if s.near is None:
            s.near = subprocess.Popen([fit_numbers(), os.path.join(DATA, 'charts.txt'), os.path.join(DATA, 'nodes_6_3.txt')],
                                      stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, bufsize=1 << 20)
        s.near.stdin.write(' '.join([chart + ('@%d' % 4 ** (steps + 1) if steps else '')] + [(v / 2. ** 64).hex() for v in map(float, c + h)] + [(v / 2. ** 20).hex() for v in map(float, root)]) + '\n')
        s.near.stdin.flush()
        l = s.near.stdout.readline()
        assert l and not l.startswith('BAD'), 'fit_numbers: ' + l
        return list(map(int, l.split()))

    def text(s, f):
        name, frame, ways, roots, q, whole = f
        o, k = [], 0
        for i, ((_, _, c, h, ch), w, r) in enumerate(zip(cell_text.cells(frame), ways, roots)):
            if isinstance(w, str):
                v = s.exact(w, ch, c, h, r)
                assert v, 'no numbers for a cell of ' + name
            else:
                a, v = s.approximate(ch, c, h, r, w), []
                for u, d in zip(a, q[k].tolist()):
                    b = abs(u).bit_length() - 53
                    v.append(u + (d << b if b > 0 else d))
                k += 1
                for j, p, u in whole:
                    if j == i: v[p] = int(u)
            o.append(v)
        return cell_text.text(frame, o)


def known():
    """one cell of every kind against the checksum of its 5,680 numbers: does this compiler give the published digits?"""
    m = Maker()
    with open(os.path.join(DATA, 'known_answers.txt')) as f:
        for l in f:
            a = l.split()
            if not a or a[0] == '#': continue
            c, h, r = [int(v) for v in a[2:5]], [int(v) for v in a[5:8]], a[8:28]
            v = m.approximate(a[1], c, h, [int(x) for x in r], 0) if a[0] == '0' else m.exact(a[0], a[1], c, h, numpy.array([float.fromhex(x) for x in r]))
            if hashlib.sha256(' '.join(map(str, v or [])).encode()).hexdigest() != a[28]:
                print('cells.py: the compiled programs give other last digits than the published texts (kind %s). Please use gcc or clang without -ffast-math.' % a[0], file=sys.stderr)
                sys.exit(3)


def index():
    """[(file, place, lengths of the four streams, [modules])]"""
    with lzma.open(os.path.join(DATA, 'index.tsv.xz'), 'rt') as f: return [(a[0], int(a[1]), [int(n) for n in a[2].split(',')], ['C147E.' + a[3] + n for n in a[4].split(',')]) for a in (l.rstrip('\n').split('\t') for l in f)]


def block(e):
    p = os.path.join(DATA, e[0])
    if not os.path.exists(p): sys.exit('cells.py: the table data/%s is missing; DATA.tsv names it with its size and SHA-256' % e[0])
    with open(p, 'rb') as f:
        f.seek(e[1])
        return tables.read([f.read(n) for n in e[2]])


def save(out, name, t):
    p = os.path.join(out, *name.split('.')) + '.lean'
    os.makedirs(os.path.dirname(p), exist_ok=True)
    q = os.path.join(os.path.dirname(p), '.%s.part%d' % (os.path.basename(p), os.getpid()))
    with open(q, 'w', encoding='utf-8') as f: f.write(t)
    os.replace(q, p)


M = None


def work(a):
    global M
    e, want, out = a
    M = M or Maker()
    r = []
    for f in block(e):
        if want is None or f[0] in want:
            t = M.text(f)
            if out: save(out, f[0], t)
            r.append((f[0], hashlib.sha256(t.encode()).hexdigest()))
    return r


def told(job):
    """work(job) for the pool, and None or the sentence with which it gave up: a process that ends by itself never answers, and the call would wait for it for ever"""
    try: return work(job), None
    except SystemExit as e: return [], str(e.code)


def many(jobs, lanes, show=False):
    n, said = 0, set()
    with multiprocessing.get_context('fork').Pool(max(1, lanes)) as p:
        for r, sentence in p.imap_unordered(told, jobs):
            if sentence: said.add(sentence)
            n += len(r)
            if show:
                for m, h in r: print('%s\t%s' % (m, h))
    if said: sys.exit('\n'.join(sorted(said)[:3] + (['and %d more such sentences' % (len(said) - 3)] if len(said) > 3 else [])))
    return n


def main(a):
    if a[:1] == ['--names']:
        for e in index(): print('\n'.join(e[3]))
        return
    one = len(a) == 2 and a[0][:2] != '--'
    if not (one or a[:1] == ['--all'] and len(a) > 1 or a[:1] == ['--sums'] or a[:1] == ['--list'] and len(a) > 2): sys.exit(__doc__)
    known()
    if a[0] == '--all': print(many([(e, None, a[1]) for e in index()], int(a[2]) if len(a) > 2 else 1), 'texts')
    elif a[0] == '--sums':
        I = index()
        if len(a) > 3: I = I[int(a[2]):int(a[2]) + int(a[3])]
        many([(e, None, None) for e in I], int(a[1]) if len(a) > 1 else 1, True)
    else:
        if one: want, out, lanes = {a[0]}, a[1], 1
        else:
            with open(a[1]) as f: want, out, lanes = {l.strip() for l in f if l.strip()}, a[2], int(a[3]) if len(a) > 3 else 1
        J = [(e, want, out) for e in index() if want & set(e[3])]
        n = many(J, lanes) if lanes > 1 else sum(len(work(j)) for j in J)
        if n != len(want): sys.exit('cells.py: %d of %d names are not in the tables' % (len(want) - n, len(want)))


if __name__ == '__main__': main(sys.argv[1:])
