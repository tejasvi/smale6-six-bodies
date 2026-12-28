#!/usr/bin/env python3
"""special_roots.py MODULE OUT              writes the Lean text of one module to OUT/<its path>.lean
special_roots.py --many NAMES OUT LANES      the same for many modules (NAMES: a file with one name a line, or the word all), LANES searches at a time

A module belongs to a root. For the root this program runs the search (program/search, C++) on its line of 450 numbers, joins the parts of the search, runs
the printer (program/printer, Python) and holds every text against its published sum. Search and printer are the programs that made the files of the proof;
what is new here is only the order in which they are called, and the tables in data/ with the settings of each root."""
import heapq, hashlib, lzma, os, re, shutil, subprocess, sys, tempfile, threading

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(os.path.dirname(HERE), 'data')
PRINTER = os.path.join(HERE, 'printer')
BUILD = os.path.join(HERE, 'build')
PYTHON = sys.executable or 'python3'

# the settings of a search: the first line for all, then those of each kind; the number is the edition of the search program
COMMON = 'lean=1 uni=0 uk=0 tube=7 yown=1 sw=1 rsv=.003 top=.97 dep=60 aff=3 verb=2 siz=1 hv=1 mgn=1.03 spv=1 gv=2 lvp=1 mrk=1 mir=1 sq=1 ocr=.3 crat=.4'
WHOLE = 'trs=1 rdep=24 pbud=60000 hvp=20 kwn=1 xiv=1 mass=0 mgq=2'
KIND = {
    'A': (19, WHOLE),
    'B': (19, WHOLE + ' mgn=3'),
    'C': (21, WHOLE + ' mgd=1.3 mge=1.45'),
    'D': (21, WHOLE + ' mgn=3 mge=1.45'),
    'E': (21, 'trs=1 rdep=24 pbud=100000 hvp=20 kwn=1 xiv=1 mass=0 mgq=2.5 mgd=1.6 mge=1.8 mgn=1.4'),
    'F': (29, WHOLE + ' xsh=1 xan=8 xcp=1 mgd=1.6 mge=1.45'),
    'G': (29, WHOLE + ' xsh=1 xan=8 xcp=1 mgn=3 mge=1.45'),
    'H': (31, WHOLE + ' xsh=1 xan=8 xcp=1 mgd=2 mge=1.9'),
}
REPAIR = (31, 'a', ['mgd=2', 'mge=2.0'])
NEEDS = {'a': ('avx512f', 'avx512bw', 'avx512cd', 'avx512dq', 'avx512vl', 'avx2', 'fma', 'bmi2'), 'b': ('avx2', 'fma', 'bmi2')}


class Stop(Exception):
    pass


def table(name):
    p = os.path.join(DATA, name)
    with (lzma.open(p, 'rt', encoding='utf-8') if p.endswith('.xz') else open(p, encoding='utf-8')) as f:
        return [l.rstrip('\n') for l in f if not l.startswith('#')]


def root_of(module):
    """EFXC.XT2A.F2_x_L203.M10c1s2 -> (set, root)"""
    m = re.fullmatch(r'(\w+\.\w+)\.(\w+)\.(M\d+)c(\d+)(?:p0|[ls]\d+)?', module)
    return (m.group(1), 'KX.%s.%s.%s' % (m.group(2), m.group(3), m.group(4))) if m else None


def environment(**more):
    e = {k: v for k, v in os.environ.items() if k in ('PATH', 'HOME', 'LANG', 'TMPDIR', 'LD_LIBRARY_PATH')}
    e.setdefault('PATH', '/usr/bin:/bin')
    e.update(more)
    return e


# ---- the search program: assembler texts, put together once for this machine

BUILD_LOCK = threading.Lock()
FLAGS = None


def check_processor(build):
    global FLAGS
    if FLAGS is None:
        try:
            FLAGS = next((set(l.split(':', 1)[1].split()) for l in open('/proc/cpuinfo') if l.startswith('flags')), set())
        except OSError:
            FLAGS = set()
    lack = [x for x in NEEDS[build] if x not in FLAGS]
    if FLAGS and lack:
        raise Stop('this root needs a processor with %s: its search was run with %s, and with other instructions the last digits come out differently'
                   % ('AVX-512' if any(x.startswith('avx512') for x in lack) else 'AVX2 and FMA', 'AVX-512' if build == 'a' else 'AVX2'))


def engine(edition, build):
    name = 'search%d%s' % (edition, build)
    path = os.path.join(BUILD, name)
    with BUILD_LOCK:
        if os.path.exists(path):
            return path
        check_processor(build)
        cxx = os.environ.get('CXX') or next((c for c in ('c++', 'g++', 'clang++') if shutil.which(c)), None)
        if not cxx:
            raise Stop('a C++ compiler is needed at the first call: install g++, or name one: CXX=... bash make.sh ..')
        os.makedirs(BUILD, exist_ok=True)
        d = tempfile.mkdtemp(prefix='.' + name + '.', dir=BUILD)
        try:
            with lzma.open(os.path.join(HERE, 'search', 'text', name + '.s.xz')) as f, open(d + '/x.s', 'wb') as g:
                shutil.copyfileobj(f, g)
            cc = os.environ.get('CC') or next((c for c in ('cc', 'gcc', 'clang') if shutil.which(c)), cxx)          # seven functions of the libraries with fixed last digits
            x = subprocess.run([cc, '-O2', '-march=x86-64-v3', '-ffp-contract=off', '-c', '-o', d + '/f.o', os.path.join(HERE, 'search', 'fixed', 'fixed_digits.c')], capture_output=True, text=True)
            if x.returncode:
                raise Stop('fixed_digits.c could not be compiled with %s: %s' % (cc, x.stderr.strip()[-300:]))
            old = ['-Wl,--defsym,__isoc23_strtol=strtol']          # C libraries before 2.38
            for more in (['-static'], [], ['-static'] + old, old):
                x = subprocess.run([cxx, '-fopenmp', d + '/x.s', d + '/f.o', '-o', d + '/x'] + more + ['-lm'], capture_output=True, text=True)
                if x.returncode == 0:
                    break
            else:
                raise Stop('the search program could not be put together with %s: %s' % (cxx, x.stderr.strip()[-300:]))
            os.replace(d + '/x', path)
        finally:
            shutil.rmtree(d, ignore_errors=True)
        return path


# ---- one root

class Root:
    def __init__(self, line, text, light, repairs):
        self.name, self.set, layer, self.kind_s, self.build_s, self.kind_n, self.build_n, size = line.split('\t')
        self.layer, self.size, self.numbers, self.light, self.repairs = int(layer), float(size), text, light, repairs
        self.key = self.name[len('KX.F2_'):].replace('.', '_')
        self.wanted, self.dir, self.left, self.failed = set(), None, 0, None

    def parts(self, side):
        """(name of the part, its region, build) for each search of a side; a side is one search over the root's box or layer, or 4 x 4 tiles in the first two coordinates, a tile again 4 x 4"""
        s = self.build_s if side == 'S' else self.build_n
        if len(s) == 1:
            return [('w', (-1., -1., 1., 1.), s)]
        out = []

        def walk(i, name, x0, y0, x1, y1):
            for a in range(4):
                for b in range(4):
                    q = (x0 + (x1 - x0) * a / 4, y0 + (y1 - y0) * b / 4, x0 + (x1 - x0) * (a + 1) / 4, y0 + (y1 - y0) * (b + 1) / 4)
                    n = name + '_%d%d' % (a, b)
                    if s[i] == '(':
                        i = walk(i + 1, n, *q)
                        assert s[i] == ')'
                    else:
                        out.append((n[1:], q, s[i]))
                    i += 1
            return i
        assert walk(0, '', -1., -1., 1., 1.) == len(s)
        return out

    def searches(self):
        return [(side, n, q, b) for side in 'SN' for n, q, b in self.parts(side)]


def search(root, job):
    side, name, (x0, y0, x1, y1), build = job
    edition, settings = KIND[root.kind_s if side == 'S' else root.kind_n]
    d = os.path.join(root.dir, 'parts', '%s_%s_%s' % (root.key, side, name))
    os.makedirs(d)
    w = root.numbers.split(' ')
    w[1] = side
    w[12:18] = [repr(x0), repr(y0), '-1', repr(x1), repr(y1), '%.10f' % (-1 + 2. ** (1 - root.layer)) if root.layer else '1']
    with open(d + '/in.txt', 'w') as f:
        f.write(' '.join(w) + '\n')
    check_processor(build)
    e = environment(RCM='1.01', OMP_NUM_THREADS='1', OMP_STACKSIZE='256M')
    if edition > 21:
        e['REFN'] = '0'
    p = os.path.join(HERE, 'search')
    x = subprocess.run(['bash', '-c', 'ulimit -s unlimited 2> /dev/null; exec "$@" > log.txt 2>&1', '_', engine(edition, build), p + '/charts.txt', p + '/empty.txt', 'row.tsv', 'cert=in.txt'] + (COMMON + ' ' + settings).split(), cwd=d, env=e)
    try:
        with open(d + '/row.tsv', encoding='latin1') as f:
            state = f.read(400).split('\t')[4]
    except (OSError, IndexError):
        state = 'without a row'
    if state != 'closed':
        raise Stop('%s, side %s, part %s: the search ended %s (code %d)' % (root.name, side, name, state, x.returncode))
    if root.layer:
        os.replace(d + '/row.tsv', os.path.join(root.dir, side + '.tsv'))
    else:
        if subprocess.run(['zstd', '-q', '-1', '--rm', 'row.tsv', '-o', 'row.tsv.zst'], cwd=d, env=environment()).returncode:
            raise Stop('the program zstd is needed')


def run(root, cmd, log):
    with open(os.path.join(root.dir, log), 'w') as f:
        x = subprocess.run([PYTHON, '-B'] + cmd, cwd=root.dir, stdout=f, stderr=subprocess.STDOUT, env=environment(NDIR='384', RWID='2e-3', PYTHONDONTWRITEBYTECODE='1'))
    if x.returncode:
        t = open(os.path.join(root.dir, log), errors='replace').read().strip().split('\n')[-1]
        raise Stop('%s: %s ended with code %d: %s' % (root.name, os.path.basename(cmd[0]), x.returncode, t[:300]))


def finish(root, out, sums):
    pk, ns = root.set.split('.')
    d = root.dir
    for n, s in (('line.txt', root.numbers + '\n'), ('light.tsv', (root.light or '') + '\n'), ('name.txt', root.name + '\n')):
        with open(os.path.join(d, n), 'w') as f:
            f.write(s)
    if root.layer:
        run(root, [PRINTER + '/gen_xl_v3.py', 'line.txt', 'light.tsv', 'S.tsv,N.tsv', 'src', 'list.tsv', ns, 'PK=' + pk, 'PART=150', 'LPART=260', 'NAMES=name.txt'], 'print.txt')
    else:
        run(root, [PRINTER + '/xm_comb_v3.py', 'rows', '1', 'parts'], 'join.txt')
        if not all(os.path.exists('%s/rows/%s.%s.tsv' % (d, root.key, s)) for s in 'SN'):
            raise Stop('%s: the parts of the search do not fill the box' % root.name)
        run(root, [PRINTER + '/gen_xm_v1.py', 'line.txt', 'rows/%s.S.tsv,rows/%s.N.tsv' % (root.key, root.key), 'src', 'list.tsv', ns, 'PK=' + pk, 'PART=300', 'NAMES=name.txt'], 'print.txt')
    if root.repairs:
        with open(os.path.join(d, 'repairs.txt'), 'w') as f:
            f.write(''.join('%s %s\n' % r for r in root.repairs))
        edition, build, settings = REPAIR
        p = os.path.join(HERE, 'search')
        run(root, [PRINTER + '/rep_xm_v1.py', 'repairs.txt', 'line.txt', engine(edition, build), p + '/charts.txt', p + '/empty.txt', 'src', 'new', 'work', '1'] + settings, 'repair.txt')
        for m in {m for m, _ in root.repairs}:
            f = m.replace('.', '/') + '.lean'
            if not os.path.exists(os.path.join(d, 'new', f)):
                raise Stop('%s: the block of the table was not made again' % m)
            os.replace(os.path.join(d, 'new', f), os.path.join(d, 'src', f))
    bad = []
    for m in sorted(root.wanted):
        f = m.replace('.', '/') + '.lean'
        try:
            with open(os.path.join(d, 'src', f), 'rb') as g:
                b = g.read()
        except OSError:
            bad.append(m)
            continue
        if hashlib.sha256(b).hexdigest() != sums[m]:
            bad.append(m)
            continue
        q = os.path.join(out, f)
        os.makedirs(os.path.dirname(q), exist_ok=True)
        t = '%s.%d.%d' % (q, os.getpid(), threading.get_ident())
        with open(t, 'wb') as g:
            g.write(b)
        os.replace(t, q)
    if bad:
        raise Stop('%s: %d of %d texts do not have the published sum and were not written, the first is %s' % (root.name, len(bad), len(root.wanted), bad[0]))


def work(roots, out, sums, lanes):
    """a few threads that take the next search, or print a root as soon as its last search has ended"""
    heap, lock, more, stopped = [], threading.Condition(), [len(roots)], []
    keep = tempfile.mkdtemp(prefix='special-roots-')
    for k, r in enumerate(roots):
        J = r.searches()
        r.left, r.dir = len(J), os.path.join(keep, str(k))
        for j in J:
            heapq.heappush(heap, (1, k, len(heap), r, j))

    def lane():
        while True:
            with lock:
                while not heap and more[0]:
                    lock.wait()
                if not heap:
                    return
                _, k, _, r, j = heapq.heappop(heap)
            why = None
            try:
                if j is None:
                    finish(r, out, sums)
                elif not r.failed:
                    os.makedirs(os.path.join(r.dir, 'parts'), exist_ok=True)
                    search(r, j)
            except Stop as e:
                why = str(e)
            except Exception as e:
                why = '%s: %s: %s' % (r.name, type(e).__name__, e)
            with lock:
                if why and not r.failed:
                    r.failed = why
                    stopped.append(why)
                    print(why, file=sys.stderr, flush=True)
                if j is not None:
                    r.left -= 1
                    if not r.left and not r.failed:
                        heapq.heappush(heap, (0, k, -1, r, None))
                if j is None or not r.left and r.failed:
                    more[0] -= 1
                    shutil.rmtree(r.dir, ignore_errors=True)
                lock.notify_all()
    try:
        T = [threading.Thread(target=lane) for _ in range(max(1, lanes))]
        for t in T:
            t.start()
        for t in T:
            t.join()
    finally:
        shutil.rmtree(keep, ignore_errors=True)
    return stopped


def main(a):
    if len(a) == 2 and a[0] != '--many':
        names, out, lanes = [a[0]], a[1], int(os.environ.get('LANES') or min(16, os.cpu_count() or 1))
    elif len(a) == 4 and a[0] == '--many':
        names, out, lanes = None if a[1] == 'all' else open(a[1], encoding='utf-8').read().split(), a[2], int(a[3])
    else:
        print(__doc__, file=sys.stderr)
        return 2
    sums = dict(l.split('\t') for l in table('sums.tsv.xz'))
    if names is None:
        names = sorted(sums)
    unknown = [n for n in names if n not in sums]
    if unknown:
        print('not a module of this folder: ' + unknown[0], file=sys.stderr)
        return 2
    lines = {l.split(' ', 1)[0]: l for l in table('lines.txt.xz')}
    light = {l.split('\t', 1)[0]: l for l in table('light.tsv.xz')}
    repairs = {}
    for l in table('repairs.tsv'):
        m, n = l.split('\t')
        repairs.setdefault(root_of(m), []).append((m, n))
    roots = {}
    for l in table('roots.tsv'):
        n, s = l.split('\t')[:2]
        roots[s, n] = Root(l, lines[n], light.get(n), repairs.get((s, n)))
    os.makedirs(out, exist_ok=True)
    for n in names:
        q = os.path.join(out, n.replace('.', '/') + '.lean')
        if os.path.exists(q) and hashlib.sha256(open(q, 'rb').read()).hexdigest() == sums[n]:
            continue
        roots[root_of(n)].wanted.add(n)
    todo = sorted((r for r in roots.values() if r.wanted), key=lambda r: -r.size)
    return 3 if work(todo, out, sums, lanes) else 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
