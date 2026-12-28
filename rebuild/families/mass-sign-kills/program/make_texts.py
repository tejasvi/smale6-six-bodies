#!/usr/bin/env python3
"""make_texts.py OUT NAME.. | OUT @FILE [--jobs N]: writes the Lean texts of the modules SEHV.TT.*, SEHV.TK.*, SEHV.CSP.* and SEHV.CSG.*.

A test file and its kill file come out of one run of the search program (program/editions/<edition>); the program reads the text of the tube file
that the test imports, looked for at OUT/<its path>.lean, else in data/tubes. The search is done in floating point, and its last digits depend on
the edition of the program and on the processor: data/settings.tsv.zst says which edition and which kind of processor gave the published file, and
data/sums.tsv.zst holds the first eight digits of the SHA-256 sums. If the two texts of the run do not have them, they are written all the same and
the name goes into OUT/other_digits.txt: names and statements are the published ones, only the searched numbers differ.

Kinds of processors: A5 = AVX-512 of AMD, I5 = AVX-512 of Intel (imitated on A5), A2 = AVX2 only (imitated on A5). On a processor without AVX-512
the routines of A5 and I5 cannot run: the program then takes the machine's own, and these files come out with other last digits."""
import argparse, atexit, hashlib, os, re, shutil, subprocess, sys, tempfile, threading
from concurrent.futures import ThreadPoolExecutor, as_completed
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE); DATA = ROOT + '/data'
sys.path.insert(0, HERE)
import plain_tube  # noqa: E402
HEAD = re.compile(rb'tube_kill_cmd_v\d+\.py'); LOCK = threading.Lock()


def lines(p):
    if p.endswith('.zst'):
        return subprocess.run(['zstd', '-dcq', p], stdout=subprocess.PIPE, check=True).stdout.decode().splitlines()
    return open(p, encoding='utf-8').read().splitlines()


def table(name):
    return [l.split('\t') for l in lines(DATA + '/' + name) if l and not l.startswith('#')]


GROUP = {r[0]: r for r in table('groups.tsv')}
TUBE = dict(table('tube_names.tsv.zst'))                    # names that follow no rule
SUM = {r[0]: r[1:] for r in table('sums.tsv.zst')}
ORDER = {r[0]: r[1] for r in table('tube_order.tsv')}
SETTING = dict(table('settings.tsv.zst'))                  # test: edition of the program, kind of processor, pieces allowed for a side that is too rough
CHART = {r[0]: r[1:] for r in table('charts.tsv')}           # chart: how its two modules are written, name in the program
MAPS = {r[0]: r[1] for r in table('maps.tsv')}               # chart: map files that know it, ' ' between
EDITION = {r[0]: (r[1], int(r[2])) for r in table('editions.tsv')}


def intel_table():
    """the table that the search computes at its start, with the last digits of an Intel processor; unpacked once"""
    with LOCK:
        if not hasattr(intel_table, 'path'):
            d = tempfile.mkdtemp(prefix='table_')
            atexit.register(shutil.rmtree, d, True)
            subprocess.run(['zstd', '-dq', DATA + '/start_table_intel.npy.zst', '-o', d + '/table.npy'], check=True)
            intel_table.path = d + '/table.npy'
    return intel_table.path


def wide():
    """has this processor AVX-512? Asked of numpy once; only a clear no counts as no"""
    with LOCK:
        if not hasattr(wide, 'yes'):
            ask = 'import sys; from numpy._core._multiarray_umath import __cpu_features__ as f; sys.exit(0 if f.get("X86_V4") or f.get("AVX512_SKX") else 3)'
            e = {k: v for k, v in os.environ.items() if not k.startswith(('OPENBLAS', 'NPY_'))}
            wide.yes = subprocess.run([sys.executable, '-B', '-c', ask], env=e, capture_output=True).returncode != 3
    return wide.yes


def sum8(b):
    return hashlib.sha256(b).hexdigest()[:8]


def tube_name(x):
    if x in TUBE:
        return TUBE[x]
    g = GROUP.get(re.sub(r'\d+', '#', x))
    return g[1].format(*re.findall(r'\d+', x)) if g and g[1] != '-' else None


def reorder(t, x):
    """the tubes in the order in which the first print of the file had them (last digits of their names)"""
    if x not in ORDER:
        return t
    i = [m.start() for m in re.finditer(r'^/-! # \S+', t, re.M)]
    head, part = t[:i[1]], [t[a:b] for a, b in zip(i[1:], i[2:] + [len(t)])]
    name = [re.match(r'/-! # (\S+)', p).group(1) for p in part]
    return head + ''.join(next(p for p, n in zip(part, name) if n.endswith(o)) for o in ORDER[x].split(','))


class Run:
    def __init__(self, x, out):
        self.x, self.out, self.tried, self.first = x, out, {}, None
        self.tube = tube_name(x)
        if self.tube is None:
            raise KeyError('no tube file is known for ' + x)
        self.dir = tempfile.mkdtemp(prefix='kill_')
        text = None
        for r in (out, DATA + '/tubes'):
            p = os.path.join(r, self.tube.replace('.', '/') + '.lean')
            if os.path.exists(p):
                text = open(p, encoding='utf-8').read()
                break
        if text is None:
            raise FileNotFoundError('the text of %s is not in %s; the folder of the family %s writes it' % (self.tube, out, self.tube.split('.')[0]))
        text, left = plain_tube.plain(text, plain_tube.finder([out, DATA + '/tubes']))
        if left:
            pre, mods = left[0].split('.')[0], re.findall(r'^import (\S+)$', text, re.M)
            need = next((m for m in mods if m.split('.')[0] == pre and m.split('.')[-1] == self.tube.split('.')[-1]), None)
            if need is None:
                raise FileNotFoundError('the numbers of %s are not in %s (lists %s)' % (self.tube, out, left[0]))
            raise FileNotFoundError('the numbers of %s are not in %s: its number file %s has to stand at %s' % (self.tube, out, need, os.path.join(out, need.replace('.', '/') + '.lean')))
        self.src = self.dir + '/tube.lean'
        text = reorder(text, x)
        open(self.src, 'w', encoding='utf-8').write(text)
        self.charts = sorted(set(re.findall(r'on chart PK2\.(\w+)', text)))
        self.ren = [r.split('=') for r in (GROUP.get(re.sub(r'\d+', '#', x)) or [''] * 4)[3].split(',') if '=' in r]
        self.maps = []
        for c in self.charts:
            for i, f in enumerate(MAPS.get(c, '').split()):
                while len(self.maps) <= i:
                    self.maps.append([])
                if f not in self.maps[i]:
                    self.maps[i].append(f)
        self.maps = self.maps or [[]]

    def go(self, ed, kind, cut, maps):
        """one run; returns the test text, the kill text and what the comparison says"""
        key = (ed, kind, cut, tuple(maps))
        if key in self.tried:
            return self.tried[key]
        o = tempfile.mkdtemp(dir=self.dir)
        e = {k: v for k, v in os.environ.items() if not k.startswith(('OPENBLAS', 'NPY_', 'OMP', 'P7FILE', 'BLOCKS', 'CUT', 'CHART'))}
        c, cross = (str(cut).split('+') + ['0'])[:2]             # pieces allowed for a side that is too rough, and for a side that crosses the axis
        e.update(OMP_NUM_THREADS='1', OPENBLAS_NUM_THREADS='1', PYTHONDONTWRITEBYTECODE='1', PYTHONHASHSEED='0', CUT=c, CUTPOS=cross, CHARTSRC=DATA + '/scales',
                 CHARTSPECS=':'.join(HERE + '/maps/' + f for f in maps), OPENBLAS_CORETYPE='SkylakeX')
        if kind == 'A2':
            e.update(OPENBLAS_CORETYPE='Haswell', NPY_DISABLE_CPU_FEATURES='X86_V4 AVX512_ICL AVX512_SPR')
        if kind == 'I5':
            e.update(P7FILE=intel_table(), BLOCKS='128,236')
        if kind != 'A2' and not wide():
            del e['OPENBLAS_CORETYPE']                           # the routines SkylakeX would end with "Illegal instruction": the machine's own ones, with other last digits
        r = subprocess.run([sys.executable, '-B', '%s/editions/%s/%s' % (HERE, ed, EDITION[ed][0]), HERE + '/common', self.src, self.tube, o, self.x], env=e, capture_output=True, text=True)
        b = []
        for k in ('TT', 'TK'):
            p = '%s/SEHV/%s/%s.lean' % (o, k, self.x)
            t = open(p, 'rb').read() if os.path.exists(p) else None
            if t is not None:
                for a, z in self.ren:
                    t = re.sub(rb'(SEHV\.CS[PG]\.)' + a.encode() + rb'(?![A-Za-z0-9_])', rb'\g<1>' + z.encode(), t)
            b.append(t)
        shutil.rmtree(o, ignore_errors=True)
        s = self.verdict(b, r)
        self.tried[key] = (b, s)
        if self.first is None and b[0] and b[1]:
            self.first = b
        return self.tried[key]

    def verdict(self, b, r):
        """(test text right, version in the head of the kill text that makes it right or 0)"""
        w = SUM.get(self.x)
        if not b[0] or not b[1] or not w:
            return (False, 0, 'ended by signal %d' % -r.returncode if r.returncode < 0 else r.stderr.strip().split('\n')[-1][:200])
        for v in (0, 7, 6, 5, 4, 3, 2):
            z = b[1] if not v else HEAD.sub(b'tube_kill_cmd_v%d.py' % v, b[1])
            if sum8(z) == w[1]:
                n = v or int(re.search(rb'tube_kill_cmd_v(\d+)', b[1]).group(1))
                a = HEAD.sub(b'tube_kill_cmd_v%d.py' % n, b[0])
                if sum8(a) == w[0]:
                    b[0], b[1] = a, z
                    return (True, n, '')
                return (False, n, '')
        return (False, 0, '')

    def solve(self):
        """the run in the setting that gave our two texts; None if their sums are not ours"""
        ed, kind, cut = SETTING.get(self.x, 'v7e:A5:0').split(':')
        for m in self.maps[:3]:
            b, s = self.go(ed, kind, cut, m)
            if s[0]:
                return b
        return None


def put(out, name, b):
    p = os.path.join(out, name.replace('.', '/') + '.lean')
    os.makedirs(os.path.dirname(p), exist_ok=True)
    q = p + '.%d.tmp' % threading.get_ident()
    open(q, 'wb').write(b)
    os.replace(q, p)


def test_and_kill(x, out):
    r = Run(x, out)
    try:
        b = r.solve()
        same = b is not None
        b = b or r.first
        if b is None:
            raise RuntimeError('the search gave no text: ' + next(iter(r.tried.values()))[1][2])
        put(out, 'SEHV.TT.' + x, b[0])
        put(out, 'SEHV.TK.' + x, b[1])
        if not same:
            with LOCK:
                open(out + '/other_digits.txt', 'a').write(x + '\n')
        return 'same digits' if same else 'other digits'
    finally:
        shutil.rmtree(r.dir, ignore_errors=True)


def chart(c, out):
    """the two modules of a chart: its programs (CSP) and what they mean (CSG)"""
    p_, g_, base = CHART[c]
    for kind, how in (('CSP', p_), ('CSG', g_)):
        if how == '-':
            continue
        ed, m, seed = how.split()
        o = tempfile.mkdtemp(prefix='chart_')
        try:
            # some maps go through a set of factors: their order in the text hangs on the hash seed
            e = dict(os.environ, PYTHONDONTWRITEBYTECODE='1', PYTHONHASHSEED=seed, CHARTSPECS='' if m == '-' else HERE + '/maps/' + m)
            f = DATA + '/scales/PK2/' + base + '.lean'
            d = '%s/editions/%s/' % (HERE, ed)
            if m == '-' and os.path.exists(f):
                q = re.search(r'cls=(\S+) EX=(\S+) E2=(\S+) MU=(\d+) MC=(\d+) MT=(\d+)', open(f).read()).groups()
                a = [d + 'gen_tube_scaled_v1.py', HERE + '/common', o, base, q[0], q[1], q[3], q[4], q[5], q[2]]
            else:
                a = [d + 'gen_tube_map_v1.py', HERE + '/common', o, base]
            r = subprocess.run([sys.executable, '-B'] + a, env=e, capture_output=True, text=True)
            if r.returncode:
                raise RuntimeError(r.stderr.strip().split('\n')[-1][:200])
            t = open('%s/SEHV/%s/%s.lean' % (o, kind, base), encoding='utf-8').read()
            if base != c:
                t = re.sub(r'(?<![A-Za-z0-9_])' + re.escape(base) + r'(?![A-Za-z0-9_])', c, t)
            put(out, 'SEHV.%s.%s' % (kind, c), t.encode())
        finally:
            shutil.rmtree(o, ignore_errors=True)
    return 'chart'


def main():
    a = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    a.add_argument('out')
    a.add_argument('names', nargs='+')
    a.add_argument('--jobs', type=int, default=1)
    a = a.parse_args()
    names = []
    for n in a.names:
        names += [l.split('\t')[0].strip() for l in open(n[1:], encoding='utf-8') if l.strip()] if n.startswith('@') else [n]
    work = {}
    for n in names:
        m = re.fullmatch(r'SEHV\.(TT|TK|CSP|CSG)\.(\w+)', n)
        if not m:
            sys.exit('not a name of this folder: ' + n)
        work.setdefault((m.group(1) in ('TT', 'TK'), m.group(2)), n)
    bad = 0
    os.makedirs(a.out, exist_ok=True)

    def one(k):
        try:
            return k, (test_and_kill if k[0] else chart)(k[1], a.out)
        except Exception as x:
            return k, 'FAILED %s: %s' % (type(x).__name__, x)
    with ThreadPoolExecutor(a.jobs) as p:
        for f in as_completed([p.submit(one, k) for k in work]):
            k, r = f.result()
            print(work[k], r, flush=True)
            bad += r.startswith('FAILED')
    if bad and len(work) > 1:
        print('%d of %d not written, see the lines with FAILED' % (bad, len(work)))
    sys.exit(1 if bad == len(work) else 0)


if __name__ == '__main__':
    main()
