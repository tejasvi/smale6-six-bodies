#!/usr/bin/env python3
"""make_files.py OUT MODULE [MODULE ..]       the Lean text of each MODULE, written to OUT/<its path>.lean
make_files.py OUT side S4.C1P4C000000A [N]    all files of one side, with N processes

data/sides.tsv has one line for each of the 32 sides: how many files, which writer, how many leaves go into a file (cost), on which kind of
processor the last digits were made, which exchange program ran over the files (2, 3, none (0), or 2 for the first files in alphabetical order
and 3 for the others, 2:454), and the tree. One side has a second line for 40 files that were written again later.
The programs in parts/ are copied to an empty folder first, because they name each other by full paths."""
import json
import lzma
import os
import shutil
import subprocess
import sys
import tarfile
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, '..', 'data')
STEPS = os.path.join(HERE, 'steps')


def stop(why):
    print('make_files.py: ' + why, file=sys.stderr)
    raise SystemExit(3)


def compiled(name):
    """the shared library of steps/<name>.c; the first call compiles it"""
    so = os.path.join(STEPS, name + '.so')
    if not os.path.exists(so):
        part = os.path.join(STEPS, '.%s.part%d' % (name, os.getpid()))
        subprocess.run([os.environ.get('CC', 'cc'), '-O2', '-ffp-contract=off', '-march=x86-64-v3', '-shared', '-fPIC', '-o', part, os.path.join(STEPS, name + '.c'), '-lm'], check=True)
        os.replace(part, so)
    return so


def ready():
    """what the last digits rest on: a processor with fused multiply-add, and the two libraries"""
    with open('/proc/cpuinfo') as f:
        flags = next((line.split() for line in f if line.startswith('flags')), [])
    if 'fma' not in flags or 'avx2' not in flags:
        stop('this processor has no AVX2 with fused multiply-add; the last digits would differ')
    return dict(LD_PRELOAD=compiled('same_digits'), SAME_LIB=compiled('fixed_linear_v5'))


def rows():
    out = {}
    with open(os.path.join(DATA, 'sides.tsv')) as f:
        for r in (line.rstrip('\n').split('\t') for line in f if line[0] != '#'):
            out.setdefault((r[0], r[1]), []).append(r[2:])
    return out


def split(lines, wanted):
    """each line of the table with the files that it writes"""
    left = list(wanted)
    for line in lines[1:]:
        own = {'M%03d' % int(i) for i in line[-1].split('+')}
        yield line, [m for m in left if m in own]
        left = [m for m in left if m not in own]
    yield lines[0], left


def put(data, path):
    """a file is there whole or not at all"""
    os.makedirs(os.path.dirname(path), exist_ok=True)
    part = os.path.join(os.path.dirname(path), '.%s.part%d' % (os.path.basename(path), os.getpid()))
    with open(part, 'wb') as f:
        f.write(data)
    os.replace(part, path)


def workplace():
    """an empty folder; LD_PRELOAD takes no path with a blank or a colon"""
    top = tempfile.mkdtemp()
    if ' ' in top or ':' in top:
        os.rmdir(top)
        top = tempfile.mkdtemp(dir='/tmp')
    return top


def side(edition, name, line, wanted, out, lanes, libraries):
    """the files `wanted` ('Side' or 'M012') of one side"""
    files, writer, cost, digits, exchange, tree, _ = line
    top = workplace()
    try:
        for d, _, fs in os.walk(os.path.join(HERE, 'parts')):
            to = os.path.join(top, os.path.relpath(d, os.path.join(HERE, 'parts')))
            os.makedirs(to, exist_ok=True)
            for f in fs:
                if f.endswith(('.py', '.txt')):
                    with open(os.path.join(d, f), encoding='utf-8') as a, open(os.path.join(to, f), 'w', encoding='utf-8') as b:
                        b.write(a.read().replace('ROOT/', top + '/'))
        os.makedirs(top + '/tubes')
        with lzma.open(os.path.join(DATA, 'certificates.json.xz'), 'rt') as a, open('%s/tubes/cert_%s.json' % (top, name[:-1]), 'w') as b:
            b.write(json.load(a)[name[:-1]])
        with lzma.open(os.path.join(DATA, 'trees', tree + '.jsonl.xz')) as a, open(top + '/tree.jsonl', 'wb') as b:
            shutil.copyfileobj(a, b)
        if digits == 'avx512':
            cubes(name, top)
        libraries = {k: shutil.copy(so, top) for k, so in libraries.items()}
        env = {k: v for k, v in os.environ.items() if k not in ('PYTHONPATH', 'SAME_PIECE')}
        env.update(OPENBLAS_NUM_THREADS='1', OMP_NUM_THREADS='1', PYTHONDONTWRITEBYTECODE='1', PYTHONUTF8='1', NEAR_FORM=digits, **libraries)
        numbers = [int(m[1:]) for m in wanted if m != 'Side']
        r = subprocess.run([sys.executable, '-B', top + '/' + writer, top + '/tree.jsonl', name[:-1], name[-1], top + '/raw', str(lanes), cost,
                            'only=' + '+'.join(map(str, numbers or [-1]))], env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        raw = '%s/raw/KGNS/%s/%s' % (top, edition, name)
        if r.returncode or 'missing leaves 0 ' not in r.stdout:
            stop('the writer stopped: ' + r.stdout[-600:])
        order = {m: i for i, m in enumerate(sorted('M%03d' % i for i in range(int(files) - 1)))}
        first, _, n = exchange.partition(':')
        done = {m: raw for m in wanted}
        for v in '23':
            some = [m for m in wanted if m != 'Side' and exchange != '0' and (first if not n or order[m] < int(n) else '3') == v]
            if some:
                new = top + '/exchanged' + v
                os.makedirs(new)
                r = subprocess.run([sys.executable, '-I', '-B', '%s/exchange/exchange%s.py' % (top, v), new] + ['%s/%s.lean' % (raw, m) for m in some], stdout=subprocess.PIPE, text=True)
                if r.returncode or 'refused 0' not in r.stdout:
                    stop('the exchange stopped: ' + r.stdout[-600:])
                done.update((m, new) for m in some)
        for m in wanted:
            with open('%s/%s.lean' % (done[m], m), 'rb') as f:
                put(f.read(), os.path.join(out, 'KGNS', edition, name, m + '.lean'))
    finally:
        shutil.rmtree(top)


def cubes(name, top):
    """data/cubes.tsv.xz: side, box of the tree, places of the cubes that numpy's routine for AVX-512 rounds the other way (+ up, - down); the writer asks by the box"""
    with open(top + '/tree.jsonl') as f:
        box = {r['path']: ','.join(r['P']) for r in map(json.loads, f)}
    with lzma.open(os.path.join(DATA, 'cubes.tsv.xz'), 'rt') as f, open(top + '/cubes.txt', 'w') as g:
        for line in f:
            s, path, places = line.rstrip('\n').split('\t')
            if s == name:
                g.write(box[path] + '\t' + places + '\n')


def main():
    if len(sys.argv) < 3:
        raise SystemExit(__doc__)
    out, names, table, libraries = sys.argv[1], sys.argv[2:], rows(), None
    if names[0] == 'side':
        e, n = names[1].split('.')
        libraries = ready()
        for line, wanted in split(table[e, n], ['M%03d' % i for i in range(int(table[e, n][0][0]) - 1)] + ['Side']):
            side(e, n, line, wanted, out, names[2] if len(names) > 2 else 1, libraries)
        return
    by, tubes = {}, []
    for m in names:
        p = m.split('.')
        if m.startswith('KGNS.T.') and len(p) == 3:
            tubes.append(p[2])
        elif len(p) == 4 and tuple(p[1:3]) in table and (p[3] == 'Side' or p[3][:1] == 'M' and p[3][1:].isdigit() and 'M%03d' % int(p[3][1:]) == p[3] and int(p[3][1:]) < int(table[p[1], p[2]][0][0]) - 1):
            by.setdefault((p[1], p[2]), []).append(p[3])
        else:
            raise SystemExit('no such module in this folder: ' + m)
    if tubes:
        with tarfile.open(os.path.join(DATA, 'tubes.tar.xz')) as t:
            have = set(t.getnames())
            for n in tubes:
                if 'KGNS/T/%s.lean' % n not in have:
                    raise SystemExit('no such module in this folder: KGNS.T.' + n)
                put(t.extractfile('KGNS/T/%s.lean' % n).read(), os.path.join(out, 'KGNS', 'T', n + '.lean'))
    for (e, n), some in by.items():
        libraries = libraries or ready()
        for line, wanted in split(table[e, n], some):
            if wanted:
                side(e, n, line, wanted, out, 1, libraries)


if __name__ == '__main__':
    main()
