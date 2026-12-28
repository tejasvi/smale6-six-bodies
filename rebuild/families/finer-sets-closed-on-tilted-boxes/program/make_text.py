#!/usr/bin/env python3
"""make_text.py MODULE OUT : writes the Lean text of one module GP2NB.C.. to OUT/<its path>.lean

data/sets.tsv.xz has a row for each module: name; the first 16 digits of the SHA-256 of its text; name of the set; which printer (a to e); which search
program (a to f) and which kind of processor (v3: AVX2, v4: AVX-512); the setting that closed the side S and the one that closed the side N; the names
under which Lean knows the numbers of the set.  data/lines.xz has the numbers.  The search runs once for each side, the printer makes the text of the two
rows, and the text is written only if it has the right checksum.
A search program is built once, into OUT/.search (or the folder that SEARCH_PROGRAMS names).
The parts of four sets that were cut in many files are kept as texts: data/kept.tsv (module, first 16 digits of the SHA-256, set, first byte, length), data/kept/<set>.xz."""
import hashlib
import lzma
import os
import re
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(os.path.dirname(HERE), 'data')
BASE = ('lean=1 uni=0 uk=0 tube=7 yown=1 sw=1 rsv=.003 top=.97 dep=60 aff=3 verb=2 siz=1 hv=1 hvp=20 crat=.4 mgn=1.03 spv=1 gv=2 lvp=1 mrk=1 mir=1 sq=1'
        ' ocr=.3')
FACE = BASE + ' mgl=1.25 mgh=1.25 mgf=1.25 mgw=1.5 kwn=1 trs=1'


def setting(search, s):
    """options of the search and the tube factor (environment RCM) of a setting"""
    if search == 'a':
        return BASE + (' rdep=16 pbud=20000' if s == '1' else ' trs=1 rdep=20 pbud=40000'), None
    if search == 'b':
        return BASE + ' trs=1 rdep=16 pbud=20000', s
    f = s.split(':')
    return FACE + ' rdep=%s pbud=%s fwt=%s' % tuple(f[1:4]) + (' ' + f[4].replace('+', ' ') if len(f) > 4 else ''), f[0]


def rows(name):
    with lzma.open(os.path.join(DATA, name), 'rt', encoding='utf-8') as f:
        for l in f:
            yield l.rstrip('\n')


def program(x, kind, folder):
    """the search program x for one kind of processor.  search_<x>_<kind>.s.xz is what g++ 15.2.0 made of search_<x>.cpp, fixed_digits.c has the library
    functions whose last digits differ between versions; so every gcc gives the digits of our texts.  The kind v4 needs a processor with AVX-512."""
    if kind == 'v4' and ' avx512dq' not in open('/proc/cpuinfo').read():
        raise SystemExit('this text was made with AVX-512 and needs a processor that has it; nothing is written')
    exe = os.path.join(folder, 'search_%s_%s' % (x, kind))
    if os.path.exists(exe):
        return exe
    os.makedirs(folder, exist_ok=True)
    src = os.path.join(HERE, 'search')
    t = '%s.%d' % (exe, os.getpid())
    with lzma.open(os.path.join(src, 'search_%s_%s.s.xz' % (x, kind))) as a, open(t + '.s', 'wb') as b:
        shutil.copyfileobj(a, b)
    steps = [['gcc', '-O2', '-march=x86-64-v3', '-ffp-contract=off', '-c', '-o', t + '.o', os.path.join(src, 'fixed_digits.c')],
              ['g++', '-fopenmp', '-o', t, t + '.s', t + '.o', '-lm']]
    for c in steps:
        r = subprocess.run(c, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True)
        if r.returncode:
            raise SystemExit('the search program %s was not built:\n%s' % (x, r.stderr[-2000:]))
    os.replace(t, exe)
    for e in ('.s', '.o'):
        if os.path.exists(t + e):
            os.remove(t + e)
    return exe


def write(module, out, text, want):
    if hashlib.sha256(text).hexdigest()[:16] != want:
        raise SystemExit('%s: the text has not the published checksum; nothing is written' % module)
    p = os.path.join(out, *module.split('.')) + '.lean'
    os.makedirs(os.path.dirname(p), exist_ok=True)
    with open('%s.%d' % (p, os.getpid()), 'wb') as g:
        g.write(text)
    os.replace('%s.%d' % (p, os.getpid()), p)
    print(p)


def make(module, out):
    for r in open(os.path.join(DATA, 'kept.tsv')):
        r = r.rstrip('\n').split('\t')
        if r[0] == module:
            with lzma.open(os.path.join(DATA, 'kept', r[2] + '.xz')) as f:
                f.seek(int(r[3]))
                return write(module, out, f.read(int(r[4])), r[1])
    row = next((r.split('\t') for r in rows('sets.tsv.xz') if r.startswith(module + '\t')), None)
    if row is None:
        raise SystemExit('no such module: ' + module)
    mod, want, name, printer, search, kind, s1, s2, home, place = row
    line = next(r for r in rows('lines.xz') if r.startswith(name + ' ')).split(' ', 1)[1]
    exe = program(search, kind, os.environ.get('SEARCH_PROGRAMS') or os.path.join(out, '.search'))
    wd = tempfile.mkdtemp(prefix='set.')
    try:
        env = dict(os.environ, OMP_NUM_THREADS='1', OMP_STACKSIZE='256M', NDIR='384')
        env.pop('RCM', None)
        both = ['%s %s %s\n' % (name, side, line) for side in 'SN']
        open(wd + '/in.txt', 'w').write(''.join(both))
        open(wd + '/none.txt', 'w').close()
        found = ''
        for b, s in zip(both, (s1, s2)):
            o, f = setting(search, s)
            open(wd + '/one.txt', 'w').write(b)
            subprocess.run([exe, os.path.join(DATA, 'charts.txt'), wd + '/none.txt', wd + '/row.tsv', 'cert=' + wd + '/one.txt'] + o.split(), check=True, stdout=subprocess.DEVNULL,
                           stderr=subprocess.DEVNULL, env=dict(env, RCM=f) if f else env)
            found += open(wd + '/row.tsv').read()
        open(wd + '/rows.tsv', 'w').write(found)
        q, k = place.split(' ')
        open(wd + '/names.tsv', 'w').write('\t'.join([name, home] + ['%s.%s%s' % (home, x, k) for x in q]) + '\n')
        pk, ns = module.split('.')[:2]
        subprocess.run([sys.executable, '-I', '-B', os.path.join(HERE, 'text', 'print_%s.py' % printer), 'in.txt', 'rows.tsv', 'src', 'st.tsv', 'jobs.tsv', 'NS=' + ns, 'PK=' + pk, 'CMAX=4',
                        'NP=1', 'DATA=names.tsv'], cwd=wd, check=True, stdout=subprocess.DEVNULL, env=env)
        f = os.path.join(wd, 'src', *module.split('.')) + '.lean'
        write(module, out, open(f, 'rb').read() if os.path.exists(f) else b'', want)
    finally:
        shutil.rmtree(wd, ignore_errors=True)


if __name__ == '__main__':
    if len(sys.argv) != 3:
        raise SystemExit(__doc__)
    make(sys.argv[1], os.path.abspath(sys.argv[2]))
