#!/usr/bin/env python3
"""make_text.py MODULE OUT [all] : writes the Lean text of one module EFLC.. to OUT/<its path>.lean; with "all" also the other files of the same certificate

data/certificates.tsv.xz has a row for each certificate: module; first 16 digits of the SHA-256 of its text; name of the certificate; text maker; search, kind
of processor (v3: AVX2, v4: AVX-512) and setting that closed the side S, the same for the side N; word length; number of parts and seconds for each part, for
the certificates that were divided into several files.  data/parts.tsv.xz: module and first digits of the checksum of these files.  data/lines.xz has the
numbers.  The search runs once for each side, the text maker writes the two rows as Lean text, and the text is written only if it has the right checksum.
A search program is built once, into OUT/.search (or the folder that SEARCH_PROGRAMS names).
Some certificates are kept as texts: data/kept.tsv (module, first 16 digits of the SHA-256, certificate, first byte, length), data/kept/<certificate>.xz."""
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
FIRST = 'lean=1 uni=0 uk=0 tube=7 yown=1 sw=1 rsv=.003 top=.97 dep=60 aff=3 verb=2 siz=1 hv=1 hvp=20 crat=.4 mgn=1.03 spv=1 gv=2 lvp=1 mrk=1 mir=1'
LATER = FIRST + ' sq=1 ocr=.3'
SETTINGS = {'0': '', 'A': 'rdep=16 pbud=20000', 'B': 'trs=1 rdep=16 pbud=20000', 'C': 'rdep=16 pbud=20000 tri=0', 'D': 'trs=1 rdep=20 pbud=40000', 'E': 'trs=1 rdep=22 pbud=80000 tri=0',
            'F': 'trs=1 rdep=22 pbud=60000', 'J': 'trs=1 rdep=24 pbud=60000', 'K': 'rdep=24 pbud=60000', 'G': 'rk=1 trs=1 rdep=32 pbud=300000', 'H': 'rdep=24 pbud=100000 rd=1', 'I': 'rdep=24 pbud=100000 rd=1 tri=0'}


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


def make(module, out, every=False):
    top = re.sub(r'p\d+$', '', module)
    kept = [r.rstrip('\n').split('\t') for r in open(os.path.join(DATA, 'kept.tsv')) if re.sub(r'(p\d+)?\t.*', '', r.rstrip('\n')) == top]
    if kept:
        for m, h, name, first, size in kept:
            if every or m == module:
                with lzma.open(os.path.join(DATA, 'kept', name + '.xz')) as f:
                    f.seek(int(first))
                    write(m, out, f.read(int(size)), h)
        if module not in [r[0] for r in kept]:
            raise SystemExit('no such module: ' + module)
        return
    row = next((r.split('\t') for r in rows('certificates.tsv.xz') if r.startswith(top + '\t')), None)
    want = {row[0]: row[1]} if row else {}
    if row and row[9]:
        want.update(r.split('\t') for r in rows('parts.tsv.xz') if re.sub(r'p\d+\t.*', '', r) == top)
    if module not in want:
        raise SystemExit('no such module: ' + module)
    name, maker, s, n, word, seconds = row[2], row[3], row[4:6], row[6:8], row[8], row[9]
    line = next(r for r in rows('lines.xz') if r.startswith(name + ' ')).split(' ', 1)[1]
    folder = os.environ.get('SEARCH_PROGRAMS') or os.path.join(out, '.search')
    wd = tempfile.mkdtemp(prefix='certificate.')
    try:
        env = dict(os.environ, OMP_NUM_THREADS='1', OMP_STACKSIZE='256M', NDIR='384')
        env.pop('RCM', None)
        both = ['%s %s %s\n' % (name, side, line) for side in 'SN']
        open(wd + '/in.txt', 'w').write(''.join(both))
        open(wd + '/none.txt', 'w').close()
        found = ''
        for b, (which, setting) in zip(both, (s, n)):
            x, kind = which.split('_')
            open(wd + '/one.txt', 'w').write(b)
            subprocess.run([program(x, kind, folder), os.path.join(DATA, 'charts.txt'), wd + '/none.txt', wd + '/row.tsv', 'cert=' + wd + '/one.txt'] + (FIRST if x == 'a' else LATER).split()
                           + SETTINGS[setting].split(), check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, env=env if x == 'a' else dict(env, RCM='1.01'))
            found += open(wd + '/row.tsv').read()
        open(wd + '/rows.tsv', 'w').write(found)
        pk, ns = module.split('.')[:2]
        call = [sys.executable, '-I', '-B', os.path.join(HERE, 'text', 'print_%s.py' % maker), 'in.txt', 'rows.tsv', 'src']
        if maker.startswith('parts'):
            open(wd + '/long.txt', 'w').write(name.rsplit('.', 1)[0] + '\n' if word == '192' else '')
            call += ['list.tsv', ns, seconds]
            env['KIT192'] = 'long.txt'
        else:
            call += ['st.tsv', 'jobs.tsv', 'PK=' + pk, 'NS=' + ns, 'KW=' + word, 'CMAX=4', 'NP=1']
        subprocess.run(call, cwd=wd, check=True, stdout=subprocess.DEVNULL, env=env)
        for m in sorted(want) if every else [module]:
            f = os.path.join(wd, 'src', *m.split('.')) + '.lean'
            write(m, out, open(f, 'rb').read() if os.path.exists(f) else b'', want[m])
    finally:
        shutil.rmtree(wd, ignore_errors=True)


if __name__ == '__main__':
    if len(sys.argv) not in (3, 4) or sys.argv[3:] not in ([], ['all']):
        raise SystemExit(__doc__)
    make(sys.argv[1], os.path.abspath(sys.argv[2]), len(sys.argv) == 4)
