#!/usr/bin/env python3
"""test.py [FOLDER]: the planted changes. Every line of CASES.tsv changes one thing in Base.lean; the changed text is compiled (Lean alone, no Mathlib), both programs make the two
sums, and each sum has to stay (=) or to change (x) against that of Base.lean, as the line says. The two programs have to give the same sums every time.
Needs `lean` in the PATH and a C++ compiler. Writes into FOLDER, or into a new temporary folder. Last line: ALL n CASES AS EXPECTED."""
import os, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
here = os.path.dirname(os.path.abspath(__file__)); prog = os.path.join(here, '..', 'program')
out = os.path.abspath(sys.argv[1]) if len(sys.argv) > 1 else tempfile.mkdtemp(); os.makedirs(out, exist_ok=True)
def run(*a, **k): return subprocess.run(a, capture_output=True, text=True, **k)
r = run('c++', '-O2', '-std=c++17', '-pthread', '-o', out + '/content_sums', prog + '/main.cpp', prog + '/content_sums.cpp')
if r.returncode: sys.exit(r.stderr)
base = open(here + '/Base.lean', encoding='utf-8').read()
cases = [l.rstrip('\n').split('\t') for l in open(here + '/CASES.tsv', encoding='utf-8') if l.strip() and l[0] != '#']
def make(i, before, after, other):
    text = base; before, after = (x.replace('\\n', '\n') for x in (before, after))
    if other == 'top': text = 'import Lean.Data.Json\n' + text
    elif before:
        if text.count(before) != 1: return 'the words before stand %d times in Base.lean' % text.count(before)
        text = text.replace(before, after)
    if other == 'u=v': text = text.replace('Type u', 'Type v')
    name = 'Other' if other == 'module' else 'Planted'
    d = out + '/%s%d' % ('another_folder/' if other == 'folder' else 'c', i); os.makedirs(d, exist_ok=True); open(d + '/' + name + '.lean', 'w', encoding='utf-8').write(text)
    r = run('lean', '-DElab.async=' + ('true' if other == 'async' else 'false'), '-R', d, '-o', d + '/' + name + '.olean', d + '/' + name + '.lean')
    if r.returncode: return 'does not compile: ' + r.stdout[:300] + r.stderr[:300]
    a = run(out + '/content_sums', d + '/' + name + '.olean').stdout.split('\t')[1:3]; b = run('lean', '--run', prog + '/ContentSums.lean', d + '/' + name + '.olean').stdout.strip().split('\t')[1:3]
    return a if a == b and len(a) == 2 else 'the two programs differ: %s %s' % (a, b)
with ThreadPoolExecutor(int(os.environ.get('JOBS', '4'))) as pool:
    first = pool.submit(make, 0, '', '', '-'); jobs = [pool.submit(make, i + 1, *c[1:4]) for i, c in enumerate(cases)]
    zero = first.result()
    if isinstance(zero, str): sys.exit('Base.lean: ' + zero)
    bad = 0
    for c, j in zip(cases, jobs):
        s = j.result()
        if isinstance(s, str): bad += 1; print('WRONG ', c[0] + ':', s); continue
        got = ['=' if x == y else 'x' for x, y in zip(s, zero)]; good = got == c[4:6]; bad += not good
        print('ok    ' if good else 'WRONG ', c[0] + ': content', got[0], 'statements', got[1], '' if good else '(expected %s %s)' % tuple(c[4:6]))
print('ALL %d CASES AS EXPECTED' % len(cases) if not bad else '%d OF %d CASES NOT AS EXPECTED' % (bad, len(cases))); sys.exit(1 if bad else 0)
