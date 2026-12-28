#!/usr/bin/env python3
"""Writes the Lean texts of the package EQTU (tubes over boxes of masses).

    print_tubes.py MODULE OUT              one file, to OUT/<path of the module>.lean
    print_tubes.py all OUT LANES           all of them
    print_tubes.py list NAMES OUT LANES    the modules named in the file NAMES, one a line

data/text/ holds the frames of the files, one kind of file behind the other: the Lean text with the name of the tube and the
long lists of numbers taken out.  data/numbers/ holds the coefficients of every tube.  tube_numbers.py makes the lists again.
Needs Python 3.8 or later and the program zstd.  With a C compiler (cc, gcc or clang) it is some ten times faster: the compiled
help program is kept in OUT/.build/, TAYLOR_LIB=FILE names one that was compiled elsewhere."""
import json, os, re, subprocess, sys
from collections import OrderedDict

HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); import tube_numbers as Q
DATA = os.path.join(os.path.dirname(HERE), 'data')
HEAD, OPEN, SHUT, NAME = '\x01', '\x02', '\x03', '\x05'
TUBE = re.compile(r'EQ[A-Z0-9]+z\d+[ab]*')
DEGREE = {'Fl': re.compile(r'xopsG \(imix K\d+ K\d+_lok\) (\d+)\) envR'), 'Gl': re.compile(r'xopsG \(imix K\d+ K\d+_lok\) (\d+)\) envE')}


class Missing(Exception): pass


def unzstd(b=None, path=None):
    p = subprocess.run(['zstd', '-q', '-dc', '--long=27'] + ([path] if path else []), input=b, stdout=subprocess.PIPE)
    if p.returncode: raise OSError('zstd cannot read ' + (path or 'a block'))
    return p.stdout


class Keep(OrderedDict):
    """the last few answers of a function"""
    def __init__(s, make, size): super().__init__(); s.make = make; s.size = size

    def __call__(s, k):
        if k in s: s.move_to_end(k); return s[k]
        v = s[k] = s.make(k)
        if len(s) > s.size: s.popitem(last=False)
        return v


def _table(name): return {l.split('\t')[0]: l.split('\t')[1:] for l in unzstd(path=os.path.join(DATA, name)).decode().split('\n') if l and l[0] != '#'}


table = Keep(_table, 4)


def _part(name):
    d = {}
    for b in unzstd(path=os.path.join(DATA, 'text', name + '.zst')).decode('utf-8').split(HEAD)[1:]: i = b.index('\n'); d[b[:i]] = b[i + 1:]
    return d


part = Keep(_part, 24)


def frame(module):
    w = table('index.tsv.zst').get(module)
    if w is None: raise Missing('no such module here: ' + module)
    return part(w[0])[module]


def _lists(tube):
    """the four lists of the main file as nested coefficient lists"""
    f, at, n = table('tubes.tsv.zst')[tube]
    with open(os.path.join(DATA, 'numbers', f), 'rb') as h: h.seek(int(at)); b = unzstd(h.read(int(n)))
    i = b.index(b'\n'); s = json.loads(b[:i]); return Q.nested(Q.load(b[i + 1:], s[4] if len(s) > 4 else 0), s)


lists = Keep(_lists, 2)


def valuer(build):
    def make(tube): return Q.Values(lists(tube), lib=Q.library(build), **Q.facts(frame('EQTU.' + tube).replace(NAME, tube), frame('EQTU.Chart' + tube).replace(NAME, tube)))
    return Keep(make, 2)


def text_of(module, values):
    tube = TUBE.search(module).group(0); t = frame(module).replace(NAME, tube)
    if OPEN not in t: return t
    p = Q.packed_lists(lists(tube)) if OPEN + 'cenSt' + SHUT in t else {}
    def put(m):
        n = m.group(1)
        if n in p: return p[n]
        V = values(tube); return V.Yl() if n == 'Yl' else getattr(V, n)(int(DEGREE[n].search(t).group(1)))
    return re.sub(OPEN + '(\\w+)' + SHUT, put, t)


def write(module, out, values):
    t = text_of(module, values); f = os.path.join(out, module.replace('.', os.sep) + '.lean'); os.makedirs(os.path.dirname(f), exist_ok=True)
    with open(f + '.new', 'w', encoding='utf-8', newline='\n') as h: h.write(t)
    os.replace(f + '.new', f)


def _job(a):
    names, out = a; v = valuer(os.path.join(out, '.build')); bad = []
    for m in names:
        try: write(m, out, v)
        except (Missing, ValueError, KeyError) as e: bad.append((m, repr(e)))
    return len(names) - len(bad), bad


def main(a):
    if len(a) == 2 and a[0] != 'all':
        try: write(a[0], a[1], valuer(os.path.join(a[1], '.build'))); return 0
        except Missing as e: print(e, file=sys.stderr); return 3
    if len(a) == 3 and a[0] == 'all': names, out, lanes = list(table('index.tsv.zst')), a[1], int(a[2])
    elif len(a) == 4 and a[0] == 'list': names, out, lanes = open(a[1]).read().split(), a[2], int(a[3])
    else: print(__doc__); return 2
    from multiprocessing import Pool
    Q.library(os.path.join(out, '.build')); d = {}
    for m in names: d.setdefault(TUBE.search(m).group(0), []).append(m)
    n = 0; bad = []
    with Pool(lanes) as p:
        for k, b in p.imap_unordered(_job, [(v, out) for _, v in sorted(d.items())]): n += k; bad += b
    for m, e in bad[:20]: print('NOT WRITTEN', m, e)
    print('written', n, 'not written', len(bad)); return 1 if bad else 0


if __name__ == '__main__': sys.exit(main(sys.argv[1:]))
