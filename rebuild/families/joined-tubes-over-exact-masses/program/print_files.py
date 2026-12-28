#!/usr/bin/env python3
"""Writes the Lean texts of the packages EQTJ and EQTP.

    print_files.py MODULE OUT              one file, to OUT/<path of the module>.lean
    print_files.py all OUT LANES           all of them
    print_files.py list NAMES OUT LANES    the modules named in the file NAMES, one a line

data/index.tsv.zst says in which part of data/text/ the frame of a module stands.  A frame is the Lean text with two kinds of
long numbers taken out, both are computed again here in whole numbers (places.py):
  a disc      one certified solution of the ten equations at an exact mass: made by Newton's method from a rough start
  a record    the packed polynomials of a tube taken at an exact mass: made from the tube's own text, OUT/EQTU/<tube>.lean
              (or data/tubes/<tube>.lean.zst).  The tubes are files of another package: make them first.
Needs Python 3.9 or later and the program zstd."""
import os, re, subprocess, sys
from collections import OrderedDict
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); import places
if hasattr(sys, 'set_int_max_str_digits'): sys.set_int_max_str_digits(0)
DATA = os.path.join(os.path.dirname(HERE), 'data')
DISC, END, RECORD, HEAD = '\x02', '\x03', '\x04', '\x01'
R_DISC = re.compile(DISC + '([^' + END + ']*)' + END)
R_PLACE = re.compile(r'(?m)^namespace (\S+)$|^def p : EQFJ\.Pt3 := ⟨(.*)⟩$')


class Missing(Exception): pass


def unpack(path):
    p = subprocess.run(['zstd', '-q', '-dc', '--long=27', path], stdout=subprocess.PIPE)
    if p.returncode: raise OSError('zstd cannot read ' + path)
    return p.stdout.decode('utf-8')


class Keep(OrderedDict):
    """the last few answers of a function"""
    def __init__(s, make, size): super().__init__(); s.make = make; s.size = size

    def __call__(s, k):
        if k in s: s.move_to_end(k); return s[k]
        v = s[k] = s.make(k)
        if len(s) > s.size: s.popitem(last=False)
        return v


_index = {}


def index():
    if not _index:
        for l in unpack(os.path.join(DATA, 'index.tsv.zst')).split('\n'):
            if l and l[0] != '#': m, part = l.split('\t'); _index[m] = part
    return _index


def _part(name):
    d = {}
    for b in unpack(os.path.join(DATA, 'text', name + '.zst')).split(HEAD)[1:]: i = b.index('\n'); d[b[:i]] = b[i + 1:]
    return d


part = Keep(_part, 12)


def frame(module):
    if module not in index(): raise Missing('no such module here: ' + module)
    return part(index()[module])[module]


def _masses(module):
    """the exact places (name of the namespace -> p) that a file defines"""
    d = {}; ns = None
    for m in R_PLACE.finditer(frame(module)):
        if m.group(1): ns = m.group(1)
        else: d[ns] = m.group(2)
    return d


masses_of = Keep(_masses, 400)


def fractions(p): return [Fr(int(a), int(b)) for a, b in (x.split(' / ') for x in p.split(', '))]


def tube_reader(out):
    def read(tube):
        f = os.path.join(out, tube.replace('.', os.sep) + '.lean'); g = os.path.join(DATA, 'tubes', tube.split('.')[-1] + '.lean.zst')
        if os.path.exists(f):
            with open(f, encoding='utf-8') as h: return places.Tube(h.read())
        if os.path.exists(g): return places.Tube(unpack(g))
        raise Missing('the text of the tube %s is needed at %s: make that file first' % (tube, f))
    return Keep(read, 6)


def text_of(module, tube):
    t = frame(module)
    if DISC in t:   # the disc stands behind the place of its namespace
        o = []; k = 0; p = None
        for m in re.finditer(r'(?m)^def p : EQFJ\.Pt3 := ⟨(.*)⟩$|' + R_DISC.pattern, t):
            if m.group(1) is not None: p = places.masses(fractions(m.group(1))); continue
            o += [t[k:m.start()], places.disc_from(p, m.group(2))]; k = m.end()
        t = ''.join(o) + t[k:]
    if RECORD in t:
        where = {}
        for i in re.findall(r'(?m)^import (EQTJ\.\S+)$', t):
            if re.search(r'X(G)?\d+[a-z]?$', i): where.update(masses_of(i))
        o = []; k = 0
        for m in re.finditer(RECORD, t):
            h = re.compile(r'⟩\n\ntheorem \w+ : LBPT\.headChk (\S+)F\.T D = true').match(t, m.end()); i = t.rfind('\nopen EQTJ.', 0, m.start()); x = re.compile(r'\nopen (\S+) \(X\)').match(t, i).group(1)
            if x not in where: raise Missing('no place ' + x)
            o += [t[k:m.start()], places.at_mass(tube(h.group(1)), places.masses(fractions(where[x])))]; k = m.end()
        t = ''.join(o) + t[k:]
    return t


def write(module, out, tube):
    t = text_of(module, tube); f = os.path.join(out, module.replace('.', os.sep) + '.lean'); os.makedirs(os.path.dirname(f), exist_ok=True)
    with open(f + '.new', 'w', encoding='utf-8', newline='\n') as h: h.write(t)
    os.replace(f + '.new', f); return f


def _job(a):
    names, out = a; tube = tube_reader(out); bad = []
    for m in names:
        try: write(m, out, tube)
        except (Missing, ValueError) as e: bad.append((m, str(e)))
    return len(names) - len(bad), bad


def order(m):
    """files of one tube stand together, so that its text is read once"""
    t = re.search(r'T_(EQ[A-Z0-9]+z\d+[a-z]?)', m); return (t.group(1) if t else '', re.sub(r'\d+', '#', m), m)


def main(a):
    if len(a) == 2 and a[0] != 'all':
        try: write(a[0], a[1], tube_reader(a[1])); return 0
        except Missing as e: print(e, file=sys.stderr); return 3
    if len(a) == 3 and a[0] == 'all': names, out, lanes = list(index()), a[1], int(a[2])
    elif len(a) == 4 and a[0] == 'list': names, out, lanes = open(a[1]).read().split(), a[2], int(a[3])
    else: print(__doc__); return 2
    from multiprocessing import Pool
    names.sort(key=order); L = [(names[i:i + 12], out) for i in range(0, len(names), 12)]; n = 0; bad = []
    with Pool(lanes) as p:
        for k, b in p.imap_unordered(_job, L): n += k; bad += b
    for m, e in bad[:20]: print('NOT WRITTEN', m, e)
    print('written', n, 'not written', len(bad)); return 1 if bad else 0


if __name__ == '__main__': sys.exit(main(sys.argv[1:]))
