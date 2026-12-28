#!/usr/bin/env python3
"""make.py MODULE OUT           writes the Lean text of one module of this folder to OUT/<path>.lean
make.py --part NAME OUT       writes one column with all its parts, for instance  --part AL2E3ZPR1E3y02536c0
make.py --list                all modules of the folder, one name a line

Plain Python is enough, and every machine gives the same digits."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); sys.setrecursionlimit(20000)
from texts import Column, column_of, lines


def write(out, module, text):
    p = os.path.join(out, *module.split('.')) + '.lean'; os.makedirs(os.path.dirname(p), exist_ok=True); q = '%s.%d' % (p, os.getpid())
    with open(q, 'w', encoding='utf-8', newline='') as f: f.write(text)
    os.replace(q, p)


def main():
    a = sys.argv[1:]; q = lines()
    if a == ['--list']:
        for c in q: print('\n'.join(Column(q[c]).names))
        return
    whole = a[:1] == ['--part']
    if len(a) != 2 + whole: sys.exit(__doc__)
    name, out = a[-2:]; c = name if name in q else column_of(name)
    if c not in q: sys.exit('%s is not a module of this folder' % name)
    c = Column(q[c])
    if not whole and name not in c.names: sys.exit('%s is not a module of this folder' % name)
    for n in c.names if whole else [name]: write(out, n, c.text(n))


if __name__ == '__main__': main()
