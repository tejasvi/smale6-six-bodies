"""make.py MODULE OUT: writes the Lean text of MODULE to OUT/<path>.lean.  FPK.E.*: computed from the texts of the certificates that it names (looked for in OUT and then in data/given); all others: from template and table."""
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(HERE, 'program'))
sys.dont_write_bytecode = True
import fill
import leaf

DATA = os.path.join(HERE, 'data')


def table(name):
    """line of the table: module, row, place, first program, second import (0 / 1), certificates as runs chart:kits:three numbers:module:first-last"""
    s = subprocess.run(['zstd', '-dcq', os.path.join(DATA, 'leaf-files.tsv.zst')], check=True, capture_output=True, text=True).stdout
    for l in s.split('\n'):
        if l.startswith(name + '\t'):
            return l.split('\t')[1:]
    sys.exit('no such module: ' + name)


def make(name, out):
    row, place, prog, sd, runs = table(name)
    I = []
    for r in runs.split():
        ch, px, kr, km, kc, md, ab = r.split(':')
        a, b = map(int, ab.split('-'))
        I += [('S' if ch == 'S' else int(ch), px, kr, km, kc, md, k) for k in range(a, b + 1)]
    S, miss = {}, []
    for m in sorted({x[5] for x in I}):
        f = [p for p in (os.path.join(d, m.replace('.', '/') + '.lean') for d in (out, os.path.join(DATA, 'given'))) if os.path.isfile(p)]
        if f:
            S[m] = leaf.certs(open(f[0], encoding='utf-8').read())
        else:
            miss.append(m)
    if miss:
        sys.exit('these texts are needed first, write them into %s:\n  %s' % (out, '\n  '.join(miss)))
    return leaf.module(name, row, place, prog, sd == '1', [x + (S[x[5]][x[6]],) for x in I])


if __name__ == '__main__':
    name, out = sys.argv[1], os.path.abspath(sys.argv[2])
    if name.startswith('FPK.E.'):
        fill.write(out, name, make(name, out))
    else:
        sys.argv = ['fill.py', os.path.join(DATA, 'short'), name, out]
        fill.main()
