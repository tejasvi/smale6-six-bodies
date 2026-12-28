"""make.py MODULE OUT: writes the Lean text of MODULE to OUT/<path>.lean (FPK.D.R<row> without a number: all light modules of the row).
Needed texts of other modules are looked for in OUT and then in data/given."""
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(HERE, 'program'))
sys.dont_write_bytecode = True
import certs
import light
import parts

DATA = os.path.join(HERE, 'data')
OUT = None


def path(m):
    return m.replace('.', '/') + '.lean'


def given(ms):
    """texts of other modules; all missing names are told at once"""
    R, miss = {}, []
    for m in ms:
        for d in (OUT, os.path.join(DATA, 'given')):
            f = os.path.join(d, path(m))
            if os.path.isfile(f):
                R[m] = open(f, encoding='utf-8').read()
                break
        else:
            miss.append(m)
    if miss:
        sys.exit('these texts are needed first, write them into %s:\n  %s' % (OUT, '\n  '.join(miss)))
    return R


def table(row):
    f = os.path.join(DATA, 'rows', row + '.tsv.zst')
    if not os.path.isfile(f):
        sys.exit('no fold row ' + row)
    L = subprocess.run(['zstd', '-dcq', f], check=True, capture_output=True, text=True).stdout.split('\n')
    _, crow, z = L[0].split('\t')
    return crow, [int(x) for x in z.split()], {int(j): (c == 'c', q) for j, c, q in (l.split('\t') for l in L[1:] if l)}


def items(q):
    """certificates of a light module in their order: (module, number there)"""
    for run in q.split():
        st, kd, ab = run.rsplit(':', 2)
        a, b = (ab.split('-') * 2)[:2]
        p = 6 if kd == 'KS' else 3
        for n in range(int(a), int(b) + 1):
            yield 'FLW494.%s.%s.M%d' % (kd, st, n // p), n % p


def small(name):
    return dict(l.rstrip('\n').split('\t') for l in open(os.path.join(DATA, name)) if l[0] != '#')


def make(m):
    q = re.fullmatch(r'FPK\.D\.R(\w+)\.M(\d+)', m)
    if q:
        crow, cell, T = table(q[1])
        if int(q[2]) not in T:
            sys.exit('no light module ' + m)
        cut, s = T[int(q[2])]
        I = list(items(s))
        S = {a: certs.certs(t) for a, t in given(sorted({a for a, _ in I})).items()}
        return light.module(m, q[1], cell, [(a, i, S[a][i]) for a, i in I], cut, crow)
    q = re.fullmatch(r'FPK\.C\.R(\w+)', m)
    if q:
        crow, cell, _ = table(q[1])
        return light.cellmodule(q[1], cell)
    q = re.fullmatch(r'FPK\.P\.(R(\w+)_\d+)', m)
    if q:
        rows = (small('light-rows.tsv').get(q[2]) or re.match(r'\d+', q[2])[0]).split()
        K = {}
        for r in rows:
            T = table(r)[2]
            for j in sorted(T):
                for i, c in enumerate(items(T[j][1])):
                    K[c] = ('FPK.D.R%s.M%d' % (r, j), i)
        t = 'E1FR.F2.PT.' + q[1]
        return parts.part(q[1], given([t])[t], rows[0], lambda a, i: K.get((a, i)))
    q = re.fullmatch(r'FPK\.R\.R(\w+)', m)
    if q:
        g = small('grouped-rows.tsv').get(q[1].split('_g')[0])
        t = 'E1FR.F2.Row.R' + q[1]
        return parts.row(q[1], given([t])[t], int(g) if g else None)
    sys.exit('this folder does not write ' + m)


def write(m):
    t = make(m)
    f = os.path.join(OUT, path(m))
    os.makedirs(os.path.dirname(f), exist_ok=True)
    with open(f, 'w', encoding='utf-8') as o:
        o.write(t)


if __name__ == '__main__':
    OUT = os.path.abspath(sys.argv[2])
    q = re.fullmatch(r'FPK\.D\.R(\w+)', sys.argv[1])
    if q:                                              # all light modules of a row
        for j in sorted(table(q[1])[2]):
            write('%s.M%d' % (sys.argv[1], j))
    else:
        write(sys.argv[1])
