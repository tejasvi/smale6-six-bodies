"""make_tables.py LIST TEXTS OUT LANES [PART PARTS]: reads the tables out of finished texts (LIST = module TAB SHA-256, TEXTS/<module>.lean). For every record of a certificate pack it computes polynomial centre and matrices anew, finds the setting under which all 504 numbers come out, puts the whole text together again from the tables and these numbers and compares it.
OUT/part_<n>.tsv: module TAB SHA-256 TAB skeleton (JSON) TAB numbers TAB WHOLE or what is wrong."""
import collections
import hashlib
import json
import multiprocessing as mp
import re
import sys

import records as R
import tables as T
from fields import pack, unpack

LAST = ['a']


def cut(t, name, mark):
    """the numbers of the list `name` and the text with a mark in their place"""
    i = t.index('noncomputable def %s : List Nat := [' % name)
    i = t.index('[', i) + 1
    e = t.index(']', i)
    n = [int(x) for x in re.findall(r'nat_lit (\d+)', t[i:e])]
    if T.show(n) != t[i:e]:
        raise ValueError('list %s is written otherwise' % name)
    return n, t[:i] + mark + t[e:]


def tables(t):
    w = re.search(r'theorem c0 : (\w+) (\d+) (\d+) (\d+) Ps', t)
    if not w:
        return t, '-', ()
    W0, W1, W2 = (int(x) for x in w.group(2, 3, 4))
    ps, s = cut(t, 'Ps', '\x01')
    ds, s = cut(s, 'Ds', '\x02')
    parents, roots, out, known = [unpack(x, 53, W0) for x in ps], {}, [], []
    if [pack(p, W0) for p in parents] != ps or any(p[0] not in (0, 1) for p in parents):
        raise ValueError('a parent has another form')
    small = W2 <= 80 and not w.group(1).startswith('recOK3')
    degree = 3 if w.group(1) == 'recOK3D3' else 2
    n = 89 if degree == 2 else 137
    for d in ds:
        a, y = unpack(d, n, W1), unpack(d, 432, W2, n * W1)
        if pack(a, W1) | pack(y, W2, n * W1) != d:
            raise ValueError('a record has another form')
        par = parents[a[0]]
        if a[0] not in roots:
            roots[a[0]] = R.parent_root(par)
        P, ask = R.centre(par[0], par[1:3], roots[a[0]], a[1:3], degree)
        if P != a[5:n - 12]:
            raise ValueError('the polynomial centre does not come out')
        full = [v << 40 for v in y] if small else y
        rounded = small or all(v % (1 << 40) == 0 for v in full)
        for x in sorted(R.SIGNS, key=lambda k: k != LAST[0]):
            if R.matrices(x, ask, rounded) == full:
                LAST[0] = x
                break
        else:
            raise ValueError('the matrices do not come out')
        known.append((P, full))
        out.append(' '.join(str(v) for v in [a[0], a[1] - par[1], a[2] - par[2]] + a[3:5] + a[n - 12:]) + ' ' + x + ('u' if small else '4' if rounded else '0'))
    return s, '%d %d %d%s | %s | %s' % (W0, W1, W2, '' if degree == 2 else ' 3', ';'.join(' '.join(str(v) for v in p) for p in parents), ';'.join(out)), known


def one(a):
    m, h, d = a
    b = open('%s/%s.lean' % (d, m), 'rb').read()
    if hashlib.sha256(b).hexdigest() != h:
        return m, h, '', '', 'another text lies there'
    t = b.decode()
    try:
        s, n, known = tables(t)
        u = T.text(s, n, known)
        if u != t:
            raise ValueError('the text does not come out')
        return m, h, json.dumps(s, ensure_ascii=False), n, 'WHOLE'
    except (ValueError, KeyError, ZeroDivisionError, OverflowError) as e:
        return m, h, '', '', type(e).__name__ + ' ' + str(e)


if __name__ == '__main__':
    lst, texts, out, lanes = sys.argv[1:4] + [int(sys.argv[4])]
    k, n = (int(x) for x in sys.argv[5:7]) if len(sys.argv) > 6 else (0, 1)
    L = [l.rstrip('\n').split('\t')[:2] for l in open(lst)][k::n]
    c = collections.Counter()
    with mp.Pool(lanes) as P, open('%s/part_%d.tsv' % (out, k), 'w') as g:
        for r in P.imap_unordered(one, [(m, h, texts) for m, h in L], chunksize=1):
            c[r[4]] += 1
            g.write('\t'.join(r) + '\n')
            g.flush()
            if sum(c.values()) % 500 == 0:
                print(sum(c.values()), dict(c), flush=True)
    print('END', len(L), dict(c), flush=True)
