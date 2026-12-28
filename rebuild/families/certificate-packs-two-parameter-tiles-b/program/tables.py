"""tables.py: how a text is put together from its tables, and how the tables are laid down.
data/index.tsv.zst        module TAB book TAB line in the book TAB SHA-256 of the text
data/skeleton_<book>.zst  one text a line (JSON string); in a certificate pack the two lists of long numbers are cut out (marks U+0001 and U+0002)
data/numbers_<book>.zst   the same line: '-' for a text without cut-out numbers, else   W0 W1 W2 (and 3 for centres of degree 3) | parents | records
     parent   53 whole numbers: chart, centre (2), half widths (2), root (6 + 6), slopes (24), radii (12), unit 2^-80
     record   parent, centre (2, as differences to the parent's), half widths (2), radii (12), sign: setting a or c, matrices rounded 4 or not 0 or packed in units of 2^40 u"""
import json
import subprocess
import sys

import records as R
from fields import pack

if hasattr(sys, 'set_int_max_str_digits'):
    sys.set_int_max_str_digits(0)           # the packed numbers have up to 17,000 digits


def lines(path, want=None):
    """the lines of a packed table, or only line number want"""
    z = subprocess.Popen(['zstd', '-dcq', '--long=27', path], stdout=subprocess.PIPE)
    for n, b in enumerate(z.stdout):
        if want is None or n == want:
            yield b.decode().rstrip('\n')
            if want is not None:
                z.kill()
                break
    z.stdout.close()
    z.wait()


def show(nums):
    return '\n  ' + ',\n  '.join('nat_lit %d' % x for x in nums)


def record_number(par, X0, r, W1, W2, known=None, degree=2):
    """the packed number of one record out of its line in the table (known: polynomial centre and matrices, when they are computed already)"""
    a = r.split(' ')
    v = [int(x) for x in a[:17]]
    pc, sign = [par[1] + v[1], par[2] + v[2]], a[17]
    if known:
        P, Y = known
    else:
        P, ask = R.centre(par[0], par[1:3], X0, pc, degree)
        Y = R.matrices(sign[0], ask, sign[1] != '0')
    if sign[1] == 'u':
        Y = [y >> 40 for y in Y]
    return pack([v[0]] + pc + v[3:5] + P + v[5:17], W1) | pack(Y, W2, (17 + len(P)) * W1)


def text(skeleton, numbers, known=()):
    if numbers == '-':
        return skeleton
    w, ps, rs = numbers.split(' | ')
    W0, W1, W2, degree = [int(x) for x in w.split(' ')] + ([2] if w.count(' ') == 2 else [])
    parents = [[int(x) for x in p.split(' ')] for p in ps.split(';')]
    roots, ds = {}, []
    for i, r in enumerate(rs.split(';')):
        k = int(r.split(' ', 1)[0])
        if k not in roots:
            roots[k] = None if known else R.parent_root(parents[k])
        ds.append(record_number(parents[k], roots[k], r, W1, W2, known[i] if known else None, degree))
    return skeleton.replace('\x01', show([pack(p, W0) for p in parents])).replace('\x02', show(ds))


def from_books(data, book, line):
    s = json.loads(next(lines('%s/skeleton_%s.zst' % (data, book), line)))
    return text(s, next(lines('%s/numbers_%s.zst' % (data, book), line)))
