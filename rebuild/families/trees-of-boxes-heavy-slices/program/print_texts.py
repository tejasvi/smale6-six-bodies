#!/usr/bin/env python3
"""Writes the Lean texts of the family G7HT out of tables.

  python3 -I -B print_texts.py MODULE OUT                    one text, at OUT/<MODULE>.lean
  python3 -I -B print_texts.py --all SUMS LANES              every text is made and held against SUMS (module TAB SHA-256); nothing is kept
  python3 -I -B print_texts.py --all SUMS LANES RAW          the same, and RAW gets the lines  module TAB SHA-256 of the text as made

A text is cut into pieces: the lines before the first definition, each definition, each theorem, the empty lines, the last lines. A piece is a form and a list of numbers. The form (data/forms.xz, one
in a line, as a JSON string) is the text of the piece with a mark for every number; where the same number stands more than once the form ends with the list of the places. A table (data/<name>.xz) has
one line for a text:  end of the module name TAB pieces, with ; between them;  a piece is  <number of the form> <numbers>.  A number is written as the difference to the number at the same place of the
last piece with the same form (+7, -7, nothing when it is the same), else in full; every 64th line starts afresh.

A theorem gd<j> that joins several statements into one conjunction is not in the table: `g<j> <n>` stands for it, and the n pieces behind it are the theorems that follow from it. Its statement and
their proofs (gAndL and gAndR in a row) are put together here.
"""
import hashlib
import json
import lzma
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(os.path.dirname(HERE), 'data')
MARK, MOD, TAG, PLACES = '\x01', '\x02', '\x03', '\x04'
BLOCK = 64


def join(form, val):
    """the text of a piece out of its form and its different numbers"""
    f, _, places = form.partition(PLACES)
    q = f.split(MARK)
    v = [val[int(i)] for i in places.split(',')] if places else val
    if len(q) != len(v) + 1:
        raise SystemExit('a damaged table: a form has %d places, %d numbers are there' % (len(q) - 1, len(v)))
    return q[0] + ''.join(a + b for a, b in zip(v, q[1:]))


def conjunction(S):
    out = '(%s)' % S[-1]
    for s in reversed(S[:-1]):
        out = '((%s) && %s)' % (s, out)
    return out


def proof(k, n, gd):
    """the k-th of n parts of the conjunction gd"""
    r = min(k, n - 1)
    t = '(gAndR ' * r + gd + ')' * r
    return '(gAndL %s)' % t if k < n - 1 else t


def number(x, last):
    if x == '':
        return last
    if x[0] in '+-':
        return str(int(last) + int(x))
    return x


class Table:
    def __init__(s, name, forms):
        s.forms = forms
        s.lines = lzma.open(os.path.join(DATA, name + '.xz'), 'rt', encoding='utf-8').read().split('\n')[:-1]
        s.at = {l[:l.index('\t')]: i for i, l in enumerate(s.lines)}

    def pieces(s, line, last):
        """the pieces of a line with their numbers in full; last: the numbers of the last piece of each form"""
        out = []
        for p in line.split('\t')[1].split(';'):
            w = p.split(' ')
            if w[0][0] == 'g':
                out.append((None, w[0][1:], int(w[1])))
                continue
            i = int(w[0])
            v = w[1:]
            if i in last:
                v = [number(a, b) for a, b in zip(v, last[i])]
            last[i] = v
            out.append((i, v, 0))
        return out

    def text(s, name, P):
        mod, tag = 'G7HT_' + name, name.split('_')[0]
        out, k = [], 0
        while k < len(P):
            i, v, n = P[k]
            k += 1
            if i is not None:
                out.append(join(s.forms[i], v))
                continue
            gd = 'gd' + v
            H = [join(s.forms[a], b) for a, b, _ in P[k:k + n]]
            k += n
            S = [h.split(' : ', 1)[1][:-7] for h in H]
            out.append('theorem %s : %s = true := by decide +kernel\n' % (gd, conjunction(S)))
            out += ['%s := %s\n' % (h, proof(j, n, gd)) for j, h in enumerate(H)]
        return ''.join(out).replace(TAG, tag).replace(MOD, mod)

    def one(s, name):
        if name not in s.at:
            raise SystemExit('no such module in the table: G7HT_' + name)
        i = s.at[name]
        last = {}
        for j in range(i - i % BLOCK, i + 1):
            P = s.pieces(s.lines[j], last)
        return s.text(name, P)

    def every(s):
        """all texts of the table"""
        for b in range(0, len(s.lines), BLOCK):
            last = {}
            for l in s.lines[b:b + BLOCK]:
                P = s.pieces(l, last)
                n = l[:l.index('\t')]
                yield 'G7HT_' + n, s.text(n, P)


def forms():
    return [json.loads(l) for l in lzma.open(os.path.join(DATA, 'forms.xz'), 'rt', encoding='utf-8')]


def key(name):
    """names in the order of the tables: runs of digits count as numbers"""
    return [int(x) if x.isdigit() else x for x in re.split(r'(\d+)', name)]


def table_of(name):
    """the table that holds a name: data/tables.tsv has  table TAB number of texts TAB first name TAB last name"""
    for l in open(os.path.join(DATA, 'tables.tsv')):
        t, _, first, last = l.rstrip('\n').split('\t')
        if key(first) <= key(name) <= key(last):
            return t
    raise SystemExit('no table for the module G7HT_' + name)


def share(job):
    name, sums, raw = job
    want = {}
    T = Table(name, forms())
    for l in open(sums):
        a = l.rstrip('\n').split('\t')
        if a[0].startswith('G7HT_') and a[0][5:] in T.at:
            want[a[0]] = a[1]
    ok = bad = none = 0
    rows = []
    for mod, t in T.every():
        h = hashlib.sha256(t.encode()).hexdigest()
        rows.append('%s\t%s\n' % (mod, h))
        if mod not in want:
            none += 1
        elif want[mod] == h:
            ok += 1
        else:
            bad += 1
            print('OTHER TEXT', mod, flush=True)
    return ok, bad, none, ''.join(rows) if raw else ''


def main():
    if sys.argv[1] == '--all':
        import multiprocessing as mp
        sums, lanes = sys.argv[2], int(sys.argv[3])
        raw = sys.argv[4] if len(sys.argv) > 4 else ''
        jobs = [(l.split('\t')[0], sums, raw) for l in open(os.path.join(DATA, 'tables.tsv'))]
        tot = [0, 0, 0]
        out = open(raw, 'w') if raw else None
        with mp.Pool(lanes) as p:
            for r in p.imap_unordered(share, jobs, 1):
                tot = [x + y for x, y in zip(tot, r)]
                if out:
                    out.write(r[3])
        print('texts with the sum of the list %d, with another sum %d, not in the list %d' % tuple(tot))
        raise SystemExit(1 if tot[1] or tot[2] else 0)
    mod, out = sys.argv[1:3]
    if not mod.startswith('G7HT_'):
        raise SystemExit('no name of this family: ' + mod)
    t = Table(table_of(mod[5:]), forms()).one(mod[5:])
    os.makedirs(out, exist_ok=True)
    p = os.path.join(out, mod + '.lean')
    with open('%s.%d' % (p, os.getpid()), 'w') as f:
        f.write(t)
    os.replace('%s.%d' % (p, os.getpid()), p)


if __name__ == '__main__':
    main()
