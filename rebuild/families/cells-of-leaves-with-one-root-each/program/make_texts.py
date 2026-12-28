#!/usr/bin/env python3
# make_texts.py DATA OUT WHAT [LANES]      WHAT = a module name, @FILE (one name a line), all, check (no text is written, every sum is compared, OUT/made_sums.tsv) or check@FILE
# data/cells.txt.xz   the tables of the 381 cells, one behind the other, \x02 before each: the leaf files M0, M1, .. (program/tables.py)
# data/texts.txt.xz   the other four files of every cell (Fams, Cell, Hleaf, HleafT) as they are, \x02 module, end of line, text
# data/sums.tsv.xz    module TAB SHA-256 of its text
import hashlib
import lzma
import os
import sys
from concurrent.futures import ProcessPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import tables  # noqa: E402


def unpack(path):
    return lzma.open(path, 'rt', encoding='utf-8', newline='').read()


def write(out, module, text):
    b = text.encode('utf-8')
    if out:
        path = os.path.join(out, module.replace('.', '/') + '.lean')
        os.makedirs(os.path.dirname(path), exist_ok=True)
        with open(path, 'wb') as g:
            g.write(b)
    return module, hashlib.sha256(b).hexdigest()


def one(a):
    """one cell: the stored texts and the leaf files that are wanted"""
    out, cell, texts, table, numbers, fams = a
    r = [write(out, m, t) for m, t in texts]
    if numbers:
        r += [write(out, 'L77RP.%s.%sM%d' % (cell, cell, k), t) for k, t in tables.decode(table, fams, numbers)]
    return r


def main():
    data, out, what = sys.argv[1:4]
    lanes = int(sys.argv[4]) if len(sys.argv) > 4 else 1
    check = what.startswith('check')
    sums = dict(l.split('\t') for l in unpack(os.path.join(data, 'sums.tsv.xz')).split('\n') if l)
    want = set(sums)
    if '@' in what:
        want = {l.strip() for l in open(what.split('@', 1)[1]) if l.strip()}
    elif what not in ('all', 'check'):
        want = {what}
    texts, fams = {}, {}
    for part in unpack(os.path.join(data, 'texts.txt.xz')).split('\x02')[1:]:
        m, t = part.split('\n', 1)
        c = m.split('.')[1]
        if m.endswith('Fams'):
            fams[c] = t
        if m in want:
            texts.setdefault(c, []).append((m, t))
    jobs = []
    for t in unpack(os.path.join(data, 'cells.txt.xz')).split('\x02')[1:]:
        c = t[9:t.index('"', 9)]                        # {"cell":"<name>", ..
        n = [k for k in range(t.count('\n') - 1) if 'L77RP.%s.%sM%d' % (c, c, k) in want]
        x = texts.get(c, [])
        for i in range(0, max(len(n), 1), 4):           # four leaf files at a time
            if n[i:i + 4] or x:
                jobs.append((None if check else out, c, x, t, n[i:i + 4], fams[c]))
                x = []
    right = wrong = 0
    made = open(os.path.join(out, 'made_sums.tsv'), 'w') if check else None
    with ProcessPoolExecutor(lanes) as pool:
        for r in (pool.map(one, jobs) if lanes > 1 else map(one, jobs)):
            for m, s in r:
                if made:
                    made.write('%s\t%s\n' % (m, s))
                if sums.get(m) == s:
                    right += 1
                else:
                    wrong += 1
                    print('OTHER SUM', m, file=sys.stderr)
    if made:
        made.close()
    print('texts right %d, other sum %d, asked for and not in the tables %d' % (right, wrong, len(want) - right - wrong))
    sys.exit(0 if wrong == 0 and right == len(want) else 1)


if __name__ == '__main__':
    main()
