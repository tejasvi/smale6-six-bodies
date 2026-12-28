"""write_all.py DATA OUT LANES [PATTERN [SUMS]]: writes the texts of all modules whose name fits PATTERN (a regular expression for the whole name; without it all) with LANES processes and compares every SHA-256 with the index.
OUT = - writes no text and only compares. SUMS: a file for the sums of the texts as they were written, module TAB SHA-256."""
import hashlib
import multiprocessing as mp
import os
import re
import sys

import lean_text
import tables as T


def some(a):
    data, out, row, numbers, want = a
    box, r = lean_text.Box(row, numbers, T.shapes(data)), []
    for m, h in want:
        t = box.text(m[len(box.full):]).encode()
        if out != '-':
            p = os.path.join(out, m.replace('.', '/') + '.lean')
            os.makedirs(os.path.dirname(p), exist_ok=True)
            open(p, 'wb').write(t)
        r.append((m, hashlib.sha256(t).hexdigest(), h))
    return r


def jobs(data, out, pattern):
    want = {}
    for m, b, h in T.index(data):
        if re.fullmatch(pattern, m):
            want.setdefault(b, []).append((m, h))
    for b, (row, n) in enumerate(zip(T.boxes(data), T.numbers(data))):
        w = want.get(b, [])
        for i in range(0, len(w), 3):
            yield data, out, row, n, w[i:i + 3]


if __name__ == '__main__':
    data, out, lanes = sys.argv[1], sys.argv[2], int(sys.argv[3])
    good, bad = 0, []
    sums = open(sys.argv[5], 'w') if len(sys.argv) > 5 else None
    with mp.get_context('fork').Pool(lanes) as P:
        for r in P.imap_unordered(some, jobs(data, out, sys.argv[4] if len(sys.argv) > 4 else '.*')):
            for m, s, h in r:
                if s == h:
                    good += 1
                else:
                    bad.append(m)
                if sums:
                    sums.write('%s\t%s\n' % (m, s))
    if sums:
        sums.close()
    print('END', good, 'right', len(bad), 'wrong', bad[:20])
