"""write_all.py DATA OUT LANES [PATTERN [SUMS]]: writes the texts of all modules whose name fits PATTERN (a regular expression for the whole name; without it all) with LANES processes and compares every SHA-256 with the index.
OUT = - writes no text and only compares. SUMS: a file for the sums of the texts as they were written, module TAB SHA-256."""
import hashlib
import multiprocessing as mp
import os
import re
import sys

import tables as T

READY = {}


def one(a):
    data, out, m, line, h = a
    if data not in READY:
        READY[data] = T.Texts(data)
    t = (T.whole(data, m) if line is None else READY[data].bundle(line)).encode()
    if out != '-':
        p = os.path.join(out, m.replace('.', '/') + '.lean')
        os.makedirs(os.path.dirname(p), exist_ok=True)
        open(p, 'wb').write(t)
    return m, hashlib.sha256(t).hexdigest(), h


def jobs(data, out, pattern):
    want = {}
    for m, table, n, h in T.index(data):
        if re.fullmatch(pattern, m):
            if n == '-':
                yield data, out, m, None, h
            else:
                want.setdefault(table, {})[int(n)] = m, h
    for table, w in want.items():
        for n, l in enumerate(T.lines(data, table)):
            if n in w:
                yield data, out, w[n][0], l, w[n][1]


if __name__ == '__main__':
    data, out, lanes = sys.argv[1], sys.argv[2], int(sys.argv[3])
    good, bad = 0, []
    sums = open(sys.argv[5], 'w') if len(sys.argv) > 5 else None
    T.N.trial_or_stop()
    with mp.get_context('fork').Pool(lanes) as P:
        for m, s, h in P.imap_unordered(one, jobs(data, out, sys.argv[4] if len(sys.argv) > 4 else '.*')):
            if s == h:
                good += 1
            else:
                bad.append(m)
            if sums:
                sums.write('%s\t%s\n' % (m, s))
            if (good + len(bad)) % 1000 == 0:
                print(good, 'right', len(bad), 'wrong', flush=True)
    if sums:
        sums.close()
    print('END', good, 'right', len(bad), 'wrong', bad[:20])
