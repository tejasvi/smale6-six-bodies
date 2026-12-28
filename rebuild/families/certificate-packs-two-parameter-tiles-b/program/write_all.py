"""write_all.py DATA OUT LANES [PATTERN [SUMS]]: writes the texts of all modules whose name fits PATTERN (a regular expression for the whole name; without it all 1,607) with LANES processes and compares every SHA-256 with the index.
OUT = - writes no text and only compares. SUMS: a file for the sums of the texts as they were written, module TAB SHA-256."""
import hashlib
import json
import multiprocessing as mp
import os
import re
import sys

import tables as T


def one(a):
    m, h, s, n, out = a
    t = T.text(json.loads(s), n).encode()
    if out != '-':
        p = os.path.join(out, m.replace('.', '/') + '.lean')
        os.makedirs(os.path.dirname(p), exist_ok=True)
        open(p, 'wb').write(t)
    return m, hashlib.sha256(t).hexdigest(), h


def jobs(data, out, pattern, room):
    books = {}
    for l in T.lines(data + '/index.tsv.zst'):
        m, b, k, h = l.split('\t')
        if re.fullmatch(pattern, m):
            books.setdefault(b, {})[int(k)] = (m, h)
    for b, w in books.items():
        for k, (s, n) in enumerate(zip(T.lines('%s/skeleton_%s.zst' % (data, b)), T.lines('%s/numbers_%s.zst' % (data, b)))):
            if k in w:
                room.acquire()
                yield w[k] + (s, n, out)


if __name__ == '__main__':
    data, out, lanes = sys.argv[1], sys.argv[2], int(sys.argv[3])
    sums = open(sys.argv[5], 'w') if len(sys.argv) > 5 else None
    fork = mp.get_context('fork')
    room, good, bad = fork.Semaphore(4 * lanes), 0, []
    with fork.Pool(lanes) as P:
        for m, s, h in P.imap_unordered(one, jobs(data, out, sys.argv[4] if len(sys.argv) > 4 else '.*', room)):
            room.release()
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
    sys.exit(1 if bad or not good else 0)
