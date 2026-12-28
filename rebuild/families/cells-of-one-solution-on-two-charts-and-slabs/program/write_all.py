"""write_all.py DATA OUT LANES [PATTERN [SUMS]]: writes the texts of all modules whose name fits PATTERN (a regular expression for the whole name; without it all) with LANES processes and compares every SHA-256 with the index.
OUT = - writes no text and only compares. SUMS: a file for the sums of the texts as they were written, module TAB SHA-256."""
import hashlib
import multiprocessing as mp
import os
import re
import sys

import tables as T


def some(a):
    data, out, L = a
    r = []
    for (m, h, s, c), t in zip(L, T.texts(data, [(m, s, c) for m, h, s, c in L])):
        if out != '-':
            p = os.path.join(out, m.replace('.', '/') + '.lean')
            os.makedirs(os.path.dirname(p), exist_ok=True)
            open(p, 'wb').write(t)
        r.append((m, hashlib.sha256(t).hexdigest(), h))
    return r


def jobs(data, out, pattern, room):
    books = {}
    for l in T.lines(data + '/index.tsv.zst'):
        m, b, k, h = l.decode().split('\t')
        if re.fullmatch(pattern, m):
            books.setdefault(b, {})[int(k)] = (m, h)
    L = []
    for b, w in books.items():
        for k, (s, c) in enumerate(zip(T.lines('%s/text_%s.zst' % (data, b)), T.lines('%s/cells_%s.zst' % (data, b)))):
            if k in w:
                L.append(w[k] + (s, c))
                if len(L) == 16:
                    room.acquire()
                    yield data, out, L
                    L = []
    if L:
        room.acquire()
        yield data, out, L


if __name__ == '__main__':
    data, out, lanes = sys.argv[1], sys.argv[2], int(sys.argv[3])
    sums = open(sys.argv[5], 'w') if len(sys.argv) > 5 else None
    T.cells_program()
    fork = mp.get_context('fork')
    room, good, bad, said = fork.Semaphore(4 * lanes), 0, [], 0
    with fork.Pool(lanes) as P:
        for r in P.imap_unordered(some, jobs(data, out, sys.argv[4] if len(sys.argv) > 4 else '.*', room)):
            room.release()
            for m, s, h in r:
                if s == h:
                    good += 1
                else:
                    bad.append(m)
                if sums:
                    sums.write('%s\t%s\n' % (m, s))
            if good + len(bad) - said >= 2000:
                said = good + len(bad)
                print(good, 'right', len(bad), 'wrong', flush=True)
    print('END', good, 'right', len(bad), 'wrong', bad[:20])
