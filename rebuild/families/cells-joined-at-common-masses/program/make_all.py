# make_all.py OUT PROCESSES [PACKAGE ..]: writes all texts of the packages named (none named: all of them) to OUT and holds every one against its SHA-256.
# With "-" for OUT the texts are made and compared, nothing is written.
import sys, os, hashlib, itertools
from multiprocessing import Pool
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from inclusion_lists import fill
from tables import index, block


def one(job):
    (t, a, n), rows, out = job; b = block(t, a, n); wrong = []
    for m, s, k, h in rows:
        x = fill(b[s:s + k].decode()).encode()
        if hashlib.sha256(x).hexdigest() != h: wrong.append(m); continue
        if out != '-':
            p = os.path.join(out, m.replace('.', '/') + '.lean'); os.makedirs(os.path.dirname(p), exist_ok=True)
            q = '%s.%d.part' % (p, os.getpid())
            with open(q, 'wb') as f: f.write(x)
            os.replace(q, p)
    return len(rows), wrong


if __name__ == '__main__':
    out, processes, packages = sys.argv[1], int(sys.argv[2]), set(sys.argv[3:]); good, bad = 0, []
    rows = [r for r in index() if not packages or r[0].split('.')[0] in packages]
    jobs = [(b, [(r[0], r[4], r[5], r[6]) for r in g], out) for b, g in itertools.groupby(rows, key=lambda r: (r[1], r[2], r[3]))]
    with Pool(processes) as P:
        for n, w in P.imap_unordered(one, jobs): good += n - len(w); bad += w
    print('%d texts made, %d have the right sum' % (good + len(bad), good)); [print('WRONG', m) for m in bad]
    sys.exit(1 if bad or not good else 0)
