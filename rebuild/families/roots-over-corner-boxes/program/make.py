"""make.py: writes Lean texts of the family WDL1.R6P from the tables in data/.

    make.py MODULE OUT                   one text
    make.py --light OUT LANES            all texts but the certificate files
    make.py --all OUT LANES [K/N]        all texts of the tables (K/N: share K of N, every N-th root; the shares are numbered 0 to N-1)
    make.py --list LIST OUT LANES        the modules of a list, one a line

The table has 64 files; the file of a root is the CRC-32 of its name modulo 64.  The certificates are computed by certificate.py in a process of its own, one for each order of
the steps in the linear systems (linear.py).  NEWTON, RADIUS and SECOND name the three helper programs, LINEAR the compiled linear.c (make.sh compiles them)."""
import json
import os
import re
import subprocess
import sys
import zlib

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
DATA = os.path.join(HERE, '..', 'data')
FORM = {'H': 1, 'S': 0}                 # as numpy's library works on processors with AVX2, with AVX-512


def worker(form):
    """one job a line: [chart, digits, [[centre, half widths], ..], {place: [bits, [twelve numbers]]}]; answers a line 'width number' a certificate"""
    import collections
    import certificate as C
    import linear
    linear.form = form
    charts = collections.OrderedDict()
    for l in sys.stdin:
        tag, digits, boxes, starts = json.loads(l)
        if tag not in charts:
            charts[tag] = C.Chart('%s/charts/%s.lean' % (DATA, tag))
            if len(charts) > 3:
                charts.popitem(last=False)[1].stop()
        charts.move_to_end(tag)
        prev = None
        for i, (pc, h) in enumerate(boxes):
            if str(i) in starts:                         # a rough start of its own
                b, g = starts[str(i)]
                s = [complex(g[j] / (1 << b), g[6 + j] / (1 << b)) for j in range(6)]
            else:                                        # along the slope of the certificate before
                x, v, p = prev
                d = [(pc[t] - p[t]) / C.SC for t in range(3)]
                s = [complex(x[j]) + complex(sum(v[j][t] * d[t] for t in range(3)) / C.SC, sum(v[6 + j][t] * d[t] for t in range(3)) / C.SC) for j in range(6)]
            D, X = C.certificate(charts[tag], pc, h, s, digits)
            prev = X, D['V'], pc
            sys.stdout.write('%d %x\n' % C.pack(D))
        sys.stdout.flush()


class Certs:
    def __init__(self):
        self.p = {}

    def __call__(self, m, c, tag, boxes):
        k = c['kernel']
        if k not in self.p:
            env = dict(os.environ, OPENBLAS_NUM_THREADS='1', OMP_NUM_THREADS='1')
            self.p[k] = subprocess.Popen([sys.executable, '-B', os.path.abspath(__file__), '--worker', str(FORM[k])], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, env=env)
        p = self.p[k]
        p.stdin.write(json.dumps([tag, c['digits'], boxes, c['starts']]) + '\n')
        p.stdin.flush()
        out = []
        for _ in boxes:
            w, x = p.stdout.readline().split()
            out.append((int(w), int(x, 16)))
        return out


def base_of(m):
    """name of the root in the name of a module"""
    b = m.split('.', 3)[3]
    return b if m.split('.')[2] in ('RG', 'RS') else b.rsplit('_', 1)[0]


def lines(q):
    p = subprocess.Popen(['zstd', '-dcq', '%s/roots/%02d.zst' % (DATA, q)], stdout=subprocess.PIPE)
    for l in p.stdout:
        yield l.decode()
    p.wait()


def put(out, m, t):
    f = os.path.join(out, *m.split('.')) + '.lean'
    os.makedirs(os.path.dirname(f), exist_ok=True)
    with open(f, 'w', encoding='utf-8', newline='') as g:
        g.write(t)


def part(a):
    """the texts of one file of the table: want = None (all) or a set of modules"""
    import records
    import texts
    q, out, want, light, k, n = a
    bases = None if want is None else {base_of(m) for m in want}
    L = [l for i, l in enumerate(lines(q)) if i % n == k and (bases is None or re.search('"base":"([^"]+)"', l).group(1) in bases)]
    L.sort(key=lambda l: re.search('"tag":"([^"]+)"', l).group(1))
    certs, done = None if light else Certs(), []
    for l in L:
        for m, t in texts.texts(records.line_in(l), certs, want):
            put(out, m, t)
            done.append(m)
    return done


def main():
    a = sys.argv[1:]
    if a[0] == '--worker':
        return worker(int(a[1]))
    if a[0] in ('--all', '--light', '--list'):
        import multiprocessing as mp
        want = None
        if a[0] == '--list':
            want = {l.strip() for l in open(a.pop(1)) if l.strip()}
        out, lanes = a[1], int(a[2])
        k, n = map(int, a[3].split('/')) if len(a) > 3 else (0, 1)
        if not 0 <= k < n:
            sys.exit('share %d/%d: the shares are numbered 0/%d to %d/%d' % (k, n, n, n - 1, n))
        r = max(1, -(-lanes // 64))
        jobs = [(q, out, None if want is None else {m for m in want if zlib.crc32(base_of(m).encode()) % 64 == q}, a[0] == '--light', k + n * j, n * r) for q in range(64) for j in range(r)]
        with mp.get_context('fork').Pool(lanes) as p:
            done = [m for d in p.imap_unordered(part, [j for j in jobs if j[2] is None or j[2]], 1) for m in d]
        print(len(done), 'texts')
        left = sorted((want or set()) - set(done))
    else:
        m, out = a[:2]
        left = [m] if len(m.split('.', 3)) < 4 or m not in part((zlib.crc32(base_of(m).encode()) % 64, out, {m}, False, 0, 1)) else []
    if left:
        sys.exit('not in the tables: ' + ' '.join(left[:5]))


if __name__ == '__main__':
    main()
