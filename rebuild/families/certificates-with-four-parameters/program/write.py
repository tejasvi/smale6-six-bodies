#!/usr/bin/env python3
"""write.py MODULE [MODULE ..] OUT        writes the texts of these modules (names I23PL.<unit>.L<number>) below OUT
write.py --all OUT [LANES]              writes all texts
write.py --sums LIST [LANES]            LIST: lines "module TAB SHA-256"; computes the texts of these modules, compares, writes nothing"""
import collections, hashlib, os, sys, zipfile
from multiprocessing import Pool
H = os.path.dirname(os.path.abspath(__file__)); DATA = os.path.join(os.path.dirname(H), 'data'); sys.path.insert(0, H); sys.dont_write_bytecode = True
import root_numbers as R, tube_texts as T
Z = S = None
def units(): return zipfile.ZipFile(DATA + '/units.zip')
def job(a):
    """wanted files of one unit (None = all)"""
    global Z, S
    Z = Z or units(); S = S or R.systems(DATA + '/chart_rows.txt'); u, want, out = a; U = T.Unit(Z.read(u), S); o = []
    for k in (sorted(U.first) if want is None else want):
        if k not in U.first: raise SystemExit('no such module: I23PL.%s.L%s' % (u, k))
        m = 'I23PL.%s.L%s' % (u, k); b = U.text(k).encode()
        if out: p = os.path.join(out, *m.split('.')) + '.lean'; os.makedirs(os.path.dirname(p), exist_ok=True); open(p, 'wb').write(b)
        o.append((m, hashlib.sha256(b).hexdigest()))
    return o
def plan(mods):
    J = collections.defaultdict(list)
    for m in mods: _, u, k = m.split('.'); J[u].append(k[1:])
    return [(u, v[i:i + 40]) for u, v in sorted(J.items()) for i in range(0, len(v), 40)]
def run(jobs, lanes):
    if lanes == 1: yield from (y for j in jobs for y in job(j)); return
    with Pool(lanes) as p:
        for r in p.imap_unordered(job, jobs): yield from r
if __name__ == '__main__':
    a = sys.argv[1:]
    if len(a) < 2: sys.exit(__doc__)
    if a[0] == '--sums':
        W = dict(l.split()[:2] for l in open(a[1]) if l.strip()); n = 0; bad = []
        for m, h in run([(u, k, None) for u, k in plan(W)], int(a[2]) if len(a) > 2 else os.cpu_count()): n += 1; h == W[m] or bad.append(m)
        print('names', len(W), 'written', n, 'same sum', n - len(bad), 'other', len(bad), *bad[:20]); sys.exit(bool(bad) or n != len(W))
    if a[0] == '--all': print(sum(1 for _ in run([(u, None, a[1]) for u in sorted(units().namelist())], int(a[2]) if len(a) > 2 else os.cpu_count())), 'files')
    else: list(run([(u, k, a[-1]) for u, k in plan(a[:-1])], 1))
