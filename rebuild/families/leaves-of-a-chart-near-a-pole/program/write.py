#!/usr/bin/env python3
"""write.py MODULE [MODULE ..] OUT        writes the texts of these modules (names PoleY.<pack>.<P or N><sheet>.M<number>) below OUT
write.py --all OUT [LANES]              writes all texts
write.py --sums LIST [LANES]            LIST: lines "module TAB SHA-256"; computes the texts of these modules, compares, writes nothing
The program chart_numbers must be there: environment variable CHART_NUMBERS, or beside this file (make.sh compiles it)."""
import collections, hashlib, os, sys, zipfile
from multiprocessing import Pool
H = os.path.dirname(os.path.abspath(__file__)); DATA = os.path.join(os.path.dirname(H), 'data'); sys.path.insert(0, H); sys.dont_write_bytecode = True
if hasattr(sys, 'set_int_max_str_digits'): sys.set_int_max_str_digits(0)
import leaf_texts as L
PROG = os.environ.get('CHART_NUMBERS') or H + '/chart_numbers'; Z = ASK = None
def sheets(): return zipfile.ZipFile(DATA + '/leaves.zip')
def job(a):
    """all wanted files of one sheet"""
    global Z, ASK
    Z = Z or sheets(); ASK = ASK or L.Numbers(PROG, DATA + '/charts.txt'); st, want, out = a; S = L.Sheet(Z.read(st), ASK); o = []
    for k in (sorted(S.first) if want is None else want):
        if k not in S.first: raise SystemExit('no such module: %s.M%s' % (st, k))
        m = '%s.M%s' % (st, k); b = S.text(k).encode()
        if out: p = os.path.join(out, *m.split('.')) + '.lean'; os.makedirs(os.path.dirname(p), exist_ok=True); open(p, 'wb').write(b)
        o.append((m, hashlib.sha256(b).hexdigest()))
    return o
def plan(mods):
    J = collections.defaultdict(list)
    for m in mods: s, k = m.rsplit('.M', 1); J[s].append(k)
    return sorted(J.items())
def run(jobs, lanes):
    if lanes == 1: yield from (y for j in jobs for y in job(j)); return
    with Pool(lanes) as p:
        for r in p.imap_unordered(job, jobs): yield from r
if __name__ == '__main__':
    a = sys.argv[1:]
    if len(a) < 2: sys.exit(__doc__)
    if a[0] == '--sums':
        S = dict(l.split()[:2] for l in open(a[1]) if l.strip()); n = 0; bad = []
        for m, h in run([(s, k, None) for s, k in plan(S)], int(a[2]) if len(a) > 2 else os.cpu_count()): n += 1; h == S[m] or bad.append(m)
        print('names', len(S), 'written', n, 'same sum', n - len(bad), 'other', len(bad), *bad[:20]); sys.exit(bool(bad) or n != len(S))
    if a[0] == '--all': print(sum(1 for _ in run([(s, None, a[1]) for s in sorted(sheets().namelist())], int(a[2]) if len(a) > 2 else os.cpu_count())), 'files')
    else: list(run([(s, k, a[-1]) for s, k in plan(a[:-1])], 1))
