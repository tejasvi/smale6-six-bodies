#!/usr/bin/env python3
"""write.py MODULE [MODULE ..] OUT        writes the texts of these modules below OUT
write.py --all OUT [LANES]              writes all texts
write.py --sums LIST [LANES]            LIST: lines "module TAB SHA-256"; computes the texts of these modules, compares, writes nothing
Four kinds of names: K1OL.<family>.<kind>L<number> (tubes), ..D<number> (their exclusions), ..Kinds and ..DKinds (programs of equations and tests).
The program ptm_numbers must be there: environment variable PTM_NUMBERS, or beside this file (make.sh compiles it)."""
import bisect, collections, hashlib, json, lzma, os, re, sys, zipfile
from multiprocessing import Pool
H = os.path.dirname(os.path.abspath(__file__)); DATA = os.path.join(os.path.dirname(H), 'data'); sys.path.insert(0, H); sys.dont_write_bytecode = True
import tube_tables as T, write_leaf as W, write_light as WL
PROG = os.environ.get('PTM_NUMBERS') or H + '/ptm_numbers'
class Tables:
    def __init__(s):
        s.K = json.loads(lzma.open(DATA + '/kinds.json.xz').read()); s.L = json.loads(lzma.open(DATA + '/light.json.xz').read()); s.ix = collections.defaultdict(list); s.block = (None, None); s.lights = {}
        s.zip = zipfile.ZipFile(DATA + '/leaves.zip')
        for x in sorted(s.zip.namelist()): st, f = x.split('@'); s.ix[st].append(int(f))      # one block: a kind and its first number
    def kinds(s, mod): return s.K['texts'][s.K['modules'][mod]].replace('\x01', mod)
    def leaves(s, st, number):
        v = s.ix[st]; f = v[bisect.bisect_right(v, number) - 1]
        if s.block[0] != (st, f):
            if s.block[1]: s.block[1].close()
            s.block = ((st, f), W.Leaves(T.eight(s.zip.read('%s@%04d' % (st, f))), s.kinds, PROG))
        return s.block[1]
    def names(s):
        o = list(s.K['modules'])
        for st, v in s.ix.items():
            for i, x in enumerate(v): o += ['%sL%04d' % (st, k) for k in s.leaves(st, x).first]
        return o + ['%sD%04d' % (st, int(k)) for st, h in s.L.items() for k in h['files']]
    def texts(s, st, number, want):         # want: L, D or both
        q = re.sub(r'.*\.', '', st); R = [] if 'D' in want else None; v = s.leaves(st, number); o = {}
        if 'L' in want: o['L'] = v.text(number, R)
        elif R is not None: k, n, c = v.first[number]; R += [v.tube(k + i, c) for i in range(n)]
        if 'D' in want:
            if st not in s.lights: s.lights[st] = WL.Lights(s.L[st], s.kinds)
            o['D'] = s.lights[st].text(number, R)
        return o
TB = None
def job(a):
    global TB
    TB = TB or Tables(); (st, number), m, out = a; o = []
    r = {'': TB.kinds(st)} if number is None else TB.texts(st, number, m)
    for k, t in r.items():
        mod = st if number is None else '%s%s%04d' % (st, k, number); b = t.encode()
        if out: p = os.path.join(out, *mod.split('.')) + '.lean'; os.makedirs(os.path.dirname(p), exist_ok=True); open(p, 'wb').write(b)
        o.append((mod, hashlib.sha256(b).hexdigest()))
    return o
def plan(mods):
    J = collections.defaultdict(str)
    for m in mods:
        q = re.fullmatch(r'(K1OL\..*)([LD])(\d{4})', m)
        if q: J[q.group(1), int(q.group(3))] += q.group(2)
        else: J[m, None] = 'K'
    return sorted(J.items(), key=lambda x: (x[0][0], x[0][1] or 0))
def run(jobs, lanes):
    if lanes == 1: yield from (y for j in jobs for y in job(j)); return
    with Pool(lanes) as p:
        for r in p.imap_unordered(job, jobs, 4): yield from r
if __name__ == '__main__':
    a = sys.argv[1:]
    if len(a) < 2: sys.exit(__doc__)
    if a[0] == '--sums':
        S = dict(l.split()[:2] for l in open(a[1]) if l.strip()); n = 0; bad = []
        for m, h in run([(*j, None) for j in plan(S)], int(a[2]) if len(a) > 2 else os.cpu_count()): n += 1; h == S[m] or bad.append(m)
        print('names', len(S), 'written', n, 'same sum', n - len(bad), 'other', len(bad), *bad[:20]); sys.exit(bool(bad) or n != len(S))
    if a[0] == '--all': TB = Tables(); L = TB.names(); TB = None; n = sum(1 for _ in run([(*j, a[1]) for j in plan(L)], int(a[2]) if len(a) > 2 else os.cpu_count())); print(n, 'files')
    else: list(run([(*j, a[-1]) for j in plan(a[:-1])], 1))
