"""write_text.py EXE MODULE OUT [LANES]: writes the Lean text of MODULE to OUT/<path>.lean, out of data/blocks.xz and data/index.tsv. MODULE = all: every module of this folder; MODULE = sums: no texts, only
OUT/sums.tsv (module TAB SHA-256). Every text is compared with its published sum in data/sums.tsv.xz; the end code is 3 when one differs."""
import os, sys, bisect, hashlib, lzma, struct, subprocess
from concurrent.futures import ThreadPoolExecutor
H = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); sys.path.insert(0, H + '/program'); import tables
PR = H + '/program/programs.txt'; I = [l.rstrip('\n').split('\t') for l in open(H + '/data/index.tsv') if l.strip() and l[0] != '#']
def block(i): f = open(H + '/data/blocks.xz', 'rb'); f.seek(int(I[i][1])); L = [int(x) for x in I[i][5].split()]; return struct.pack('<%dI' % (len(L) + 1), len(L), *L) + f.read(int(I[i][2]))
def put(out, r, want, only_sums):
    bad = 0
    for m, t in r:
        b = t.encode(); h = hashlib.sha256(b).hexdigest()
        if h != want.get(m): bad += 1; print(m + ': this text differs from the published one', file=sys.stderr)
        if only_sums: print(m + '\t' + h)
        else: p = '%s/%s.lean' % (out, m.replace('.', '/')); q = '%s.part%d' % (p, os.getpid()); os.makedirs(os.path.dirname(p), exist_ok=True); open(q, 'wb').write(b); os.replace(q, p)
    return bad
def main(exe, module, out, lanes='1', part=None):
    if module in ('all', 'sums') and part is None:
        P = [subprocess.Popen([sys.executable, '-I', '-B', os.path.abspath(__file__), exe, module, out, lanes, str(k)], stdout=subprocess.PIPE) for k in range(int(lanes))]
        with ThreadPoolExecutor(len(P)) as e: S = list(e.map(lambda p: p.communicate()[0].decode(), P))
        if module == 'sums': open(out + '/sums.tsv', 'w').write(''.join(sorted(l for s in S for l in s.splitlines(True))))
        c = [p.returncode for p in P]; sys.exit('a process ended with a fault' if any(x not in (0, 3) for x in c) else 3 if any(c) else 0)
    want = dict(l.rstrip('\n').split('\t') for l in lzma.open(H + '/data/sums.tsv.xz', 'rt')); bad = 0
    if part is not None:
        for i in range(int(part), len(I), int(lanes)): bad += put(out, tables.texts(exe, PR, block(i)), want, module == 'sums')
    else:
        i = bisect.bisect_right([x[0] for x in I], module) - 1; r = tables.texts(exe, PR, block(i), module) if i >= 0 else []
        if not r: sys.exit('no module of this folder: ' + module)
        bad = put(out, r, want, False)
    sys.exit(3 if bad else 0)
main(*sys.argv[1:])
