#!/usr/bin/env python3
"""write.py MODULE OUT        writes the text of one module to OUT/<path of the module>.lean
write.py --all OUT LANES     writes all of them, LANES processes
write.py --check LIST LANES  writes all in memory and holds each against LIST (module TAB SHA-256); names of the texts that differ or are missing"""
import sys, os, io, bisect, shutil, hashlib, tarfile, subprocess, multiprocessing as mp
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import charts as S, forms as C, records as R, tables as T
D = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'data'); chart = S.charts(D + '/charts.json')
INDEX = [l.rstrip('\n').split('\t') for l in open(D + '/index.tsv')]


def unpacked(path):
    """a .zst file, by the program zstd or, without it, by Python 3.14's own module"""
    if shutil.which('zstd'): return subprocess.run(['zstd', '-dcq', '--long=27', path], stdout=subprocess.PIPE, check=True).stdout
    from compression import zstd
    return zstd.decompress(open(path, 'rb').read(), options={zstd.DecompressionParameter.window_log_max: 27})


def text(skeleton, kinds, block, i, j):
    """the text of a skeleton whose first record is number i of the block, number j among those with a rectangle"""
    P = R.parts(skeleton); Q = [x for x in P if not isinstance(x, str)]; assert len(Q) == len(kinds); rows = []
    for k, p in enumerate(Q): rows.append(block.record(i + k, j if p.form != 'R' else None)); j += p.form != 'R'
    N = iter(zip(R.computed([(p, r[0], int(s), r[4]) for p, r, s in zip(Q, rows, kinds)], chart), rows)); o = []
    for p in P:
        if isinstance(p, str): o.append(p); continue
        num, (_, r, ell, d, _) = next(N); H = [u + v for u, v in zip(C.half_widths(num[0], r, p.h), d)] if p.form != 'R' else None; o.append(R.filled(p, R.strings(p, num, r, H, ell)))
    return ''.join(o)


def texts(block, only=None):
    """(name, text) of a block"""
    B = T.Block('%s/records/%s.xz' % (D, block)); z = unpacked('%s/skeletons/%s.tar.zst' % (D, block)); i = j = 0
    with tarfile.open(fileobj=io.BytesIO(z)) as F:
        for m, kinds, f in zip(B.names, B.kinds, F):
            assert f.name == m.replace('.', '/') + '.lean'; s = F.extractfile(f).read().decode() if only in (None, m) or kinds else ''; n = sum(1 for p in R.parts(s) if not isinstance(p, str) and p.form != 'R') if kinds else 0
            if only in (None, m): yield m, text(s, kinds, B, i, j) if kinds else s
            if only == m: return
            i += len(kinds); j += n


def put(m, t, out):
    f = '%s/%s.lean' % (out, m.replace('.', '/')); os.makedirs(os.path.dirname(f), exist_ok=True); g = '%s.%d' % (f, os.getpid())
    with open(g, 'w') as o: o.write(t)
    os.replace(g, f)


def job(a):
    b, out = a; o = []
    for m, t in texts(b): put(m, t, out) if out else o.append((m, hashlib.sha256(t.encode()).hexdigest()))
    return o


def main():
    a = sys.argv[1:]
    if len(a) == 2 and a[0][:2] != '--':
        k = bisect.bisect_right([x[1] for x in INDEX], a[0]) - 1; X = list(texts(INDEX[k][0], a[0])) if k >= 0 else []
        if not X: sys.exit('no module of this folder: ' + a[0])
        put(*X[0], a[1]); return
    if len(a) != 3 or a[0] not in ('--all', '--check'): sys.exit(__doc__)
    with mp.get_context('fork').Pool(int(a[2])) as P:
        L = P.imap_unordered(job, [(x[0], a[1] if a[0] == '--all' else None) for x in sorted(INDEX, key=lambda x: -int(x[3]))])
        if a[0] == '--all': print('texts', sum(1 for _ in L), 'blocks'); return
        W = dict(l.split()[:2] for l in open(a[1])); good = bad = 0; s = []
        for o in L:
            for m, h in o:
                if W.pop(m, None) == h: good += 1
                else: bad += 1; s.append(m)
        print('right', good, 'different', bad, 'in the list and not written', len(W), sorted(s)[:20])


if __name__ == '__main__': main()
