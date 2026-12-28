#!/usr/bin/env python3.14
# pack_tables.py a PARTS NAMES WORK PROCESSES | b WORK TABLES PROCESSES [LEVEL] | c TABLES OUT [BYTES] : the parts that make_tables wrote -> tables of SIZE modules, sorted by name (python 3.14 with compression.zstd)
# a: every part is read once and its records go to WORK/p<table>/ ; b: every table is put together and packed (level 19, window 2^27); whole numbers of 10 and more digits leave the bodies: a byte 0x0a + n stays (n = bytes of the number, 4 to 21), the number itself goes into a part of its own
import sys, os, bisect, glob, multiprocessing as mp, struct, re
import compression.zstd as Z
SIZE = int(os.environ.get('SIZE', '1500'))
def firsts(names): N = sorted(l.split('\t')[0].strip() for l in open(names) if l.strip()); return N, [N[i] for i in range(0, len(N), SIZE)]
class Src:
    def __init__(s, f): s.f = Z.open(f, 'rb')
    def take(s, n):
        b = s.f.read(n)
        if len(b) != n: raise IOError('cut off')
        return b
def one_part(a):
    base, names, W = a; N, F = firsts(names); have = set(N); S = [Src(base + e + '.zst') for e in ('.body', '.x', '.dy', '.esc')]; buf = {}; cnt = {}; n = skipped = 0; tag = os.path.basename(base)
    def flush(p):
        d = '%s/p%04d' % (W, p); os.makedirs(d, exist_ok=True); k = cnt.get(p, 0); cnt[p] = k + 1; open('%s/%s.%d' % (d, tag, k), 'wb').write(Z.compress(b''.join(buf.pop(p)[1]), level=1))
    end = False
    for l in open(base + '.idx'):
        f = l.rstrip('\n').split('\t')
        if f[0] == '#END': end = f[1:] ; break
        q = [int(x) for x in f[2:6]]; r = [s.take(k) for s, k in zip(S, q)]; n += 1
        if f[0] not in have: skipped += 1; continue
        p = bisect.bisect_right(F, f[0]) - 1; h = f[0].encode(); b = buf.setdefault(p, [0, []]); b[1] += [struct.pack('<5I', len(h), *q), h] + r; b[0] += sum(q)
        if b[0] > 1500000: flush(p)
    for p in list(buf): flush(p)
    return base, n, skipped, end
NUM = re.compile(rb'[1-9][0-9]{9,48}(?![0-9])'); LISTS = re.compile(rb'^noncomputable def (c[0-9]+) : List CT := \x01[Cc]\x02', re.M); CEN = re.compile(rb'^import (MixTMCensus\S+)', re.M)
def out(b):
    d = []
    def f(m):
        v = int(m.group(0)); n = (v.bit_length() + 7) // 8; d.append(v.to_bytes(n, 'little')); return bytes((10 + n,)) if n != 3 else m.group(0)
    return re.sub(rb'(?<![0-9])[1-9][0-9]{9,48}(?![0-9])', f, b), b''.join(d)
def table(a):
    d, dst, level = a; R = {}
    for f in sorted(glob.glob(d + '/*')):
        b = Z.decompress(open(f, 'rb').read()); i = 0
        while i < len(b):
            h, *q = struct.unpack_from('<5I', b, i); i += 20; nm = b[i:i + h].decode(); i += h; r = []
            for k in q: r.append(b[i:i + k]); i += k
            R[nm] = r
    K = sorted(R); plain = sum(len(R[k][0]) for k in K); need = {}
    for k in K:
        b = R[k][0]; c = LISTS.findall(b)
        if c: m = CEN.search(b); need.setdefault(m.group(1).decode(), set()).update(x.decode() for x in c)
        t0, n0 = out(b); R[k] = [t0, n0] + R[k][1:]
    t = ''.join('%s\t%s\n' % (k, '\t'.join(str(len(x)) for x in R[k])) for k in K).encode() + b'\n' + b''.join(b''.join(R[k][j] for k in K) for j in (2, 3, 4, 1, 0))
    open('%s/%s.need' % (os.path.dirname(d), os.path.basename(d)), 'w').write(''.join('%s\t%s\n' % (m, ' '.join(sorted(c))) for m, c in sorted(need.items())))
    P = Z.CompressionParameter; c = Z.ZstdCompressor(options={P.compression_level: level, P.window_log: 27, P.enable_long_distance_matching: 1, P.checksum_flag: 1}); z = c.compress(t) + c.flush(); f = '%s/part_%s.zst' % (dst, os.path.basename(d)[1:]); open(f + '.w', 'wb').write(z); os.rename(f + '.w', f); return os.path.basename(f), K[0], K[-1], len(K), len(t), len(z), plain, sum(len(R[k][1]) for k in K), sum(len(R[k][2]) for k in K), sum(len(R[k][3]) + len(R[k][4]) for k in K)
if __name__ == '__main__':
    if sys.argv[1] == 'a':
        L, names, W, n = sys.argv[2], sys.argv[3], sys.argv[4], int(sys.argv[5]); os.makedirs(W, exist_ok=True); B = sorted(f[:-4] for f in glob.glob(L + '/*.idx')); tot = sk = 0
        with mp.Pool(n) as P:
            for base, k, s, end in P.imap_unordered(one_part, [(b, names, W) for b in B]):
                tot += k; sk += s
                if not end or int(end[0]) != k or end[1] != '0' or end[2] != '0': print('PART NOT WHOLE', base, k, end, flush=True)
        print('A_END parts %d records %d not asked %d' % (len(B), tot, sk))
    elif sys.argv[1] == 'c':   # the tables one behind the other in few files (every table stays a piece of its own), and the index; the tables with the modules named in FIRST (commas between them) go into tables-0.zst, which is small
        src, dst, mx = sys.argv[2], sys.argv[3], int(float(sys.argv[4])) if len(sys.argv) > 4 else 1300000000; os.makedirs(dst, exist_ok=True); T = [l.rstrip('\n').split('\t') for l in open(src + '/INDEX.tsv') if l[0] != '#']; A = [t[1] for t in T]
        first = sorted({bisect.bisect_right(A, m) - 1 for m in os.environ.get('FIRST', '').split(',') if m}); k = 0; at = 0; g = open(dst + '/tables-0.zst', 'wb') if first else None; k = 0 if first else -1; W = {}
        for q, i in enumerate(first + [i for i in range(len(T)) if i not in set(first)]):
            f, a, z, m = T[i]; b = open(src + '/' + f, 'rb').read()
            if g is None or q == len(first) and first or at + len(b) > mx:
                if g: g.close()
                k += 1; at = 0; g = open('%s/tables-%d.zst' % (dst, k), 'wb')
            g.write(b); W[i] = 'tables-%d.zst\t%d\t%d\t%s\t%s\t%s\n' % (k, at + 1, len(b), a, z, m); at += len(b)
        g.close(); open(dst + '/INDEX.tsv', 'w').write('# file\tfirst byte (from 1)\tbytes\tfirst module\tlast module\tmodules\n' + ''.join(W[i] for i in range(len(T)))); print('C_END files', k + 1, 'tables', len(T), 'first', first)
    else:
        W, dst, n, level = sys.argv[2], sys.argv[3], int(sys.argv[4]), int(sys.argv[5]) if len(sys.argv) > 5 else 19; os.makedirs(dst, exist_ok=True); D = sorted(glob.glob(W + '/p*')); r = []
        with mp.Pool(n) as P:
            for x in P.imap_unordered(table, [(d, dst, level) for d in D]): r.append(x); print(len(r), x[0], x[3], x[5], flush=True) if len(r) % 20 == 0 else 0
        r.sort(); open(dst + '/INDEX.tsv', 'w').write('# table\tfirst module\tlast module\tmodules\n' + ''.join('%s\t%s\t%s\t%d\n' % x[:4] for x in r)); print('B_END tables %d modules %d plain %.2f GB packed %.3f GB; bodies before %.2f, numbers out of them %.3f, zeros %.3f, differences %.3f GB' % (len(r), sum(x[3] for x in r), sum(x[4] for x in r) / 1e9, sum(x[5] for x in r) / 1e9, *[sum(x[k] for x in r) / 1e9 for k in (6, 7, 8, 9)]))
