#!/usr/bin/env python3
"""xm_comb_v3.py OUTDIR NP TILEDIR.. (2026-12-24): one row of the whole box from the rows of its 4 x 4 tiles (first two coordinates, full height), nested: <key>_<S|N>_<ij> a tile, <key>_<S|N>_<ij>_<kl> tile kl of tile ij, .., <key>_<S|N>_w the whole box in one.
A tile is taken closed (cheapest row) or, where it is not, from its own tiles.  The row (file OUTDIR/<key>.<S|N>.tsv) is written only when all are closed; a file that stands is left."""
import sys, os, re, subprocess, collections, multiprocessing as mp
S80 = 1 << 80; NT = 4
def rows(d):
    f = os.path.join(d, 'row.tsv.zst'); return subprocess.run(['zstdcat', f], capture_output=True).stdout.decode('latin1').split('\n')[0].rstrip('\n').split('\t') if os.path.exists(f) else None
out, NP = sys.argv[1], int(sys.argv[2]); os.makedirs(out, exist_ok=True); G = collections.defaultdict(dict)
for base in sys.argv[3:]:
    for t in sorted(os.listdir(base)):
        m = re.match(r'(.*?)_([SN])((?:_\d\d)+|_w)$', t)
        if m: G[(m.group(1), m.group(2))].setdefault(() if m.group(3) == '_w' else tuple(m.group(3)[1:].split('_')), []).append(os.path.join(base, t))
def one(a):
    (k, sd), T = a; fo = os.path.join(out, '%s.%s.tsv' % (k, sd))
    if os.path.exists(fo): return 2, ''
    miss = []; S = [0., None, 0]
    def reg(a0, a1, b0, b1): return '[ %d 0 %d 0 0 0 %d %d %d' % ((b0 + b1) // 2, b1 - b0, 2 * S80, a0, a1)
    def tile(p, a0, a1, b0, b1):          # text of the node over the tile p = [a0, a1] x [b0, b1]
        ok = None
        for d in T.get(p, []):
            w = rows(d)
            if w and len(w) > 5 and w[4] == 'closed':
                c = float(w[5].split()[1])
                if ok is None or c < ok[0]: ok = (c, w)
        if ok:
            z = ok[1][-1].strip().split(' ', 1); assert z[0] == '0' and z[1].startswith('['), ok[1][-1][:60]; q = z[1].split(' ', 10)
            assert [int(q[1]), int(q[3]), int(q[8]), int(q[9])] == [(b0 + b1) // 2, b1 - b0, a0, a1], (k, sd, p, q[:10]); S[0] += ok[0]; S[1] = ok[1]; S[2] += 1; return z[1].strip()
        if not any(len(x) > len(p) and x[:len(p)] == p for x in T): miss.append(''.join(p) or 'w'); return ''
        A = [a0 + (a1 - a0) * i // NT for i in range(NT + 1)]; B = [b0 + (b1 - b0) * i // NT for i in range(NT + 1)]
        def node(i0, i1, j0, j1):
            if i1 - i0 == 1 and j1 - j0 == 1: return tile(p + ('%d%d' % (i0, j0),), A[i0], A[i1], B[j0], B[j1])
            r = reg(A[i0], A[i1], B[j0], B[j1])
            if i1 - i0 >= j1 - j0 and i1 - i0 > 1: m = (i0 + i1) // 2; return '%s C 0 %s %s' % (r, node(i0, m, j0, j1), node(m, i1, j0, j1))
            m = (j0 + j1) // 2; return '%s C 1 %s %s' % (r, node(i0, i1, j0, m), node(i0, i1, m, j1))
        return node(0, NT, 0, NT)
    x = tile((), -S80, S80, -S80, S80)
    if miss: return 0, '%s %s closed %d missing %s' % (k, sd, S[2], ' '.join(miss)[:200])
    w = S[1]
    with open(fo + '.part', 'w', encoding='latin1') as g: g.write('\t'.join([w[0], w[1], sd, w[3], 'closed', 'K %.1f' % S[0], 'tiles %d' % S[2], '0 ' + x]) + '\n')
    os.replace(fo + '.part', fo); return 1, '%s %s whole K %.0f from %d' % (w[0], sd, S[0], S[2])
c = collections.Counter()
with mp.get_context('fork').Pool(NP) as P:
    for r, t in P.imap_unordered(one, sorted(G.items()), 1):
        c[r] += 1
        if t: print(t)
print('whole', c[1], 'stood', c[2], 'not whole', c[0])
