#!/usr/bin/env python3
"""emit_lwfam_kill_v1.py FAMILY.jsonl.gz LINE OUTDIR PREFIX [NC]): for the cells of emit_lwfam_v1.py whose rough kill test failed: module <PREFIX>r<LINE>k with `kill` by FS3LW.KillV2.kill_B2 (own bound for X8) over the
`ok` theorems of the cell modules.  The certificates are computed again by the same functions (same numbers)."""
import gzip, json, os, sys, time
FAM, LINE, OUT_, PFX_ = sys.argv[1], int(sys.argv[2]), sys.argv[3], sys.argv[4]; NC_ = int(sys.argv[5]) if len(sys.argv) > 5 else 12
HERE_ = os.path.dirname(os.path.abspath(__file__)); sys.argv = [HERE_ + '/emit_lw_v2.py', 'K', 'FAMILY', FAM, 'all', OUT_, PFX_, str(NC_)]; __file__ = HERE_ + '/emit_lw_v2.py'
exec(compile(open(__file__).read().split('\nlines = [json.loads(l)')[0], __file__, 'exec'))
for i, l in enumerate(gzip.open(FAM, 'rt')):
    if i == LINE: r = json.loads(l); break
S = Set_(); sh = lambda c: [Q(v) + (2 if i == SI else 0) for i, v in enumerate(c)]
for c in r['singles']: x = [complex(*v) for v in c[2]]; x.append(tenth([Q(v) for v in c[0]], x)); S.add(cert([sh(c[0]), [Q(v) for v in c[1]], x, c[3], c[4]]))
def kill2(q):
    a = [affc(q, j) for j in range(10)]; A = up(max(mag(a[j]) for j in (3, 5, 6, 7))); B = up(mag(a[8])); M = up(mag(a[4])); m = down(low(a[4])); t = A / 32 + B / 128; return (A, B, M, m) if m - t > 0 and M + t <= 100 * (m - t) else None
todo = [i for i, q in enumerate(S.C) if not kill(q)]; K = {i: kill2(S.C[i]) for i in todo}; bad = [i for i in todo if not K[i]]; good = [i for i in todo if K[i]]; PFXN = '%sr%d' % (PFX_, LINE); mod = PFXN + 'k'
if good:
    L = head(mod, 'the family of five zeros in the corner, chart LW1K, root box %d: `T1P` of single cells %s with an own bound for `X8` (FS3LW.KillV2).  Standard axioms only.' % (LINE, ' '.join(map(str, good))), ['%sc%d' % (PFXN, k) for k in sorted({i // NC_ for i in good})] + ['FS3LW.KillV2'])
    for i in good: L += ['namespace C%d' % i, '/-- `T1P` at every zero of the cell -/', 'theorem kill : killedO %s T1P L := kill_B2 lwK RGB L ok %s %s %s %s (by decide +kernel)' % (MKL, lq(K[i][0]), lq(K[i][1]), lq(K[i][2]), lq(K[i][3])), 'end C%d' % i, '']
    write(mod, L + ['end %s' % PFXN, ''] + ['#print axioms %s.C%d.kill' % (PFXN, i) for i in good] + [''])
print('LINE', LINE, 'no kill before', len(todo), 'written', len(good), 'STILL OPEN', len(bad), bad[:10], 'max A %.1f B %.1f' % (max([float(K[i][0]) for i in good] or [0]), max([float(K[i][1]) for i in good] or [0])), 'first cell ratio', [float((K[i][2] + K[i][0] / 32 + K[i][1] / 128) / (K[i][3] - K[i][0] / 32 - K[i][1] / 128)) for i in good[:1]], flush=True)
