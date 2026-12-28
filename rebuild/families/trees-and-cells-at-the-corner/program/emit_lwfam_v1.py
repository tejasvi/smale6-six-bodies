#!/usr/bin/env python3
"""emit_lwfam_v1.py FAMILY.jsonl.gz LINE OUTDIR PREFIX [NC] [FIRSTN]: the SINGLE cells of one root box (line LINE) of FAMILY file in chart LW1K, NC cells per module
<PREFIX>r<LINE>c<k>: fast row check, `ok : okB`, `kill : killedO .. T1P`.  The boxes of all zeros of the family stand side by side; no tree, no join, no two-zero cells.  Cells, certificates and Lean text as emit_lw_v2.py (its functions are used)."""
import gzip, json, os, sys, time
FAM, LINE, OUT_, PFX_ = sys.argv[1], int(sys.argv[2]), sys.argv[3], sys.argv[4]; NC_ = int(sys.argv[5]) if len(sys.argv) > 5 else 12; NF = int(sys.argv[6]) if len(sys.argv) > 6 else 0
HERE_ = os.path.dirname(os.path.abspath(__file__)); sys.argv = [HERE_ + '/emit_lw_v2.py', 'K', 'FAMILY', FAM, 'all', OUT_, PFX_, str(NC_)]; __file__ = HERE_ + '/emit_lw_v2.py'
exec(compile(open(__file__).read().split('\nlines = [json.loads(l)')[0], __file__, 'exec'))
for i, l in enumerate(gzip.open(FAM, 'rt')):
    if i == LINE: r = json.loads(l); break
assert r['chart'] == 'LW1K' and r['om'] == 1; t1 = time.time(); S = Set_(); fail = []; src = []
sh = lambda c: [Q(v) + (2 if i == SI else 0) for i, v in enumerate(c)]; cs = r['singles'][:NF] if NF else r['singles']
for i, c in enumerate(cs):
    x = [complex(*v) for v in c[2]]; x.append(tenth([Q(v) for v in c[0]], x))
    try: S.add(cert([sh(c[0]), [Q(v) for v in c[1]], x, c[3], c[4]])); src.append(i)
    except AssertionError as ex: fail.append((i, str(ex)[:160]))
PFXN = '%sr%d' % (PFX_, LINE); T = [cell_lean(i, S) for i in range(len(S.C))]; nk = [src[i] for i, (_, k) in enumerate(T) if not k]; imps = ['FS3LW.TreeBV1', 'FS3LW.ChartK', 'FS3LW.CseKP']; M = []
for k0 in range(0, len(T), NC_):
    cm = '%sc%d' % (PFXN, k0 // NC_); M.append(cm)
    P = sum((['#print axioms %s.C%d.%s' % (PFXN, i, 'kill' if T[i][1] else 'ok')] for i in range(k0, min(len(T), k0 + NC_))), [])
    write(cm, head(cm, 'the family of five zeros in the corner, chart LW1K, root box %d (%s), single cells %s: fast row checks and `T1P`.  Standard axioms only.' % (LINE, r['box'], ' '.join(str(src[i]) for i in range(k0, min(len(T), k0 + NC_)))), imps) + sum((l for l, _ in T[k0:k0 + NC_]), []) + ['end %s' % PFXN, ''] + P + [''])
os.makedirs(OUT_ + '/fam', exist_ok=True); open(OUT_ + '/fam/%s.r%d.mods' % (PFX_, LINE), 'w').write('\n'.join(M) + ('\n' if M else ''))
print('ROOT', LINE, 'singles', len(cs), 'pairs', len(r['pairs']), 'written', len(T), 'modules', len(M), 'NOT CERTIFIED', len(fail), fail[:3], 'NO KILL', len(nk), nk[:5], 'worst %.4f' % max([q['w'] for q in S.C] or [0]), '%.0f s' % (time.time() - t1), flush=True)
