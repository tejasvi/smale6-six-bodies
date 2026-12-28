#!/usr/bin/env python3
"""emit_lwpart_v1.py FAMILY.jsonl.gz GROUPS.tsv CUT.jsonl.gz LINE OUTDIR LEANSRC): TREES PER LOCAL ZERO over the PARTS of a root box that cut (FAMILY_ROOT_BOXES_CUT__LW1K: parts of one kind, `single` or `double`):
module LWZ.FKr<LINE>P with one namespace p<part>z<g> per part and per group of single cells that covers the part but not the whole root box (the groups that cover the root box have their tree in LWZ.FKr<LINE>).  Same form as
emit_lwloc_v2.py (functions taken from it: cells read exactly from the compiled sources LEANSRC/LWF; kill from the leaves only).  Bridge cells in LWZ.FKr<LINE>Pb2.  A single part that is not covered by five groups is reported with the volumes."""
import gzip, json, os, sys
CUT = sys.argv.pop(3); HP = os.path.dirname(os.path.abspath(__file__)); src = open(HP + '/emit_lwloc_v2.py').read(); i = src.index("PFXN = 'LWZ.FKr%d' % LINE")
exec(compile(src[:i], 'emit_lwloc_v2.py', 'exec'))
import re as _re
PFXN = 'LWZ.FKr%dP' % LINE; imps = ['FS3LW.TreeBV1', 'FS3LW.ChartK', 'FS3LW.CseKP']; mods = set(); BR = []; BODY = []; AX = []; BSUF = 'b2'
def lv(t): return [t[1]] if t[0] == 'leaf' else ([] if t[0] == 'out' else lv(t[-2]) + lv(t[-1]))
GA = []
for l in open(GRP):
    p = l.rstrip('\n').split('\t')
    if int(p[0]) == LINE: GA.append((int(p[1]), int(p[2]), p[3] == 'full', [int(a) for a in p[6].split()]))
nt = 0
for l in gzip.open(CUT, 'rt'):
    if '"line": %d,' % LINE not in l: continue
    R = json.loads(l)
    if R['line'] != LINE: continue
    pb = [[Q(v) for v in x] for x in R['box']]; vb = 1
    for x in pb: vb *= x[1] - x[0]
    lo, hi = [tuple(int(v * E) for v in sh([pb[k][j] for k in range(3)])) for j in (0, 1)]; held = 0; part = []
    for g, comp, fl, idx in GA:
        vol = 0; use = []
        for i in idx:
            c = r['singles'][i]; v = 1
            for k in range(3): v *= max(min(pb[k][1], Q(c[0][k]) + Q(c[1][k])) - max(pb[k][0], Q(c[0][k]) - Q(c[1][k])), 0)
            if v > 0: vol += v; use.append(i)
        if vol >= vb: held += 1
        elif vol > 0: part.append((g, comp, float(vol / vb), len(use)))
        if fl or vol < vb: continue
        t1 = time.time(); S = Set_(); nm = 'p%sz%d' % (R['part'], g)
        for i in use: S.add(from_lean(i))
        n0 = len(S.C); t, G, nbr = tree(S, lo, hi)
        if t is None: print('PTREE', LINE, R['part'], 'z%d' % g, 'comp', comp, 'cells', n0, 'OPEN WALLS', len(G.open), 'HOLES', len(G.holes), flush=True); continue
        lf = lambda i: 'LWF.Cr%d.C%d' % (LINE, use[i]) if i < n0 else 'C%d' % i; T = {i: cell_lean(i, S) for i in range(n0, len(S.C))}; used = set(lv(t)); kb = all(T[i][1] for i in used if i >= n0)
        mods |= {'LWF.Cr%dc%d' % (LINE, use[i] // NC_) for i in used if i < n0}
        if any(use[i] in kk_ for i in used if i < n0): mods.add('LWF.Cr%dk' % LINE)
        G0 = GL.Glue([], None); allz = lambda t: lf(t[1]) + '.kill' if t[0] == 'leaf' else ('True.intro' if t[0] == 'out' else '(And.intro %s %s)' % (allz(t[-2]), allz(t[-1])))
        if T: BR += ['namespace %s' % nm, ''] + sum((T[i][0] for i in sorted(T)), []) + ['end %s' % nm, '']
        BODY += ['namespace %s' % nm, '', '/-- the tree of %d cells (family component %d) over part %s, %d bridge cells -/' % (n0, comp, R['part'], nbr), 'noncomputable def q : It := ⟨%s, ⟨%s, %s⟩⟩' % (G0.lean(t, lambda i: lf(i) + '.L'), tr(lo), tr(hi)), '',
                 'theorem good : goodO %s q := ⟨by decide +kernel, %s⟩' % (MKL, G0.lean_ok(t, lambda i: lf(i) + '.ok')), '', '/-- **exactly one zero for every mass of the part in the region** -/',
                 'theorem piece : Piece (TS (GFO %s) q.t q.b) (MBk %s.M q.b) := pieceO _ q good' % (MKL, MKL), '']
        if kb: BODY += ['/-- **`T1P` at every zero of the piece** -/', 'theorem kill : ∀ y ∈ TS (GFO %s) q.t q.b, Z10 y.1 y.2 → T1P y := allO_TS _ T1P q.t q.b %s' % (MKL, allz(t)), '']
        BODY += ['end %s' % nm, '']; AX += ['#print axioms %s.%s.piece' % (PFXN, nm)] + (['#print axioms %s.%s.kill' % (PFXN, nm)] if kb else []); nt += 1
        print('PTREE', LINE, R['part'], 'z%d' % g, 'comp', comp, 'kind', R['kind'], 'cells', n0, 'used', len([i for i in used if i < n0]), 'bridges', nbr, 'kill', kb, '%.1f s' % (time.time() - t1), flush=True)
    if (R['kind'] == 'single' and held != 5) or (R['kind'] == 'double' and held < 3): print('SHORT', LINE, R['part'], R['kind'], 'held by', held, 'groups; the others:', part, flush=True)
M = []
if BODY:
    imps += sorted(mods)
    if BR: write(PFXN + BSUF, head(PFXN + BSUF, 'corner family, chart LW1K, parts of the root box %d: bridge cells of the trees.  Standard axioms only.' % LINE, imps[:3]) + BR + ['end %s' % PFXN, '']); imps.append(PFXN + BSUF); M.append(PFXN + BSUF)
    write(PFXN, head(PFXN, 'the corner family of law W, chart LW1K, over PARTS of the root box %d (farS3s1b\'s cut): one namespace `p<part>z<g>` per part and zero whose single cells cover the part but not the root box: tree `q`, **`piece`** = exactly one zero over every mass of the part in the region `RGB`, **`kill`** = `T1P` at it.  Standard axioms only.' % LINE, imps) + BODY + ['end %s' % PFXN, ''] + AX + ['']); M.append(PFXN)
os.makedirs(OUT_ + '/fam', exist_ok=True); open(OUT_ + '/fam/LWL.r%dP.mods' % LINE, 'w').write('\n'.join(M) + ('\n' if M else '')); print('DONE', LINE, nt, 'trees', flush=True)
