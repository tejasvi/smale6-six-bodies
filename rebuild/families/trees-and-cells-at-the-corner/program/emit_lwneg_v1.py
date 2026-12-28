#!/usr/bin/env python3
"""emit_lwneg_v1.py FAMILY.jsonl.gz GROUPS.tsv CUT.jsonl.gz LINE OUTDIR LEANSRC): ROOT TREES OF A ZERO WHOSE CELLS CHANGE THE SIGN OF d INSIDE THE BOX: in some root boxes single cells hold one and the
same zero in two local groups, on one side as (d, R), on the other as (-d, R) (unknowns 1 2 3 and 10 with the other sign), so the two groups together fill the box but no wall between them passes. env NEG="keep:flip": the cells of the
group `flip` are certified again with the other sign (same boxes, same settings) and stand as own cells in LWZ.FKr<LINE>Nb2; tree over the root box, or over the parts of the cut root box that both groups fill together.
Module LWZ.FKr<LINE>N, namespaces z<keep> and p<part>z<keep>."""
import gzip, json, os, sys
CUT = sys.argv.pop(3); HP = os.path.dirname(os.path.abspath(__file__)); src = open(HP + '/emit_lwloc_v2.py').read(); i = src.index("PFXN = 'LWZ.FKr%d' % LINE")
exec(compile(src[:i], 'emit_lwloc_v2.py', 'exec'))
import re as _re
PFXN = 'LWZ.FKr%dN' % LINE; imps = ['FS3LW.TreeBV1', 'FS3LW.ChartK', 'FS3LW.CseKP']; mods = set(); BR = []; BODY = []; AX = []; BSUF = 'b2'
def lv(t): return [t[1]] if t[0] == 'leaf' else ([] if t[0] == 'out' else lv(t[-2]) + lv(t[-1]))
GA = []
for l in open(GRP):
    p = l.rstrip('\n').split('\t')
    if int(p[0]) == LINE: GA.append((int(p[1]), int(p[2]), p[3] == 'full', [int(a) for a in p[6].split()]))
nt = 0; RS = [dict(line=LINE, part=None, kind='root', box=r['box'])]
for l in gzip.open(CUT, 'rt'):
    if '"line": %d,' % LINE in l:
        R = json.loads(l)
        if R['line'] == LINE: RS.append(R)
PR = []
for q in r.get('pruned') or []: PR.append([[Q(q[0][k]) - Q(q[1][k]), Q(q[0][k]) + Q(q[1][k])] for k in range(3)])
nof = sum(1 for g in GA if g[2])
for R in RS:
    pb = [[Q(v) for v in x] for x in R['box']]; vb = 1
    for x in pb: vb *= x[1] - x[0]
    lo, hi = [tuple(int(v * E) for v in sh([pb[k][j] for k in range(3)])) for j in (0, 1)]; held = 0; part = []; vp = 0
    for q in PR:
        v = 1
        for k in range(3): v *= max(min(pb[k][1], q[k][1]) - max(pb[k][0], q[k][0]), 0)
        vp += v
    KP, FP = [int(v) for v in os.environ['NEG'].split(':')]; GD = {g[0]: g for g in GA}
    def clip(i):
        c = r['singles'][i]; v = 1
        for k in range(3): v *= max(min(pb[k][1], Q(c[0][k]) + Q(c[1][k])) - max(pb[k][0], Q(c[0][k]) - Q(c[1][k])), 0)
        return v
    for g in (KP,):
        comp = GD[g][1]; use = [i for i in GD[g][3] if clip(i) > 0]; fli = [i for i in GD[FP][3] if clip(i) > 0]; vol = sum(clip(i) for i in use) + sum(clip(i) for i in fli)
        if vol < vb or not use or not fli: print('NOT BOTH', LINE, R['part'], float(vol / vb), len(use), len(fli), flush=True); continue
        t1 = time.time(); S = Set_(); nm = 'z%d' % g if R['part'] is None else 'p%sz%d' % (R['part'], g)
        for i in use: S.add(from_lean(i))
        nk = len(S.C)
        for i in fli:
            c = r['singles'][i]; x = [complex(*v) for v in c[2]]; x = [-v for v in x[:3]] + x[3:]; x.append(tenth([Q(v) for v in c[0]], x)); S.add(cert([sh(c[0]), [Q(v) for v in c[1]], x, c[3], c[4]]))
        na = len(S.C); t, G, nbr = tree(S, lo, hi); n0 = nk
        if t is None: print('NTREE', LINE, R['part'], 'z%d' % g, 'comp', comp, 'cells', n0, 'OPEN WALLS', len(G.open), 'HOLES', len(G.holes), flush=True); continue
        lf = lambda i: 'LWF.Cr%d.C%d' % (LINE, use[i]) if i < n0 else 'C%d' % i; T = {i: cell_lean(i, S) for i in range(n0, len(S.C))}; used = set(lv(t)); kb = all(T[i][1] for i in used if i >= n0)
        mods |= {'LWF.Cr%dc%d' % (LINE, use[i] // NC_) for i in used if i < n0}
        if any(use[i] in kk_ for i in used if i < n0): mods.add('LWF.Cr%dk' % LINE)
        G0 = GL.Glue([], None); allz = lambda t: lf(t[1]) + '.kill' if t[0] == 'leaf' else ('True.intro' if t[0] == 'out' else '(And.intro %s %s)' % (allz(t[-2]), allz(t[-1])))
        if T: BR += ['namespace %s' % nm, ''] + sum((T[i][0] for i in sorted(T)), []) + ['end %s' % nm, '']
        BODY += ['namespace %s' % nm, '', '/-- the tree of %d cells (family component %d; the last ones hold the zero with the other sign of `d`; %s), %d bridge cells -/' % (na, comp, 'root box' if R['part'] is None else 'part %s' % R['part'], nbr), 'noncomputable def q : It := ⟨%s, ⟨%s, %s⟩⟩' % (G0.lean(t, lambda i: lf(i) + '.L'), tr(lo), tr(hi)), '',
                 'theorem good : goodO %s q := ⟨by decide +kernel, %s⟩' % (MKL, G0.lean_ok(t, lambda i: lf(i) + '.ok')), '', '/-- **exactly one zero for every mass of the part in the region** -/',
                 'theorem piece : Piece (TS (GFO %s) q.t q.b) (MBk %s.M q.b) := pieceO _ q good' % (MKL, MKL), '']
        if kb: BODY += ['/-- **`T1P` at every zero of the piece** -/', 'theorem kill : ∀ y ∈ TS (GFO %s) q.t q.b, Z10 y.1 y.2 → T1P y := allO_TS _ T1P q.t q.b %s' % (MKL, allz(t)), '']
        BODY += ['end %s' % nm, '']; AX += ['#print axioms %s.%s.piece' % (PFXN, nm)] + (['#print axioms %s.%s.kill' % (PFXN, nm)] if kb else []); nt += 1
        print('NTREE', LINE, R['part'], 'z%d' % g, 'comp', comp, 'kind', R['kind'], 'cells', n0, 'used', len([i for i in used if i < n0]), 'bridges', nbr, 'kill', kb, '%.1f s' % (time.time() - t1), flush=True)
M = []
if BODY:
    imps += sorted(mods)
    if BR: write(PFXN + BSUF, head(PFXN + BSUF, 'corner family, chart LW1K, root box %d, cells with the other sign of `d` and bridge cells.  Standard axioms only.' % LINE, imps[:3]) + BR + ['end %s' % PFXN, '']); imps.append(PFXN + BSUF); M.append(PFXN + BSUF)
    write(PFXN, head(PFXN, 'the corner family of law W, chart LW1K, over the root box %d where the zero stands with both signs of `d` in farS3s1b\'s cells: the cells of one side are certified again with the other sign, so that one tree holds it over the whole box: tree `q`, **`piece`** = exactly one zero over every mass of the box in the region `RGB`, **`kill`** = `T1P` at it.  Standard axioms only.' % LINE, imps) + BODY + ['end %s' % PFXN, ''] + AX + ['']); M.append(PFXN)
os.makedirs(OUT_ + '/fam', exist_ok=True); open(OUT_ + '/fam/LWL.r%dN.mods' % LINE, 'w').write('\n'.join(M) + ('\n' if M else '')); print('DONE', LINE, nt, 'trees', flush=True)
