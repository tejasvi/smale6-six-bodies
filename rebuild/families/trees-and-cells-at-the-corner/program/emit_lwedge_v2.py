#!/usr/bin/env python3
"""emit_lwedge_v2.py FAMILY.jsonl.gz GROUPS.tsv CUT.jsonl.gz LINE OUTDIR LEANSRC): TREES PER LOCAL ZERO AT THE EDGE OF THE REGION: groups of single cells that do not fill their root box (or their part of a
cut root box, FAMILY_ROOT_BOXES_CUT__LW1K), but fill it together with the boxes left out because they hold no mass of the region (field `pruned`): outside leaves by the exact test outB.
v2: where no tree closes, a box with at most XS cells is also halved across cells (a leaf may be a part of a cell), so that a face outside the region is proved outside in pieces. env ONLY = groups, SUF = letter of the module, XF = smallest part of a side.
Module LWZ.FKr<LINE><SUF>, namespaces z<g> (root box) and p<part>z<g> (part). In a root box without double cells that has fewer than five zeros every remaining group is tried.  Same form as
emit_lwloc_v2.py (functions taken from it: cells read exactly from the compiled sources LEANSRC/LWF; kill from the leaves only).  Bridge cells in LWZ.FKr<LINE>Pb2.  A single part that is not covered by five groups is reported with the volumes."""
import gzip, json, os, sys
CUT = sys.argv.pop(3); HP = os.path.dirname(os.path.abspath(__file__)); src = open(HP + '/emit_lwloc_v2.py').read(); i = src.index("PFXN = 'LWZ.FKr%d' % LINE")
exec(compile(src[:i], 'emit_lwloc_v2.py', 'exec'))
import re as _re
SUF = os.environ.get('SUF', 'E'); ONLY = {int(a) for a in os.environ.get('ONLY', '').split(',') if a}; PFXN = 'LWZ.FKr%d%s' % (LINE, SUF); imps = ['FS3LW.TreeBV1', 'FS3LW.ChartK', 'FS3LW.CseKP']; mods = set(); BR = []; BODY = []; AX = []; BSUF = 'b2'
def lv(t): return [t[1]] if t[0] == 'leaf' else ([] if t[0] == 'out' else lv(t[-2]) + lv(t[-1]))
GA = []
for l in open(GRP):
    p = l.rstrip('\n').split('\t')
    if int(p[0]) == LINE: GA.append((int(p[1]), int(p[2]), p[3] == 'full', [int(a) for a in p[6].split()]))
XS, XF = int(os.environ.get('XS', '12')), int(os.environ.get('XF', '32'))
class GLX(GL.Glue):
    """as Glue; a box that does not close with cuts along the cells is halved as well (at most XS cells, sides down to 1/XF of the root box)"""
    def _build(s, lo, hi, S, dep):
        n, t = GL.Glue._build(s, lo, hi, S, dep)
        if n == 0 or dep >= 1000 or t[0] in ('leaf', 'out', 'hole'): return n, t
        key = ('x', lo, hi)
        if key in s.memo: return s.memo[key]
        S2 = [i for i in S if all(a < y and x < b for a, b, x, y in zip(s.B[i][0], s.B[i][1], lo, hi))]; best = (n, t)
        if len(S2) <= XS:
            for k in sorted(range(3), key=lambda k: -(hi[k] - lo[k]) / RT[k]):
                if (hi[k] - lo[k]) * XF <= RT[k]: continue
                m = (lo[k] + hi[k]) // 2; h2 = hi[:k] + (m,) + hi[k + 1:]; l2 = lo[:k] + (m,) + lo[k + 1:]
                n1, L_ = s._build(lo, h2, S2, dep); n2, R_ = s._build(l2, hi, S2, dep); n3, t3 = s.join(k, m, L_, R_, lo, hi)
                if n1 + n2 + n3 < best[0]: best = (n1 + n2 + n3, t3)
                if best[0] == 0: break
        s.memo[key] = best; return best
_s = open(HP + '/emit_lw_v2.py').read(); _s = _s[_s.index('def tree('):_s.index('\ndef affc')]; assert _s.count('class GLU(GL.Glue):') == 1; exec(compile(_s.replace('class GLU(GL.Glue):', 'class GLU(GLX):'), 'tree_x', 'exec'))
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
    for g, comp, fl, idx in GA:
        vol = 0; use = []
        for i in idx:
            c = r['singles'][i]; v = 1
            for k in range(3): v *= max(min(pb[k][1], Q(c[0][k]) + Q(c[1][k])) - max(pb[k][0], Q(c[0][k]) - Q(c[1][k])), 0)
            if v > 0: vol += v; use.append(i)
        if vol >= vb: held += 1
        elif vol > 0: part.append((g, comp, float(vol / vb), len(use)))
        if ONLY and g not in ONLY: continue
        if vol >= vb or vol == 0 or not (vol + vp >= vb or (R['kind'] == 'root' and not r['pairs'] and nof < 5)): continue
        t1 = time.time(); S = Set_(); nm = 'z%d' % g if R['part'] is None else 'p%sz%d' % (R['part'], g)
        for i in use: S.add(from_lean(i))
        RT = [h_ - l_ for l_, h_ in zip(lo, hi)]; n0 = len(S.C); t, G, nbr = tree(S, lo, hi)
        if t is None: print('ETREE', LINE, R['part'], 'z%d' % g, 'comp', comp, 'cells', n0, 'OPEN WALLS', len(G.open), 'HOLES', len(G.holes), flush=True); continue
        lf = lambda i: 'LWF.Cr%d.C%d' % (LINE, use[i]) if i < n0 else 'C%d' % i; T = {i: cell_lean(i, S) for i in range(n0, len(S.C))}; used = set(lv(t)); kb = all(T[i][1] for i in used if i >= n0)
        mods |= {'LWF.Cr%dc%d' % (LINE, use[i] // NC_) for i in used if i < n0}
        if any(use[i] in kk_ for i in used if i < n0): mods.add('LWF.Cr%dk' % LINE)
        G0 = GL.Glue([], None); allz = lambda t: lf(t[1]) + '.kill' if t[0] == 'leaf' else ('True.intro' if t[0] == 'out' else '(And.intro %s %s)' % (allz(t[-2]), allz(t[-1])))
        if T: BR += ['namespace %s' % nm, ''] + sum((T[i][0] for i in sorted(T)), []) + ['end %s' % nm, '']
        BODY += ['namespace %s' % nm, '', '/-- the tree of %d cells (family component %d) at the edge of the region (%s), %d bridge cells -/' % (n0, comp, 'root box' if R['part'] is None else 'part %s' % R['part'], nbr), 'noncomputable def q : It := ⟨%s, ⟨%s, %s⟩⟩' % (G0.lean(t, lambda i: lf(i) + '.L'), tr(lo), tr(hi)), '',
                 'theorem good : goodO %s q := ⟨by decide +kernel, %s⟩' % (MKL, G0.lean_ok(t, lambda i: lf(i) + '.ok')), '', '/-- **exactly one zero for every mass of the part in the region** -/',
                 'theorem piece : Piece (TS (GFO %s) q.t q.b) (MBk %s.M q.b) := pieceO _ q good' % (MKL, MKL), '']
        if kb: BODY += ['/-- **`T1P` at every zero of the piece** -/', 'theorem kill : ∀ y ∈ TS (GFO %s) q.t q.b, Z10 y.1 y.2 → T1P y := allO_TS _ T1P q.t q.b %s' % (MKL, allz(t)), '']
        BODY += ['end %s' % nm, '']; AX += ['#print axioms %s.%s.piece' % (PFXN, nm)] + (['#print axioms %s.%s.kill' % (PFXN, nm)] if kb else []); nt += 1
        print('ETREE', LINE, R['part'], 'z%d' % g, 'comp', comp, 'kind', R['kind'], 'cells', n0, 'used', len([i for i in used if i < n0]), 'bridges', nbr, 'kill', kb, '%.1f s' % (time.time() - t1), flush=True)
M = []
if BODY:
    imps += sorted(mods)
    if BR: write(PFXN + BSUF, head(PFXN + BSUF, 'corner family, chart LW1K, root box %d, edge of the region: bridge cells of the trees.  Standard axioms only.' % LINE, imps[:3]) + BR + ['end %s' % PFXN, '']); imps.append(PFXN + BSUF); M.append(PFXN + BSUF)
    write(PFXN, head(PFXN, 'the corner family of law W, chart LW1K, over the root box %d at the edge of the region: one namespace `z<g>` (root box) or `p<part>z<g>` (part of farS3s1b\'s cut) per zero whose single cells fill the box together with boxes outside the region: tree `q`, **`piece`** = exactly one zero over every mass of the box in the region `RGB`, **`kill`** = `T1P` at it.  Standard axioms only.' % LINE, imps) + BODY + ['end %s' % PFXN, ''] + AX + ['']); M.append(PFXN)
os.makedirs(OUT_ + '/fam', exist_ok=True); open(OUT_ + '/fam/LWL.r%d%s.mods' % (LINE, SUF), 'w').write('\n'.join(M) + ('\n' if M else '')); print('DONE', LINE, nt, 'trees', flush=True)
