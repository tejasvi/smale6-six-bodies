#!/usr/bin/env python3
"""emit_lwloc_v2.py FAMILY.jsonl.gz GROUPS.tsv LINE OUTDIR LEANSRC): ROOT TREES PER LOCAL ZERO of the corner family (chart LW1K) over root box LINE: module LWZ.FKr<LINE> with one namespace z<g> per group of single
cells that covers the whole root box (GROUPS: line, g, component, full / part, volume, pairs, cells): `q` (leaves = the finished cells LWF.Cr<LINE>.C<i>), `good`, `piece`, `kill`, form of LWZ.Z1293Kr<n> (functions of emit_lw_v2.py).
v2: the cells are READ from the compiled sources LEANSRC/LWF/Cr<LINE>c<k>.lean (exact numbers of the cells in Lean), not computed again; centres of the unknowns only from there.
Bridge cells, where two cells have no common point test, stand in LWZ.FKr<LINE>b, namespace z<g>.C<n>."""
import gzip, json, os, re, sys, time
FAM, GRP, LINE, OUT_, SRC = sys.argv[1], sys.argv[2], int(sys.argv[3]), sys.argv[4], sys.argv[5]; NC_ = 12
HERE_ = os.path.dirname(os.path.abspath(__file__)); sys.argv = [HERE_ + '/emit_lw_v2.py', 'K', 'FAMILY', FAM, 'all', OUT_, 'LWZ.X', str(NC_)]; __file__ = HERE_ + '/emit_lw_v2.py'
exec(compile(open(__file__).read().split('\nlines = [json.loads(l)')[0], __file__, 'exec'))
GR = []; BSUF = os.environ.get('BSUF', 'b')
for l in open(GRP):
    p = l.rstrip('\n').split('\t')
    if int(p[0]) == LINE and p[3] == 'full': GR.append((int(p[1]), int(p[2]), [int(a) for a in p[6].split()]))
for i, l in enumerate(gzip.open(FAM, 'rt')):
    if i == LINE: r = json.loads(l); break
assert r['chart'] == 'LW1K' and r['om'] == 1; sh = lambda c: [Q(v) + (2 if i == SI else 0) for i, v in enumerate(c)]; lo, hi = [tuple(int(v * E) for v in sh([Q(b[k]) for b in r['box']])) for k in (0, 1)]
kf = SRC + '/LWF/Cr%dk.lean' % LINE; kk_ = set(int(a) for a in re.findall(r'^namespace C(\d+)', open(kf).read(), re.M)) if os.path.exists(kf) else set()
SRCT = {}
def from_lean(i):
    """the cell C<i> of the compiled module as the dictionary that cert returns"""
    k = i // NC_
    if k not in SRCT: SRCT[k] = open(SRC + '/LWF/Cr%dc%d.lean' % (LINE, k)).read()
    s = SRCT[k]; s = s[s.index('namespace C%d\n' % i):s.index('end C%d\n' % i)]; c = r['singles'][i]; key = tuple(c[4])
    ce = s[s.index('def cenSt'):s.index('def ySt')]; ce = ce[ce.index(':= [') + 3:]; rows_ = re.findall(r'\[((?:\(0x[0-9a-f]+, 0x[0-9a-f]+\)(?:, )?)+)\]', ce); assert len(rows_) == 10, len(rows_)
    cen_st = [[[(int(a, 16), int(b, 16)) for a, b in re.findall(r'\((0x[0-9a-f]+), (0x[0-9a-f]+)\)', w)]] for w in rows_]
    m = re.search(r'def D : Cell := ⟨(\S+), (\d+), (\S+), (\S+), fun b => \[([^\]]*)\]\.getD b 0, fun b => \[([^\]]*)\]\.getD b 0, cenSt, \[([^\]]*)\]⟩', s); assert m, i
    il_ = lambda v: [int(a.strip().strip('()')) for a in v.split(',')]; c0, h0, rad = il_(m.group(5)), il_(m.group(6)), il_(m.group(7)); assert len(rad) == 20 and m.group(1) == SET[key][0]
    assert c0 == [int(v * E) for v in sh([Q(a) for a in c[0]])] and h0 == [int(Q(a) * E) for a in c[1]], (LINE, i, 'another cell')
    wd = int(m.group(2)); DC = {'K8': 6, 'K10': 8, 'K12': 8}.get(m.group(1)); ms = MS[DC]
    return dict(wd=wd, DC=DC, cen_st=[[list(z[0])] for z in cen_st], poly=[[dec(v, len(ms), wd) for v in cen_st[j][0][0]] for j in range(10)], c0=c0, h0=h0, key=key, w=float(c[3]), radN=rad)
PFXN = 'LWZ.FKr%d' % LINE; imps = ['FS3LW.TreeBV1', 'FS3LW.ChartK', 'FS3LW.CseKP']; mods = set(); BR = []; BODY = []; AX = []
def lv(t): return [t[1]] if t[0] == 'leaf' else ([] if t[0] == 'out' else lv(t[-2]) + lv(t[-1]))
for g, comp, idx in GR:
    t1 = time.time(); S = Set_()
    for i in idx: S.add(from_lean(i))
    n0 = len(S.C); t, G, nbr = tree(S, lo, hi)
    if t is None: print('TREE', LINE, 'z%d' % g, 'comp', comp, 'cells', n0, 'OPEN WALLS', len(G.open), 'HOLES', len(G.holes)); continue
    lf = lambda i: 'LWF.Cr%d.C%d' % (LINE, idx[i]) if i < n0 else 'C%d' % i; T = {i: cell_lean(i, S) for i in range(n0, len(S.C))}; kb = all(T[i][1] for i in T); used = set(lv(t))
    mods |= {'LWF.Cr%dc%d' % (LINE, idx[i] // NC_) for i in used if i < n0}
    if any(idx[i] in kk_ for i in used if i < n0): mods.add('LWF.Cr%dk' % LINE)
    G0 = GL.Glue([], None); allz = lambda t: lf(t[1]) + '.kill' if t[0] == 'leaf' else ('True.intro' if t[0] == 'out' else '(And.intro %s %s)' % (allz(t[-2]), allz(t[-1])))
    if T: BR += ['namespace z%d' % g, ''] + sum((T[i][0] for i in sorted(T)), []) + ['end z%d' % g, '']
    BODY += ['namespace z%d' % g, '', '/-- the tree of %d cells (family component %d), %d bridge cells -/' % (n0, comp, nbr), 'noncomputable def q : It := ⟨%s, ⟨%s, %s⟩⟩' % (G0.lean(t, lambda i: lf(i) + '.L'), tr(lo), tr(hi)), '',
             'theorem good : goodO %s q := ⟨by decide +kernel, %s⟩' % (MKL, G0.lean_ok(t, lambda i: lf(i) + '.ok')), '', '/-- **exactly one zero for every mass of the box in the region** -/',
             'theorem piece : Piece (TS (GFO %s) q.t q.b) (MBk %s.M q.b) := pieceO _ q good' % (MKL, MKL), '']
    if kb: BODY += ['/-- **`T1P` at every zero of the piece** -/', 'theorem kill : ∀ y ∈ TS (GFO %s) q.t q.b, Z10 y.1 y.2 → T1P y := allO_TS _ T1P q.t q.b %s' % (MKL, allz(t)), '']
    BODY += ['end z%d' % g, '']; AX += ['#print axioms %s.z%d.piece' % (PFXN, g)] + (['#print axioms %s.z%d.kill' % (PFXN, g)] if kb else [])
    print('TREE', LINE, 'z%d' % g, 'comp', comp, 'cells', n0, 'used', len([i for i in used if i < n0]), 'bridges', nbr, 'kill', kb, '%.1f s' % (time.time() - t1), flush=True)
M = []
if BODY:
    imps += sorted(mods)
    if BR: write(PFXN + BSUF, head(PFXN + BSUF, 'corner family, chart LW1K, root box %d: bridge cells of the root trees.  Standard axioms only.' % LINE, imps[:3]) + BR + ['end %s' % PFXN, '']); imps.append(PFXN + BSUF); M.append(PFXN + BSUF)
    write(PFXN, head(PFXN, 'the corner family of law W, chart LW1K, over the root box %d (%s): one namespace `z<g>` per zero whose single cells cover the whole box (g = smallest cell index): tree `q`, **`piece`** = exactly one zero over every mass of the box in the region `RGB`, **`kill`** = `T1P` at it.  Standard axioms only.' % (LINE, r['box']), imps) + BODY + ['end %s' % PFXN, ''] + AX + ['']); M.append(PFXN)
os.makedirs(OUT_ + '/fam', exist_ok=True); open(OUT_ + '/fam/LWL.r%d.mods' % LINE, 'w').write('\n'.join(M) + ('\n' if M else ''))
