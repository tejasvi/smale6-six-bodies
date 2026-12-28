#!/usr/bin/env python3
"""strip_v1.py FAMILY.jsonl.gz LINE OUTDIR (input 33b, BDP, law W, class 1, chart LW1K, strip 45/64 <= |s| <= 1): EVERYTHING OF ONE ROOT BOX in one run, certificates once:
cells LWF.Sr<LINE>c<k> (C<i> = single cell i of the line; chk, ok, kill as emit_lwfam_v1.py), LWF.Sr<LINE>k (kill with an own bound for X8, as emit_lwfam_kill_v1.py), the LOCAL ZEROS = groups of cells linked by state across common faces
(as fam_link_v4.py / fam_groups_v1.py), one tree per group that fills the box, with leaves outside the region where the box has parts without a mass: LWZ.FSr<LINE>, namespaces z<g> (g = smallest cell), bridge cells in LWZ.FSr<LINE>b;
form and statements of LWZ.FKr<line> (goodO, piece, kill over GFO (lwK.mkB RGB)).  Tree builder of emit_lwfast_v1.py.  Functions of emit_lw_v2.py.  Also OUTDIR/L<LINE>.npz = polynomials for the links with other boxes. env NC = cells a module, NB = bridge cells a module."""
import gzip, json, os, sys, time
FAM, LINE, OUT_ = sys.argv[1], int(sys.argv[2]), sys.argv[3]; PX = os.environ.get('PX', 'S'); NC_ = int(os.environ.get('NC', '12')); NBR = int(os.environ.get('NB', '12')); HERE_ = os.path.dirname(os.path.abspath(__file__))
sys.argv = [HERE_ + '/emit_lw_v2.py', 'K', 'FAMILY', FAM, 'all', OUT_, 'LWF.' + PX, str(NC_)]; __file__ = HERE_ + '/emit_lw_v2.py'
exec(compile(open(__file__).read().split('\nlines = [json.loads(l)')[0], __file__, 'exec'))
T_ = open(HERE_ + '/emit_lwfast_v1.py').read(); exec(compile(T_[T_.index("FAST = '''") + 10:T_.index("'''\ni = T_")], 'fast', 'exec'))
for i, l in enumerate(gzip.open(FAM, 'rt')):
    if i == LINE: r = json.loads(l); break
assert r['chart'] == 'LW1K' and r['om'] == 1; t0_ = time.time(); sh = lambda c: [Q(v) + (2 if i == SI else 0) for i, v in enumerate(c)]; cs = r['singles']; S = Set_(); bad = []
def mk(i, flip=False):
    """certificate of single cell i; flip = the mirror image (Q, D, N and the tenth unknown with the other sign)"""
    c = cs[i]; x = [complex(*v) for v in c[2]]; x = [-v for v in x[:3]] + x[3:] if flip else x; x.append(tenth([Q(v) for v in c[0]], x)); return cert([sh(c[0]), [Q(v) for v in c[1]], x, c[3], c[4]])
for i in range(len(cs)):
    try: S.add(mk(i))
    except AssertionError as ex: bad.append((i, str(ex)[:160]))
if bad: print('NOT CERTIFIED', LINE, len(bad), bad[:3]); sys.exit(4)
n = len(cs); bx = [[Q(v) for v in b] for b in r['box']]; V = (bx[0][1] - bx[0][0]) * (bx[1][1] - bx[1][0]) * (bx[2][1] - bx[2][0]); lo, hi = [tuple(int(v * E) for v in sh([b[k] for b in bx])) for k in (0, 1)]
vp = sum(8 * Q(q[1][0]) * Q(q[1][1]) * Q(q[1][2]) for q in (r.get('pruned') or [])) / V; vol = lambda L: sum(8 * Q(cs[i][1][0]) * Q(cs[i][1][1]) * Q(cs[i][1][2]) for i in L) / V
# ---- local zeros: cells linked by state across common faces; two parts of one zero in mirror images are brought to one image
FACE = []; SG = np.array([-1.] * 3 + [1.] * 6 + [-1.])[:, None]
for a in range(n):
    for b in range(a + 1, n):
        lo_ = [max(x, y) for x, y in zip(S.B[a][0], S.B[b][0])]; hi_ = [min(x, y) for x, y in zip(S.B[a][1], S.B[b][1])]
        if any(x > y for x, y in zip(lo_, hi_)) or sum(x < y for x, y in zip(lo_, hi_)) < 2: continue
        FACE.append((a, b, tuple((x + y) // 2 for x, y in zip(lo_, hi_))))
def groups():
    par = list(range(n)); near = []
    def fd(a):
        while par[a] != a: par[a] = par[par[a]]; a = par[a]
        return a
    for a, b, X in FACE:
        w = float(np.max(np.abs(S.evf(a, X) - S.evf(b, X)) / (S.FC[a][3] + S.FC[b][3]))); near.append(w)
        if w <= 1: par[fd(a)] = fd(b)
    G = {}
    for i in range(n): G.setdefault(fd(i), []).append(i)
    return sorted(G.values()), near
GR, near = groups(); FLIP = []
for _ in range(6):
    PT = sorted((L for L in GR if vol(L) + vp < 1), key=vol, reverse=True); hit = None
    for k in range(len(PT)):
        for L in PT[k + 1:]:
            A_, B_ = set(PT[k]), set(L); w = [float(np.max(np.abs(S.evf(a, X) - SG * S.evf(b, X)) / (S.FC[a][3] + S.FC[b][3]))) for a, b, X in FACE if (a in A_ and b in B_) or (a in B_ and b in A_)]
            if w and max(w) <= 1: hit = L; break
        if hit: break
    if not hit: break
    CC = [q for q in S.C]
    for i in hit: CC[i] = mk(i, True)
    FLIP += hit; S = Set_(); [S.add(q) for q in CC]; GR, near = groups()
OG = os.environ.get('ONLY'); USE = set(range(n))
if OG:       # one zero only (the group with cell ONLY), as a whole in the other image
    L = next(L for L in GR if int(OG) in L); CC = [q for q in S.C]
    for i in L: CC[i] = mk(i, i not in FLIP)
    print('OTHER IMAGE', LINE, 'group', L[0], 'cells', len(L), 'of them given in this image', sum(1 for i in L if i in FLIP)); S = Set_(); [S.add(q) for q in CC]; GR, near = groups(); GR = [L_ for L_ in GR if int(OG) in L_]; USE = set(GR[0]); assert sorted(USE) == sorted(L)
tc = time.time() - t0_
def kill3(q):
    a = [affc(q, j) for j in range(10)]; A3 = up(mag(a[3])); A = up(max(mag(a[j]) for j in (5, 6, 7))); B = up(mag(a[8])); M = up(mag(a[4])); m = down(low(a[4])); T = up(max(A3 / 19683, (Q(17, 16) * A3 + B) / 243, 3 * A / 1000000)); return (A3, A, B, T, M, m) if m - T > 0 and M + T <= 100 * (m - T) else None
def kill2(q):
    a = [affc(q, j) for j in range(10)]; A = up(max(mag(a[j]) for j in (3, 5, 6, 7))); B = up(mag(a[8])); M = up(mag(a[4])); m = down(low(a[4])); t = A / 32 + B / 128; return (A, B, M, m) if m - t > 0 and M + t <= 100 * (m - t) else None
# ---- cells
PFXN = 'LWF.%sr%d' % (PX, LINE); T = [cell_lean(i, S) for i in range(n)]; IM = ['FS3LW.TreeBV1', 'FS3LW.ChartK', 'FS3LW.CseKP']; M = []; WHO = '%s of the family of five zeros in the corner, chart LW1K, root box %d of %s (%s)' % ({'S': 'strip 45/64 <= |s| <= 1', 'R': 'rim 59/64 <= a <= 1, |s| <= 45/64', 'N': 'strip 45/64 <= |s| <= 1, one zero in the other image (d with the other sign),'}.get(PX, 'part ' + PX), LINE, os.path.basename(FAM), r['box'])
for k0 in range(0, n, NC_):
    R_ = [i for i in range(k0, min(n, k0 + NC_)) if i in USE]
    if not R_: continue
    cm = '%sc%d' % (PFXN, k0 // NC_); M.append(cm)
    write(cm, head(cm, WHO + ', single cells %s: fast row checks and `T1P`.  Standard axioms only.' % ' '.join(map(str, R_)), IM) + sum((T[i][0] for i in R_), []) + ['end %s' % PFXN, ''] + ['#print axioms %s.C%d.%s' % (PFXN, i, 'kill' if T[i][1] else 'ok') for i in R_] + [''])
todo = [i for i in range(n) if i in USE and not T[i][1]]; K2 = {i: kill2(S.C[i]) for i in todo}; K3 = {i: kill3(S.C[i]) for i in todo if not K2[i]}; good = [i for i in todo if K2[i] or K3[i]]; nokill = [i for i in todo if i not in good]
if good:
    mod = PFXN + 'k'; L = head(mod, WHO + ': `T1P` of single cells %s, with an own bound for `X8` (FS3LW.KillV2) or with the true size of the scalars (FS3LW.KillV3).  Standard axioms only.' % ' '.join(map(str, good)), ['%sc%d' % (PFXN, k) for k in sorted({i // NC_ for i in good})] + ['FS3LW.KillV2'] + (['FS3LW.KillV3'] if any(not K2[i] for i in good) else []))
    for i in good:
        z = 'kill_B2 lwK RGB L ok %s %s %s %s' % tuple(lq(v) for v in K2[i]) if K2[i] else 'kill_B3 lwK RGB (by decide +kernel) L ok %s %s %s %s %s %s' % tuple(lq(v) for v in K3[i])
        L += ['namespace C%d' % i, '/-- `T1P` at every zero of the cell -/', 'theorem kill : killedO %s T1P L := %s (by decide +kernel)' % (MKL, z), 'end C%d' % i, '']
    write(mod, L + ['end %s' % PFXN, ''] + ['#print axioms %s.C%d.kill' % (PFXN, i) for i in good] + ['']); M.append(mod)
print('CELLS', LINE, 'singles', n, 'pairs', len(r['pairs']), 'pruned', len(r.get('pruned') or []), 'kill module', len(good), 'by KillV3', sum(1 for i in good if not K2[i]), 'other image', len(FLIP), 'NO KILL', len(nokill), nokill[:8], 'worst %.4f' % max(q['w'] for q in S.C), 'cert %.0f s' % tc, flush=True)
# ---- polynomials for the links with other boxes
P = np.zeros((n, 10, 2, 165))
for a in range(n): p = S.FC[a][2]; P[a, :, :, :p.shape[2]] = p
np.savez_compressed('%s/L%d.npz' % (OUT_, LINE), idx=np.arange(n), num=np.array([c[5] for c in cs]), cen=np.array([f[0] for f in S.FC]), hw=np.array([f[1] for f in S.FC]), poly=P, rad=np.array([f[3] for f in S.FC]), DC=np.array([q['DC'] for q in S.C]))
print('GROUPS', LINE, len(GR), 'volumes', ' '.join('z%d:%d:%.4f' % (L[0], len(L), float(vol(L))) for L in GR), 'pruned %.4f' % float(vp), 'largest same %.3f' % max([w for w in near if w <= 1] or [0]), 'smallest other %.2f' % min([w for w in near if w > 1] or [99]), flush=True)
# ---- trees
KK = set(good); PFXN = 'LWZ.F%sr%d' % (PX, LINE); mods = set(); BR = []; BODY = []; AX = []; nt = 0
def lv(t): return [t[1]] if t[0] == 'leaf' else ([] if t[0] == 'out' else lv(t[-2]) + lv(t[-1]))
for idx in GR:
    g = idx[0]; v = vol(idx); t1 = time.time()
    if v < 1 and v + vp < 1 and (r['pairs'] or not vp): print('PART', LINE, 'z%d' % g, 'cells', len(idx), 'volume %.4f' % float(v), 'not tried'); continue
    S2 = Set_()
    for i in idx: S2.add(S.C[i])
    n0 = len(idx); t, G, nbr = tree(S2, lo, hi)
    if t is None: print('OPEN', LINE, 'z%d' % g, 'cells', n0, 'volume %.4f' % float(v), 'walls', len(G.open), 'holes', len(G.holes), str(G.holes[:1])[:200], flush=True); continue
    used = set(lv(t)); lf = lambda i: 'LWF.%sr%d.C%d' % (PX, LINE, idx[i]) if i < n0 else 'C%d' % i; TB = {i: cell_lean(i, S2) for i in range(n0, len(S2.C))}
    if any(not TB[i][1] for i in used if i >= n0) or any(idx[i] in nokill for i in used if i < n0): print('LEAF WITHOUT KILL', LINE, 'z%d' % g, flush=True); kb = False
    else: kb = True
    mods |= {'LWF.%sr%dc%d' % (PX, LINE, idx[i] // NC_) for i in range(n0)}
    if any(idx[i] in KK for i in used if i < n0): mods.add('LWF.%sr%dk' % (PX, LINE))
    G0 = GL.Glue([], None); allz = lambda t: lf(t[1]) + '.kill' if t[0] == 'leaf' else ('True.intro' if t[0] == 'out' else '(And.intro %s %s)' % (allz(t[-2]), allz(t[-1]))); nm = 'z%d' % g
    if TB: BR += ['namespace %s' % nm, ''] + sum((TB[i][0] for i in sorted(TB)), []) + ['end %s' % nm, '']
    BODY += ['namespace %s' % nm, '', '/-- the tree of %d cells, %d bridge cells -/' % (n0, nbr), 'noncomputable def q : It := ⟨%s, ⟨%s, %s⟩⟩' % (G0.lean(t, lambda i: lf(i) + '.L'), tr(lo), tr(hi)), '',
             'theorem good : goodO %s q := ⟨by decide +kernel, %s⟩' % (MKL, G0.lean_ok(t, lambda i: lf(i) + '.ok')), '', '/-- **exactly one zero for every mass of the box in the region** -/',
             'theorem piece : Piece (TS (GFO %s) q.t q.b) (MBk %s.M q.b) := pieceO _ q good' % (MKL, MKL), '']
    if kb: BODY += ['/-- **`T1P` at every zero of the piece** -/', 'theorem kill : ∀ y ∈ TS (GFO %s) q.t q.b, Z10 y.1 y.2 → T1P y := allO_TS _ T1P q.t q.b %s' % (MKL, allz(t)), '']
    BODY += ['end %s' % nm, '']; AX += ['#print axioms %s.%s.piece' % (PFXN, nm)] + (['#print axioms %s.%s.kill' % (PFXN, nm)] if kb else []); nt += 1
    print('TREE', LINE, nm, 'cells', n0, 'used', len([i for i in used if i < n0]), 'volume %.4f' % float(v), 'bridges', nbr, 'kill', kb, '%.1f s' % (time.time() - t1), flush=True)
if BODY:
    IM2 = IM + sorted(mods)
    if BR: write(PFXN + 'b2', head(PFXN + 'b2', WHO + ': bridge cells of the trees.  Standard axioms only.', IM) + BR + ['end %s' % PFXN, '']); IM2.append(PFXN + 'b2')
    write(PFXN, head(PFXN, WHO + ': one namespace `z<g>` per zero whose single cells fill the box (together with boxes outside the region): tree `q`, **`piece`** = exactly one zero over every mass of the box in the region `RGB`, **`kill`** = `T1P` at it.  Standard axioms only.', IM2) + BODY + ['end %s' % PFXN, ''] + AX + [''])
open('%s/cells.mods' % OUT_, 'w').write('\n'.join(M) + '\n'); print('DONE', LINE, 'cell modules', len(M), 'trees', nt, 'of', len(GR), '%.0f s' % (time.time() - t0_), flush=True)
