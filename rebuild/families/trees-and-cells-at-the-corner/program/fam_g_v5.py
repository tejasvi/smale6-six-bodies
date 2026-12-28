#!/usr/bin/env python3
"""fam_g_v5.py (as fam_g_v3.py, other text in the modules: boxes of three blocks of the corner, zeros a b c only, cells by seed_k_v1.py and tile_one_v1.py; numbers from 50000 for Op3.RGT, 60000 for Op4.RGU, 70000 for Op4.RGL)
fam_g_v3.py (as fam_g_v2.py; places without a cell are halved up to HOLED = 14 times in place of 6; for boxes of which a tree was not made; numbers LINE + 30000 for RGU, + 40000 for RGL)
fam_g_v2.py FAMILY.jsonl.gz LINE OUTDIR [OFFSET], environment RGK = T (Op3.RGT, as fam_g_v1.py), U or L (FS3LW.OpenV4: Op4.RGU / Op4.RGL, down to zeta = -.46 with the wall m1 = 1; kill FS3LW.KillV8)
fam_g_v1.py FAMILY.jsonl.gz LINE OUTDIR [OFFSET] (input 33b, outer band BD1, law W, chart LW1K, the five zeros round the curve K0391): EVERYTHING OF ONE ROOT BOX in one run, over the wide region FS3LW.Op3.RGT
(g <= 7/8, -.42 <= zeta <= .09, c <= 7/8, c g^5 <= 220437/2^20).  Number N = LINE + OFFSET.  From strip_v3.py.
Cells LWF.Gr<N>c<k>: C<i> with L, ok, kill (FS3LW.KillV6, else KillV7); a cell without certificate or without kill gets a higher setting or is halved (new cells at the end of the list).  LOCAL ZEROS = groups of cells linked by state across common faces.
Trees LWZ.GKr<N>, namespaces z<g> (g = smallest cell): q, good, piece, kill, for every zero whose single cells fill the whole box (up to places without a mass of the region).
The maker left out parts of a box for single zeros (other lists hold them there).  When a zero lacks a part that holds masses, the box is ALSO divided into part boxes in which every zero is complete or absent (places of double cells count as complete here): LWZ.GKr<N>P, namespaces p<k>z<g>, a tree for every
zero whose single cells fill the part box; `full5` in the pickle = the part boxes with all zeros.
OUTDIR/L<N>.npz (polynomials) and OUTDIR/W<N>.pkl = exact certificates: dict(cells = [(name, c0, h0, DC, poly, radN, module)], items = [(namespace, module, lo, hi, tree)], parts, box, groups, flip)."""
import gzip, json, os, pickle, signal, sys, time
FAM, LI, OUT_ = sys.argv[1], int(sys.argv[2]), sys.argv[3]; LINE = LI + (int(sys.argv[4]) if len(sys.argv) > 4 else 0); NC_ = 12; HERE_ = os.path.dirname(os.path.abspath(__file__))
sys.argv = [HERE_ + '/emit_lw_v2.py', 'K', 'FAMILY', FAM, 'all', OUT_, 'LWF.G', str(NC_)]; __file__ = HERE_ + '/emit_lw_v2.py'
exec(compile(open(__file__).read().split('\nlines = [json.loads(l)')[0], __file__, 'exec'))
RGK = os.environ.get('RGK', 'T'); assert RGK in 'TUL'; RGN = {'T': 'Op3.RGT', 'U': 'Op4.RGU', 'L': 'Op4.RGL'}[RGK]; KNM = ('kill_K6', 'kill_K7') if RGK == 'T' else ('kill_U6', 'kill_U7')
def _deeper():      # places without a cell beside the curved wall m1 = 1: halve up to HOLED times (the glue halves 6 times)
    import inspect, textwrap
    t = textwrap.dedent(inspect.getsource(GL.Glue._build)); u = t.replace('1000 + 6', '1000 + %d' % int(os.environ.get('HOLED', '14'))); assert u != t; exec(compile(u, 'build_deep', 'exec'), GL.__dict__); GL.Glue._build = GL.__dict__['_build']
_deeper()
gN, zA, zB, cN, eN = 917504, 440401 if RGK == 'T' else 482344, 94372, 917504, 220437; MKL = '(%s.mkO lwK %s)' % (RGN[:3], RGN)
def point(X):       # exact replica of FS3LW.Op3.ptL, chart K
    if X[0] < 1 or X[1] < 1: return False
    a, k, p, m = nums(X); e = X[0]; return e ** 2 * a * 2 ** 20 <= gN * 2 ** 192 and e ** 5 * k * 2 ** 20 <= cN * 2 ** 384 and e ** 8 * p * 2 ** 20 <= zB * 2 ** 576 and e ** 8 * m * 2 ** 20 <= zA * 2 ** 576 and e ** 15 * a ** 5 * 2 ** 20 <= eN * 2 ** 1280 and (RGK == 'T' or side_pt(e, a, p, m))
yN_ = lambda p, m: max(2 ** 576 + p - m, 0); bU_ = lambda G, p, m: (2 ** 768 + G ** 4) * yN_(p, m)
def side_pt(e, a, p, m):      # exact replica of the last two tests of FS3LW.Op4.exN
    G = e ** 2 * a; P_, M_ = e ** 8 * p, e ** 8 * m; return G * 2 ** 1152 <= bU_(G, P_, M_) and (27 * 2 ** 2304 <= 256 * yN_(P_, M_) ** 4 or (2 ** 768 <= 3 * G ** 4 if RGK == 'U' else 3 * G ** 4 <= 2 ** 768))
def side_out(lo, hi):         # exact replica of FS3LW.Op4.fitO, sideO in exO
    nl, nh = nums(lo), nums(hi); Gl, Gh = lo[0] ** 2 * nl[0], hi[0] ** 2 * nh[0]; P_, M_ = hi[0] ** 8 * nh[2], lo[0] ** 8 * nh[3]; U = yN_(P_, M_)
    return (bU_(Gl, P_, M_) < Gl * 2 ** 1152 and bU_(Gh, P_, M_) < Gh * 2 ** 1152) or (256 * U ** 4 < 27 * 2 ** 2304 and (3 * Gh ** 4 < 2 ** 768 if RGK == 'U' else 2 ** 768 < 3 * Gl ** 4))
def out(lo, hi):    # exact replica of FS3LW.Op3.outL, chart K
    a, k, p, _ = nums(lo); m = nums(hi)[3]; e = lo[0]; return e ** 2 * a * 2 ** 20 > gN * 2 ** 192 or e ** 5 * k * 2 ** 20 > cN * 2 ** 384 or e ** 8 * p * 2 ** 20 > zB * 2 ** 576 or e ** 8 * m * 2 ** 20 > zA * 2 ** 576 or e ** 15 * a ** 5 * 2 ** 20 > eN * 2 ** 1280 or (RGK != 'T' and side_out(lo, hi))
T_ = open(HERE_ + '/emit_lwfast_v1.py').read(); exec(compile(T_[T_.index("FAST = '''") + 10:T_.index("'''\ni = T_")], 'fast', 'exec'))
def kill6(q):
    """numbers for FS3LW.kill_K6"""
    a = [affc(q, j) for j in range(10)]; fr = lambda v, n: Q(-((-v.numerator * 2 ** n) // v.denominator), 2 ** n); X, Y = [fr(Q(q['c0'][b] + q['h0'][b], 2 ** 64), 12) for b in (0, 1)]
    W = fr(X ** 8, 20); H1 = fr(X ** 28 * Y ** 10, 20); H = fr(X ** 20 * Y ** 6, 20); Q1 = fr(X ** 64 * Y ** 20, 20); Q2 = fr(X ** 56 * Y ** 16, 20); be = fr(1 + X ** 8 * Y ** 4, 20)
    A3 = up(mag(a[3])); A = up(max(mag(a[j]) for j in (5, 6, 7))); B = up(mag(a[8])); M = up(mag(a[4])); m = down(low(a[4])); T = up(max(Q1 * A, H1 * A3, Q2 * (be ** 2 * (A + W * A)), H * (be * A3 + W * B)), 16)
    return (A3, A, B, T, M, m, X, Y, W, H1, H, Q1, Q2, be) if m - T > 0 and M + T <= 40 * (m - T) else None
import t1pf_twin_v4e_copy as TW
ONE_ = ((Q(1), Z), (Z, Z), (Z, Z), (Z, Z), Z); par_ = lambda q, b: ((Q(q['c0'][b], E), Z), *[((Q(q['h0'][b], E) if t == b else Z), Z) for t in range(3)], Z); add_ = lambda F_, G_: tuple((F_[i][0] + G_[i][0], F_[i][1] + G_[i][1]) for i in range(4)) + (F_[4] + G_[4],)
def pow_(F_, n):    # B3L.powA2
    R_ = ONE_
    for _ in range(n): R_ = TW.qafmul(R_, F_)
    return R_
def kill7(q):
    """numbers for FS3LW.kill_K7: R03 = X4 + E^28 a^10 X3, R13 = X4 + E^20 a^6 X3 + E^28 a^10 X3 + E^28 a^6 X8 as linear forms"""
    a = [affc(q, j) for j in range(10)]; fr = lambda v, n: Q(-((-v.numerator * 2 ** n) // v.denominator), 2 ** n); X, Y = [fr(Q(q['c0'][b] + q['h0'][b], 2 ** 64), 12) for b in (0, 1)]; pE, pa = par_(q, 0), par_(q, 1); mo = lambda i, l: TW.qafmul(pow_(pE, i), pow_(pa, l))
    r03 = add_(a[4], TW.qafmul(mo(28, 10), a[3])); r13 = add_(add_(add_(a[4], TW.qafmul(mo(20, 6), a[3])), TW.qafmul(mo(28, 10), a[3])), TW.qafmul(mo(28, 6), a[8])); W = fr(X ** 8, 20); Q1 = fr(X ** 64 * Y ** 20, 20); Q2 = fr(X ** 56 * Y ** 16, 20); be = fr(1 + X ** 8 * Y ** 4, 20)
    A = up(max(mag(a[j]) for j in (5, 6, 7))); T = up(max(Q1 * A, Q2 * (be ** 2 * (A + W * A))), 16); M = up(max(T, mag(r03), mag(r13), mag(a[4]))); m = down(min(low(r03), low(r13), low(a[4]))); return (A, T, M, m, X, Y, W, Q1, Q2, be) if m > 0 and M <= 40 * m else None
K67 = [0, 0]
def killt(q):
    k = kill6(q)
    if k: return (KNM[0],) + k
    k = kill7(q); return (KNM[1],) + k if k else None
def kill(q): return None
cell_lean0 = cell_lean
def cell_lean(i, S):
    L, _ = cell_lean0(i, S); K = killt(S.C[i]); j = L.index('end C%d' % i)
    if K: L[j:j] = ['/-- `T1P` at every zero of the cell -/', 'theorem kill : killedO %s T1P L := %s lwK rfl %s (by decide +kernel) L ok %s (by decide +kernel)' % (MKL, K[0], RGN, ' '.join(lq(v) for v in K[1:])), '']
    return L, K
import importlib.util as _iu
_sp = _iu.spec_from_file_location('rw', RF); RW = _iu.module_from_spec(_sp); _sp.loader.exec_module(RW); LAD = [(6, 3, 8, 6), (8, 3, 10, 6), (8, 5, 12, 8)]; HALV = NEWK = 0
def newton(P, x):
    """the zero at the parameters P (s as s + 2) from a near value, ten unknowns"""
    x = np.array(x, complex)
    for it in range(40):
        f = np.array(RW.rows(list(x), P), complex).reshape(-1); J = np.empty((10, 10), complex)
        for j in range(10): h = 1e-6 * max(1., F.DG.length(x[j])); y = x.copy(); y[j] += h; z = x.copy(); z[j] -= h; J[:, j] = (np.array(RW.rows(list(y), P), complex).reshape(-1) - np.array(RW.rows(list(z), P), complex).reshape(-1)) / (2 * h)
        d = F.DG.solve(J, f); x = x - d
        if np.max(F.DG.sizes(d) / np.maximum(1., F.DG.sizes(x))) < 1e-14: break
    return x
for i, l in enumerate(gzip.open(FAM, 'rt')):
    if i == LI: r = json.loads(l); break
assert r['chart'] == 'LW1K' and r['om'] == 1; t0_ = time.time(); sh = lambda c: [Q(v) + (2 if i == SI else 0) for i, v in enumerate(c)]; cs = [list(c) for c in r['singles']]; n00 = len(cs); assert all(Q(c[0][2]) - Q(c[1][2]) >= -2 for c in cs), 'a cell below s = -2'
def ten(c, flip=False): x = [complex(*v) for v in c[2]]; x = [-v for v in x[:3]] + x[3:] if flip else x; return x + [tenth([Q(v) for v in c[0]], x)]
def tryc(c, flip=False):
    why = None
    for key in LAD[LAD.index(tuple(c[4])) if tuple(c[4]) in LAD else 0:]:
        try: q = cert([sh(c[0]), [Q(v) for v in c[1]], ten(c, flip), c[3], list(key)])
        except AssertionError as ex: why = str(ex)[:120]; continue
        if killt(q): return q, key
        why = 'no kill'
    return None, why
def halves(c, k3):
    R = []
    for sg in (-1, 1): cc, hh = [Q(v) for v in c[0]], [Q(v) for v in c[1]]; hh[k3] /= 2; cc[k3] += sg * hh[k3]; y = newton([float(v) for v in sh(cc)], ten(c)); R.append([[str(v) for v in cc], [str(v) for v in hh], [[float(v.real), float(v.imag)] for v in y[:9]], c[3], [6, 3, 8, 6]] + list(c[5:]))
    return R
QQ = {}; i = 0; FROM = list(range(n00)); DEP = [0] * n00
while i < len(cs):
    q, key = tryc(cs[i])
    if q: NEWK += tuple(key) != tuple(cs[i][4]); cs[i][4] = list(key); QQ[i] = q; i += 1; continue
    if DEP[i] >= 6: print('NOT CERTIFIED', LINE, 'cell', i, cs[i][:2], key); sys.exit(4)
    best = None
    for k3 in range(3):
        R = halves(cs[i], k3); g_ = sum(tryc(c)[0] is not None for c in R)
        if best is None or g_ > best[0]: best = (g_, R)
        if g_ == 2: break
    cs[i] = best[1][0]; cs.append(best[1][1]); FROM.append(FROM[i]); DEP[i] += 1; DEP.append(DEP[i]); HALV += 1
n = len(cs); S = Set_(); [S.add(QQ[i]) for i in range(n)]; bx = [[Q(v) for v in b] for b in r['box']]; V = (bx[0][1] - bx[0][0]) * (bx[1][1] - bx[1][0]) * (bx[2][1] - bx[2][0]); lo, hi = [tuple(int(v * E) for v in sh([b[k] for b in bx])) for k in (0, 1)]
vol = lambda L: sum(8 * Q(cs[i][1][0]) * Q(cs[i][1][1]) * Q(cs[i][1][2]) for i in L) / V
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
GR, near = groups(); FLIP = []; vp = sum(8 * Q(q[1][0]) * Q(q[1][1]) * Q(q[1][2]) for q in (r.get('pruned') or [])) / V
for _ in range(8):
    PT = sorted((L for L in GR if vol(L) + vp < 1), key=vol, reverse=True); hit = None
    for k in range(len(PT)):
        for L in PT[k + 1:]:
            A_, B_ = set(PT[k]), set(L); w = [float(np.max(np.abs(S.evf(a, X) - SG * S.evf(b, X)) / (S.FC[a][3] + S.FC[b][3]))) for a, b, X in FACE if (a in A_ and b in B_) or (a in B_ and b in A_)]
            if w and max(w) <= 1: hit = L; break
        if hit: break
    if not hit: break
    CC = [q for q in S.C]; okf = True
    for i in hit:
        q, key = tryc(cs[i], i not in FLIP)
        if not q: okf = False; break
        CC[i] = q
    if not okf: print('IMAGE NOT CERTIFIED', LINE, hit[:4]); break
    FLIP = [i for i in FLIP if i not in hit] + [i for i in hit if i not in FLIP]; S = Set_(); [S.add(q) for q in CC]; GR, near = groups()
tc = time.time() - t0_
# ---- cells
PFXN = 'LWF.Gr%d' % LINE; T = [cell_lean(i, S) for i in range(n)]; assert all(t[1] for t in T); IM = ['FS3LW.TreeBV1', 'FS3LW.ChartK', 'FS3LW.CseKP', 'FS3LW.KillV7' if RGK == 'T' else 'FS3LW.KillV8']; M = []; WHO = 'zeros a, b, c (O0198 O0300 O0591) of law W round the curve K0391, those without a tree over the whole box until now, outer band BD1, chart LW1K, region %s, box %d (%s, %s)' % (RGN, LINE, r.get('name', '-'), r.get('from', '-'))
head0 = head
def head(mod, txt, imps): return [x.replace('generated by lw/py/emit_lw_v1.py from farS3s1b\'s cells; input 33b, BDP, law W next to S(0;1,2)', 'generated by lw/strip/py/fam_g_v5.py from farS3sL1\'s cells (seed_k_v1.py, tile_one_v1.py); input 33b, BD1, law W') for x in head0(mod, txt, imps)]
for k0 in range(0, n, NC_):
    R_ = range(k0, min(n, k0 + NC_)); cm = '%sc%d' % (PFXN, k0 // NC_); M.append(cm); write(cm, head(cm, WHO + ', single cells %d to %d: fast row checks and `T1P`.  Standard axioms only.' % (R_[0], R_[-1]), IM) + sum((T[i][0] for i in R_), []) + ['end %s' % PFXN, ''] + ['#print axioms %s.C%d.kill' % (PFXN, i) for i in R_] + [''])
print('CELLS', LINE, 'given', n00, 'cells', n, 'halved', HALV, 'other setting', NEWK, 'pairs', len(r['pairs']), 'pruned', len(r.get('pruned') or []), 'other image', len(FLIP), 'by K7', sum(1 for t in T if t[1][0] == KNM[1]), 'worst %.4f' % max(q['w'] for q in S.C), 'cert %.0f s' % tc, flush=True)
P = np.zeros((n, 10, 2, 165))
for a in range(n): p = S.FC[a][2]; P[a, :, :, :p.shape[2]] = p
np.savez_compressed('%s/L%d.npz' % (OUT_, LINE), idx=np.arange(n), num=np.array([c[5] for c in cs]), cen=np.array([f[0] for f in S.FC]), hw=np.array([f[1] for f in S.FC]), poly=P, rad=np.array([f[3] for f in S.FC]), DC=np.array([q['DC'] for q in S.C]))
print('GROUPS', LINE, len(GR), 'volumes', ' '.join('z%d:%d:%.4f' % (L[0], len(L), float(vol(L))) for L in GR), 'pruned %.4f' % float(vp), 'largest same %.3f' % max([w for w in near if w <= 1] or [0]), 'smallest other %.2f' % min([w for w in near if w > 1] or [99]), flush=True)
# ---- part boxes: the root box without the left-out boxes that hold masses of the region
sub_ = lambda t, k, v: t[:k] + (v,) + t[k + 1:]; meet = lambda p, b: all(max(p[0][k], b[0][k]) < min(p[1][k], b[1][k]) for k in range(3)); size_ = lambda b: Q((b[1][0] - b[0][0]) * (b[1][1] - b[0][1]) * (b[1][2] - b[0][2]), (hi[0] - lo[0]) * (hi[1] - lo[1]) * (hi[2] - lo[2]))
def empty(a, b, d=0):
    if out(a, b): return True
    if d >= 10 or any(point(tuple(x + (y - x) * f // 4 for x, y in zip(a, b))) for f in (1, 2, 3)): return False
    k = max(range(3), key=lambda j: Q(b[j] - a[j], hi[j] - lo[j])); m = (a[k] + b[k]) // 2; return empty(a, sub_(b, k, m), d + 1) and empty(sub_(a, k, m), b, d + 1)
ib = lambda q: (tuple(int((Q(a) - Q(h)) * E) for a, h in zip(sh(q[0]), q[1])), tuple(int((Q(a) + Q(h)) * E) for a, h in zip(sh(q[0]), q[1]))); PRB = [ib(q) for q in (r.get('pruned') or [])]; PAIRB = [ib(q) for q in r['pairs']]
def rest(b, L):
    L = [p for p in L if meet(p, b)]
    if not L: return [b]
    p = max(L, key=lambda p: size_((tuple(max(x, y) for x, y in zip(p[0], b[0])), tuple(min(x, y) for x, y in zip(p[1], b[1])))))
    for k in range(3):
        for v in (p[0][k], p[1][k]):
            if b[0][k] < v < b[1][k]: return rest((b[0], sub_(b[1], k, v)), L) + rest((sub_(b[0], k, v), b[1]), L)
    return []
EM = {}
def restm(b, L):
    """the parts of the box outside the boxes L that hold masses of the region"""
    R_ = []
    for x in rest(b, L):
        if x not in EM: EM[x] = empty(*x)
        if not EM[x]: R_.append(x)
    return R_
ZB = {g[0]: [S.B[i] for i in g] for g in GR}; WHOLE = {g: not restm((lo, hi), L) for g, L in ZB.items()}; PRM = [p for p in PRB if not empty(*p)]; CB = dict(ZB)
if r['pairs']:      # double cells cut the single cells of a zero into several groups: partial groups that share no place count as one for the division (a tree still needs the cells of one group)
    for g in sorted(CB, key=lambda g: -len(CB[g])):
        if g not in CB or WHOLE[g]: continue
        for h_ in [h_ for h_ in CB if h_ != g and not WHOLE[h_]]:
            if not any(meet(x, y) for x in CB[g] for y in CB[h_]): CB[g] = CB[g] + CB.pop(h_)
LACK = {g: restm((lo, hi), L + PAIRB) for g, L in CB.items()}
def split(b, d=0):
    bad = []
    for g, L in CB.items():
        if any(meet(x, b) for x in L): bad += restm(b, L + PAIRB)
    if not bad: return [b] if any(meet(x, b) for L in ZB.values() for x in L) else []
    assert d < 60, 'parts'; best = None
    for k in range(3):
        for m in {v for p in bad for v in (p[0][k], p[1][k]) if b[0][k] < v < b[1][k]}:
            b1, b2 = (b[0], sub_(b[1], k, m)), (sub_(b[0], k, m), b[1]); cr = sum(1 for p in bad if p[0][k] < m < p[1][k]); fr = max([size_(x) for x in (b1, b2) if not any(meet(p, x) for p in bad)] or [0]); w = (cr, -fr, abs(size_(b1) - size_(b2)), k, m)
            if best is None or w < best[0]: best = (w, b1, b2)
    return split(best[1], d + 1) + split(best[2], d + 1)
PARTS = split((lo, hi)) if any(LACK.values()) and (PRM or not r['pairs']) else []; PARTS = [b for b in PARTS if not empty(*b)]; NZ = [(sum(1 for L in ZB.values() if any(meet(x, b) for x in L) and not restm(b, L)), sum(1 for x in PAIRB if meet(x, b))) for b in PARTS]; FULL5 = [k for k, (a, b) in enumerate(NZ) if a >= 5 or b]
print('PARTS', LINE, 'left-out boxes', len(PRB), 'zeros whole', sum(WHOLE.values()), 'of', len(ZB), 'lacking a part', sum(bool(v) for v in LACK.values()), 'part boxes', len(PARTS), 'with five zeros or double cells', len(FULL5), 'volume of these %.4f' % float(sum(size_(PARTS[k]) for k in FULL5)), flush=True)
# ---- trees
class TimeOut(Exception): pass
def ring(*a): raise TimeOut()
signal.signal(signal.SIGALRM, ring); LIM = int(os.environ.get('TREELIM', '240')); SKIP = os.environ.get('SKIP', '').split(','); nt = 0; ITEMS = []; OPEN = []
def lv(t): return [t[1]] if t[0] == 'leaf' else ([] if t[0] == 'out' else lv(t[-2]) + lv(t[-1]))
for PSUF, LST in (('', [('z%d' % g[0], (lo, hi), g) for g in GR if WHOLE[g[0]]]), ('P', [('p%dz%d' % (k, g[0]), b, g) for k, b in enumerate(PARTS) for g in GR])):
    PFXN = 'LWZ.GKr%d%s' % (LINE, PSUF); mods = set(); BR = []; BODY = []; AX = []
    for nm, (pl, ph), idx0 in LST:
        idx = [i for i in idx0 if meet(S.B[i], (pl, ph))]; t1 = time.time()
        if not idx or restm((pl, ph), [S.B[i] for i in idx]): continue      # absent, or held by double cells in a part
        if nm in SKIP: OPEN.append((nm, 'left out')); print('OPEN', LINE, nm, 'left out', flush=True); continue      # a tree that was left out when the published file was made: its search had met the time limit
        S2 = Set_(); [S2.add(S.C[i]) for i in idx]; n0 = len(idx); signal.alarm(LIM)
        try: t, G, nbr = tree(S2, pl, ph)
        except TimeOut: t, G = None, None
        finally: signal.alarm(0); F.Kernel.fl = FL
        if t is None: OPEN.append((nm, 'time' if G is None else 'walls %d holes %d' % (len(G.open), len(G.holes)))); print('OPEN', LINE, nm, 'cells', n0, OPEN[-1][1], flush=True); continue
        used = set(lv(t)); lf = lambda i: 'LWF.Gr%d.C%d' % (LINE, idx[i]) if i < n0 else 'C%d' % i; TB = {i: cell_lean(i, S2) for i in range(n0, len(S2.C))}; assert all(TB[i][1] for i in used if i >= n0), 'a bridge cell as a leaf without a kill'
        mods |= {'LWF.Gr%dc%d' % (LINE, idx[i] // NC_) for i in range(n0)}; G0 = GL.Glue([], None); allz = lambda t: lf(t[1]) + '.kill' if t[0] == 'leaf' else ('True.intro' if t[0] == 'out' else '(And.intro %s %s)' % (allz(t[-2]), allz(t[-1])))
        if TB: BR += ['namespace %s' % nm, ''] + sum((TB[i][0] for i in sorted(TB)), []) + ['end %s' % nm, '']
        BODY += ['namespace %s' % nm, '', '/-- the tree of %d cells, %d bridge cells -/' % (n0, nbr), 'noncomputable def q : It := ⟨%s, ⟨%s, %s⟩⟩' % (G0.lean(t, lambda i: lf(i) + '.L'), tr(pl), tr(ph)), '',
                 'theorem good : goodO %s q := ⟨by decide +kernel, %s⟩' % (MKL, G0.lean_ok(t, lambda i: lf(i) + '.ok')), '', '/-- **exactly one zero for every mass of the box in the region** -/',
                 'theorem piece : Piece (TS (GFO %s) q.t q.b) (MBk %s.M q.b) := pieceO _ q good' % (MKL, MKL), '',
                 '/-- **`T1P` at every zero of the piece** -/', 'theorem kill : ∀ y ∈ TS (GFO %s) q.t q.b, Z10 y.1 y.2 → T1P y := allO_TS _ T1P q.t q.b %s' % (MKL, allz(t)), '', 'end %s' % nm, '']
        AX += ['#print axioms %s.%s.piece' % (PFXN, nm), '#print axioms %s.%s.kill' % (PFXN, nm)]; nt += 1; ITEMS.append((nm, PFXN, pl, ph, G0.lean(t, lambda i: lf(i) + '.L')))
        print('TREE', LINE, nm, 'cells', n0, 'used', len([i for i in used if i < n0]), 'bridges', nbr, '%.1f s' % (time.time() - t1), flush=True)
    if BODY:
        IM2 = IM + sorted(mods)
        if BR: write(PFXN + 'b2', head(PFXN + 'b2', WHO + ': bridge cells of the trees.  Standard axioms only.', IM) + BR + ['end %s' % PFXN, '']); IM2.append(PFXN + 'b2')
        write(PFXN, head(PFXN, WHO + ': one namespace per zero %s: tree `q`, **`piece`** = exactly one zero over every mass of the box in the region, **`kill`** = `T1P` at it.  Standard axioms only.' % ('and part box (`p<k>z<g>`)' if PSUF else 'whose single cells fill the box (`z<g>`)'), IM2) + BODY + ['end %s' % PFXN, ''] + AX + [''])
pickle.dump(dict(region=RGN, line=LINE, file=os.path.basename(FAM), li=LI, cells=[('C%d' % i, q['c0'], q['h0'], q['DC'], q['poly'], q['radN'], 'LWF.Gr%dc%d' % (LINE, i // NC_)) for i, q in enumerate(S.C)], items=ITEMS, box=(lo, hi), parts=PARTS, full5=FULL5, count=NZ, whole=[g for g in WHOLE if WHOLE[g]], lack=LACK, left_out=PRB, pair_boxes=PAIRB, groups=GR, flip=sorted(FLIP), given=FROM, open=OPEN, pairs=len(r['pairs'])), open('%s/W%d.pkl' % (OUT_, LINE), 'wb'), 4)
open('%s/cells.mods' % OUT_, 'w').write('\n'.join(M) + '\n'); print('DONE', LINE, 'cell modules', len(M), 'trees', nt, 'not made', len(OPEN), 'zeros', len(GR), 'parts', len(PARTS), '%.0f s' % (time.time() - t0_), flush=True)
