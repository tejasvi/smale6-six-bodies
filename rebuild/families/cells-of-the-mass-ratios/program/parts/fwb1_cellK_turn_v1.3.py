#!/usr/bin/env python3
"""(with turned cube roots: pieces with one zero or two zeros on inner boxes of the tree; every end box is the list of the pieces above it (FWSG.X.ofList).
One record RecK Kd KA (KA = TriHoldQ or T1P; C31K.KAX = KA or number 71 when a piece needs it) with all zeros of the list over the cell (and half-spaces HALF as in fwb1_cover_v2.py).
Joins: two end boxes that touch hold the same zeros; the groups of pieces with the same zeros are compared ONCE at one point of their common box (gj_at), which is good for all end boxes below; direct comparison (j1_same, jq_same, jq_diff, pair_of_two) or small one-zero boxes at the point, one per zero.
kind 'two' only, root_lo, root_hi, no nodes): every box is then an end box.
Modules: Lo Ho<ID>B (one zero), Lp Hp Lt Ht<ID>B (two zeros, fwb1_pair_v3.py), Lk Hk<ID>B (small boxes), Gc<ID> (pieces PQ.., end boxes PL..), Jg<ID>B (groups), Jl<ID>B (end boxes), UZ/Tq Eq Uq Vq<ID>; theorem FWSG.UZ.q<ID>.cell; list OUT/build_cell.txt.
Exit 4: nothing usable; 5: a one-zero piece without a kill (NOKILL.tsv); 6: a pair box without a kill (PAIRS.tsv); 3: end boxes without a join (NOJOIN.tsv); 7: the end boxes do not hold the same list (LIST.tsv)."""
import sys, os, pickle, gzip, time, itertools, collections, math, subprocess, fcntl, multiprocessing as mp
from math import gcd
from fractions import Fraction
import numpy as np
sys.set_int_max_str_digits(0); sys.setrecursionlimit(100000); HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [HERE]
import fwb1_chartZ_v1 as Z, fwb1_chartK_v1 as ZK, fwb1_onebox_fine_h5b as OB1, fwb1_t1box_v1 as TB
from fwb1_chartZ_v1 import T6, X, XT, MT, KR, IR, OR, ident, opt, others, lst, pr, full
ID, SRC, OUT, NP, CF = sys.argv[1:6]; NP = int(NP); t0 = time.time(); F = SRC + '/FWSG/'; os.makedirs(F + 'UZ', exist_ok=True); os.makedirs(OUT, exist_ok=True); H = pickle.load(gzip.open(CF)); U = 1 << 64; PERO, PERJ, PERL, JC, JM, PH = 24, 64, 256, 60, 480, 8
EX = [list(map(int, r)) for r in H['EX']]; UNK = H['unk']; CH = ident(EX, UNK); IJK = [int(v) for v in H['tree'][1:4]]; K7 = 'nodes' in H
Kd, k2 = ('(kZ FWSG.%s.C.σ)' % CH, '(k2Z FWSG.%s.C.σ)' % CH) if UNK[0] == 'Z' else ('FWSG.%s.Kd' % CH, 'k2P' if UNK == 'P' else '(k2S %s)' % UNK[1:]); KDf = Kd.replace('kZ ', 'FWSG.K.kZ ')
hpl = lambda J, j: 10 + j if j < J else 9 + j; say = lambda *a: print(ID, *a, '%.0f s' % (time.time() - t0), flush=True)
def i64(v): q = Fraction(v) * U; assert q.denominator == 1, v; return int(q)
key = lambda b: tuple((int(a), float(m), int(s)) for a, m, s in b['cuts'])
BX = [b for b in H['boxes'] if b['rc'] == 0 and b['C']]
if not BX: print(ID, 'NOTHING USABLE in', len(H['boxes']), 'boxes'); sys.exit(4)
TWO = sorted((b for b in BX if b['kind'].lower() == 'two' and None not in b['ci'] and None not in b['hi_']), key=lambda b: (b['number'], [tuple(c) for c in b['cuts']])); cnt = {}; NT = {}
for b in TWO: cnt[b['number']] = cnt.get(b['number'], -1) + 1; NT[id(b)] = '%sp%dc%d' % (ID, b['number'], cnt[b['number']])
ONEB = [b for b in BX if b['kind'].lower() == 'one']
# ---------------------------------------------------------------- the chart modules once per source folder
os.makedirs(F, exist_ok=True)
with open(F + '.lock_' + CH, 'w') as lk:
    fcntl.flock(lk, fcntl.LOCK_EX)
    if not os.path.exists(F + CH + '.done') and not os.path.exists(F + CH + 'K.lean'): (Z.chart(dict(EX=EX, UNK=UNK, rows_mono_py=H['rows_tree']), SRC) if UNK[0] == 'Z' else ZK.chart(EX, UNK, SRC))
    if not os.path.exists(F + CH + '.done'): open(F + CH + '.done', 'w').write('1\n')
mods = [('FWSG.' + CH, 0), ('FWSG.%sJ' % CH, 0), ('FWSG.%sJ_ok' % CH, 1), ('FWSG.%sK' % CH, 2)]
# ---------------------------------------------------------------- one zero: kill and text (functions of fwb1_cellS_v1.py)
KX71 = True; src = open(HERE + '/fwb1_cellS_v1.py').read(); a = src.index("fld = lambda s, i:"); b = src.index("import fcntl\n", a); exec(compile(src[a:b], 'cellS', 'exec'))
def onep(i):
    b = ONEB[i]; s = '%so%d' % (ID, i); C = {q: b['C'][q] for q in ('radN', 'rinN', 'cen_st', 'Y_st')}; c, h = [int(v) for v in b['ci']], [int(v) for v in b['hi_']]; k = kill1(C, c, h)
    if k is None: return i, None
    l, f = lines1(s, C, c, h, k); return i, dict(n=s, k=k[0], L=l, F=f, P=k[0] == 'T' and k[1]['kind'] == 'TP1', A=TB.odd_parts(k[1]) if k[0] == 'T' else [], np=k[1].get('n', 1) if k[0] == 'T' else 1)
R1 = {}
if ONEB:
    with mp.get_context('fork').Pool(NP) as PO: R1 = dict(PO.imap_unordered(onep, range(len(ONEB)), chunksize=1))
bad = [i for i in R1 if R1[i] is None]
if bad: open(OUT + '/NOKILL.tsv', 'w').write(''.join('%d\t%s\t%s\n' % (i, ONEB[i]['kind'], ONEB[i]['cuts']) for i in bad)); say('ONE-ZERO PIECES WITHOUT A KILL', len(bad)); sys.exit(5)
blk = {}; ONE = [R1[i] for i in range(len(ONEB))]
for g in range(0, len(ONE), PERO):
    m = ONE[g:g + PERO]; b = g // PERO; mods += [('FWSG.Lo%sB%04d' % (ID, b), 4), ('FWSG.Ho%sB%04d' % (ID, b), 11)]
    for p in m: blk[p['n']] = 'Ho%sB%04d' % (ID, b)
    As = sorted({x for p in m for x in p['A']}); wns = 'FWSG.WP.Ho%sB%04d' % (ID, b)   # lists of the parts of T1 (FWSG.OneP)
    open('%sLo%sB%04d.lean' % (F, ID, b), 'w').write('import PKL.CertF\nimport FWSG.Ch\nimport FWSG.%s\nimport FWSG.%sJ\n\n' % (CH, CH) + opt % 0 + '/-! # FWSG.Lo%sB%04d (famsWrapB1, generated by py/fwb1_cellK_v1.py): light certificates of one-zero pieces of %s, chart %s -/\n\nopen MixTM5 MixTMKitsW192 PKL PKL.Fast\n\n' % (ID, b, H['tree'], CH) + '\n'.join(p['L'] for p in m))
    open('%sHo%sB%04d.lean' % (F, ID, b), 'w').write('import FWSG.FactsB\n' + ('import FWSG.OneP\nimport FWSG.PrtW\n' if any(p['P'] for p in m) else '') + ('import C31K.K71ChartZV1\n' if any(p['k'] == 'X' for p in m) else '') + ('import FWSG.K71DirV1\n' if any('FWSG.K71D.kl_' in p['F'] for p in m) else '') + 'import FWSG.%sK\nimport FWSG.Lo%sB%04d\n\n' % (CH, ID, b) + opt % 4000000 + '/-! # FWSG.Ho%sB%04d (famsWrapB1, generated by py/fwb1_cellK_v1.py): held one-zero pieces of %s, chart %s -/\n\nopen PK2 PK2.RG GBC127A1.TP NKTube NKTube.DC10\n\n' % (ID, b, H['tree'], CH) + ('\n'.join(TB.lean_w(As, wns)) + '\n' if As else '') + '\n'.join(p['F'].replace('@NS@', wns) for p in m) + '\n#print axioms FWSG.C.%s.kl\n' % max(m, key=lambda p: p['P'])['n'])
P_ = {}
if TWO:
    r = subprocess.run([sys.executable, '-B', HERE + '/fwb1_pair_v3.py', ID, SRC, OUT, str(NP), '0', CF], env=dict(os.environ, K71='1'), stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True); print(r.stdout.strip().split('\n')[-1][:700], flush=True)
    if r.returncode: sys.exit(r.returncode)
    P_ = {l.split('\t')[0]: l.rstrip('\n').split('\t') for l in open(OUT + '/PAIRS.tsv')}; mods += [(l.split('\t')[0], int(l.split('\t')[1])) for l in open(OUT + '/build_pair.txt')]
KX2 = any(l[1][0] == 'X' for l in P_.values())   # a pair box with number 71 (FWSG.K.trix_two)
say(H['tree'], CH, 'pieces with one zero', len(ONEB), dict(collections.Counter(p['k'] for p in ONE)), 'T1 on parts', sum(p['P'] for p in ONE), 'with', sum(p['np'] for p in ONE if p['P']), 'parts, with two', len(TWO))
# ---------------------------------------------------------------- pieces and end boxes
def root_hull(d):
    """unchanged when only rounding differs"""
    import math, numpy as np
    LQ = math.log(251 / 125); q32 = lambda v, up: (lambda k_: float((np.ceil if up else np.floor)(v * 2. ** k_) / 2. ** k_))(min(62, 32 + max(0, int(np.ceil(-np.log2(v)))))); IJK = [int(c) for c in d['tree'][1:4]]; VT = np.array(d['V']).T.astype(float); w10 = math.log1p(2. ** -10); IV = np.linalg.inv(np.array([[1., 0, 0], [-1, 1, 0], [0, -1, 1]]) @ VT)
    lo_ = np.array([IJK[a] * LQ - w10 for a in range(3)]); hi_ = np.array([(IJK[a] + 1) * LQ + w10 for a in range(3)]); y0, y1 = np.minimum(IV * lo_, IV * hi_).sum(1), np.maximum(IV * lo_, IV * hi_).sum(1); LO, HI = [q32(math.exp(v), False) for v in y0], [q32(math.exp(v), True) for v in y1]
    t0, t1 = d.get('LOT', d['LO']), d.get('HIT', d['HI'])
    if max(abs(a / b - 1) for a, b in zip(list(t0) + list(t1), LO + HI)) < 1e-6: LO, HI = list(t0), list(t1)
    if list(d['LO']) == LO and list(d['HI']) == HI: return False
    if 'LOT' not in d: d['LOT'], d['HIT'] = d['LO'], d['HI']
    d['LO'], d['HI'] = LO, HI; return True
PC = []
for i, b in enumerate(ONEB): PC.append(dict(n=ONE[i]['n'], N=10, J=None, C=dict(cen_st=b['C']['cen_st']), rad=[int(v) for v in b['C']['radN']], rin=[int(v) for v in b['C']['rinN']], mod=blk[ONE[i]['n']], b=b))
for b in TWO:
    q = P_[NT[id(b)]][1]; PC.append(dict(n=NT[id(b)], N=20, J=int(b['J']), C=dict(cen_st=b['C']['cen_st']), rad=[int(v) for v in b['C']['radN']], rin=[int(v) for v in b['C']['rinN']], mod='Ht%sB%04d' % (ID, int(q[1:])) if q[0] == 'T' else 'Hq%sB%04d' % (ID, int(q[1:])) if q[0] == 'X' else 'Hp%sB%04d' % (ID, int(q)), kl='kl' if q[0] == 'T' else 'kx' if q[0] == 'X' else 'rq.ka', b=b))
for p in PC: p.update(c=[int(v) for v in p['b']['ci']], h=[int(v) for v in p['b']['hi_']], key=key(p['b']), nz=1 if p['N'] == 10 else 2); p['lo'] = [c - h for c, h in zip(p['c'], p['h'])]; p['hi'] = [c + h for c, h in zip(p['c'], p['h'])]
bykey = collections.defaultdict(list)
for k, p in enumerate(PC): bykey[p['key']].append(k)
LV, OPEN = [], []
if K7:
    NZ = len(H['znames'])
    for q in H['nodes']:
        if q['why'] == 'cut': continue
        kk = tuple((int(a), float(m), int(s)) for a, m, s in q['key']); ks = [k for d in range(len(kk) + 1) for k in bykey.get(kk[:d], [])]; lo, hi = [i64(v) for v in q['lo']], [i64(v) for v in q['hi']]
        (LV if q['why'] == 'closed' else OPEN).append(dict(key=kk, lo=lo, hi=hi, ks=ks, c=[(x + y) // 2 for x, y in zip(lo, hi)], h=[(y - x) // 2 for x, y in zip(lo, hi)]))
    root_hull(H); ROOT = [int(math.ldexp(v, 64)) for v in H['LO']], [int(math.ldexp(v, 64)) for v in H['HI']]
else:
    NZ = 2
    for k, p in enumerate(PC): LV.append(dict(key=p['key'], lo=p['lo'], hi=p['hi'], ks=[k], c=p['c'], h=p['h']))
    ROOT = [int(math.ldexp(v, 64)) for v in H['root_lo']], [int(math.ldexp(v, 64)) for v in H['root_hi']]
for i, q in enumerate(LV): q['n'] = '%sn%d' % (ID, i); assert all((x + y) % 2 == 0 for x, y in zip(q['lo'], q['hi']))
wrong = [q for q in LV if sum(PC[k]['nz'] for k in q['ks']) != NZ or any(PC[k]['lo'][a] > q['lo'][a] or q['hi'][a] > PC[k]['hi'][a] for k in q['ks'] for a in range(3))]
if wrong: open(OUT + '/LIST.tsv', 'w').write(''.join('%s\t%s\t%s\n' % (q['n'], q['key'], [PC[k]['n'] for k in q['ks']]) for q in wrong)); say('END BOXES THAT DO NOT HOLD THE LIST', len(wrong)); sys.exit(7)
n = len(LV); LO = [q['lo'] for q in LV]; HI = [q['hi'] for q in LV]; nm = [q['n'] for q in LV]
# ---------------------------------------------------------------- numbers at a point
a = src.index("def dg(cur):"); b = src.index("def at(i, j, P):", a); exec(compile(src[a:b], 'cellS', 'exec'))   # dg digits values Bl one divc dirr ball10 from_two pairpair
def zeros_at(p, V):
    if p['N'] == 10: return [np.array([complex(V[q], V[10 + q]) / 2. ** 64 for q in range(10)])]
    y = [complex(V[q], V[20 + q]) / 2. ** 64 for q in range(20)]; s_ = y[19] ** .5; h_ = lambda q: 1. if q == p['J'] else y[hpl(p['J'], q)]; return [np.array([y[q] + e * s_ * h_(q) for q in range(10)]) for e in (1, -1)]
W3 = np.exp(2j * np.pi / 3); dist = lambda x, y: float(np.max(np.abs(x - y) / np.maximum(np.maximum(np.abs(x), np.abs(y)), 1e-2 * max(np.median(np.abs(x)), 1e-3))))
def inter(ks):   # common box of pieces
    lo = [max(PC[k]['lo'][a] for k in ks) for a in range(3)]; hi = [min(PC[k]['hi'][a] for k in ks) for a in range(3)]; return lo, hi
NTU = 3 if UNK[0] == 'Z' else 1; S3_ = 1097817622920238380819884895107; TRN = set()   # S3_ = C31K.S3; TRN = pairs of groups with a turn
def turnz(x, t_): y = np.array(x); y[3:7] = y[3:7] * W3 ** t_; return y
def cmpT(t_, q1, q2):   # C31K.cmpT with E1 = E2 = 1
    s_ = 1 if t_ == 1 else -1; V, W, rin, rad = q1['V'], q2['V'], q1['rin'], [int(v) for v in q2['C']['radN']]; f = lambda s_, a, b, c, r1, r2, q: abs(-a * 2 ** 99 - s_ * S3_ * b - c * 2 ** 100) + abs(b) + r1 * 2 ** 99 + (S3_ + 1) * r2 + 2 ** 100 < q * 2 ** 100
    return all((f(s_, V[j], V[10 + j], W[j], rin[j] + 1, rin[10 + j] + 1, rad[j]) and f(-s_, V[10 + j], V[j], W[10 + j], rin[10 + j] + 1, rin[j] + 1, rad[10 + j])) if 3 <= j <= 6 else (abs(V[j] - W[j]) + rin[j] + 2 < rad[j] and abs(V[10 + j] - W[10 + j]) + rin[10 + j] + 2 < rad[10 + j]) for j in range(10))
def groups_at(ka, kb, P):
    """the pieces ka of one end box and kb of the other at P: components of pieces that hold the same zeros: list of (pieces a, pieces b, zeros [x], for every piece its zeros), or None when the lists differ"""
    A = [(k, z, e) for k in ka for e, z in enumerate(zeros_at(PC[k], values(PC[k], P)))]; B = [(k, z, e) for k in kb for e, z in enumerate(zeros_at(PC[k], values(PC[k], P)))]
    if len(A) != len(B): return None
    D3 = np.array([[[dist(turnz(x[1], t_), y[1]) for t_ in range(NTU)] for y in B] for x in A]); M = [int(np.argmin(r.min(1))) for r in D3]; TU = [int(np.argmin(D3[i, m])) for i, m in enumerate(M)]
    if len(set(M)) != len(M) or max(D3[i, m, t_] for i, (m, t_) in enumerate(zip(M, TU))) > 1e-3: return None
    ed = [(A[i][0], B[m][0]) for i, m in enumerate(M)]; comp = {}; f = {}
    def find(x):
        while f.setdefault(x, x) != x: x = f[x]
        return x
    for x, y in ed: f[find(('a', x))] = find(('b', y))
    for i, m in enumerate(M): comp.setdefault(find(('a', A[i][0])), []).append(i)
    return [(sorted({A[i][0] for i in c}), sorted({B[M[i]][0] for i in c}), [A[i][1] for i in c], [TU[i] for i in c]) for c in comp.values()]
def small(xs): return [dict(N=10, rin=[1 << 20] * 20, V=[int(z.real * 2. ** 64) for z in x] + [int(z.imag * 2. ** 64) for z in x]) for x in xs]
def fill(h):
    for q in h: q['X'] = ball10(q, q['V'])
    return h
def hfit(k, h, P):   # a piece against the small boxes: (room, values, indices of its zeros among h, data)
    p = PC[k]; V = values(p, P); zz = zeros_at(p, V); hz = [np.array([complex(q['V'][a], q['V'][10 + a]) / 2. ** 64 for a in range(10)]) for q in h]; ix = [int(np.argmin([dist(z, w) for w in hz])) for z in zz]
    if p['N'] == 10: return dirr(h[ix[0]], p, h[ix[0]]['V'], V), V, ix, None
    if ix[0] == ix[1]: return -9., V, ix, None
    m, Y = from_two(p, V, h[ix[0]]['X'], h[ix[1]]['X']); return m, V, ix, Y
def direct(ga, gb, P):
    """direct comparison of two groups at P: (room, data) or None"""
    A, B = [PC[k] for k in ga], [PC[k] for k in gb]; VA, VB = [values(p, P) for p in A], [values(p, P) for p in B]; t = [p['N'] for p in A], [p['N'] for p in B]
    if t == ([10], [10]): m1, m2 = dirr(A[0], B[0], VA[0], VB[0]), dirr(B[0], A[0], VB[0], VA[0]); return max(m1, m2), ('oo', 0 if m1 >= m2 else 1, VA, VB)
    if t == ([20], [20]): m, x, Y, Y2 = pairpair(A[0], B[0], (VA[0], VB[0])); return m, ('pp', x, Y, Y2, VA, VB)
    if t == ([20], [10, 10]): m, Y = from_two(A[0], VA[0], ball10(B[0], VB[0]), ball10(B[1], VB[1])); return m, ('po', 0, Y, VA, VB)
    if t == ([10, 10], [20]): m, Y = from_two(B[0], VB[0], ball10(A[0], VA[0]), ball10(A[1], VA[1])); return m, ('po', 1, Y, VA, VB)
    return None
GR = {}   # (pieces a, pieces b) -> dict(P, room, data, helper)
HLP = []; HK = None
def grid(lo, hi, s): return itertools.product(*[sorted({(lo[k] * (16 - q) + hi[k] * q) // 16 for q in s}) for k in range(3)])
def group_join(ga, gb):
    """the comparison of two groups at one point of their common box, direct or through small boxes"""
    global HK
    la, ha = inter(ga); lb, hb = inter(gb); lo, hi = [max(x, y) for x, y in zip(la, lb)], [min(x, y) for x, y in zip(ha, hb)]; best = None
    if any(l > h for l, h in zip(lo, hi)): return None
    for s in ((8,), (3, 13), (1, 5, 11, 15)) if (ga, gb) not in globals().get("DR", {}) else ():   # DR: the direct comparison was made before
        for P in grid(lo, hi, s):
            r = direct(ga, gb, P)
            if r and (best is None or r[0] > best[1][0]): best = (P, r)
        if best and best[1][0] > .05: break
    if best and best[1][0] > .01: return dict(P=best[0], room=best[1][0], d=best[1][1], h=None)
    ks = list(ga) + list(gb)
    for g, (P, h) in enumerate(HLP):
        if all(l <= p <= x for l, p, x in zip(lo, P, hi)):
            f = {k: hfit(k, h, P) for k in ks}
            if min(v[0] for v in f.values()) > .02 and set(z for k in ga for z in f[k][2]) == set(z for k in gb for z in f[k][2]): return dict(P=P, room=min(v[0] for v in f.values()), d=None, h=g, f=f)
    if HK is None: HK = OB1.Helper(H['rows_tree'], OUT + '/rows')
    C = []
    seen_ = set()   # from the middle outwards; a point with room above .3 is tried at once (before: always all points first, about 5 s a group)
    for st_ in ((8,), (3, 13), (0, 2, 5, 8, 11, 14, 16)):
        last_ = len(st_) > 2; C_ = []
        for P in grid(lo, hi, st_):
            if P in seen_: continue
            seen_.add(P); xs = [z for k in ga for z in zeros_at(PC[k], values(PC[k], P))]; h = fill(small(xs)); C_.append((min(hfit(k, h, P)[0] for k in ks), P, xs))
        C += C_
        S_ = sorted(C if last_ else C_, key=lambda z: -z[0]); S_ = S_[:8] + S_[8::max(1, len(S_) // 6)][:6] if last_ else S_[:3]   
        for m, P, xs in S_:
            if m < (-50. if last_ else .3): continue
            h = []
            for x in xs:
                b = HK.box(P, x)
                if b is None: break
                q = dict(N=10, C=b["C"], c=b["c"], h=b["h"], rin=[int(v) for v in b["C"]["rinN"]]); q["V"] = values(q, P); h.append(q)
            if len(h) < len(xs): continue
            fill(h); f = {k: hfit(k, h, P) for k in ks}
            if min(v[0] for v in f.values()) > .02: HLP.append((P, h)); return dict(P=P, room=min(v[0] for v in f.values()), d=None, h=len(HLP) - 1, f=f)
    return None
group_join0 = group_join
def group_join(ga, gb):
    """"""
    r0 = group_join0(ga, gb)
    if r0 is not None: return r0
    la, ha = inter(ga); lb, hb = inter(gb); lo, hi = [max(x, y) for x, y in zip(la, lb)], [min(x, y) for x, y in zip(ha, hb)]; best = None
    if any(l > h for l, h in zip(lo, hi)): return None
    GW = lambda d: itertools.product(*[sorted({(lo[k] * (d - q) + hi[k] * q) // d for q in range(d + 1)}) for k in range(3)])
    nd = sum(l < h for l, h in zip(lo, hi)); dd = 32 if nd <= 2 else 12
    for P in GW(dd):
        r = direct(ga, gb, P)
        if r and (best is None or r[0] > best[1][0]): best = (P, r)
    if best and best[1][0] > .002: say('WIDE direct', [PC[k]['n'] for k in ga], [PC[k]['n'] for k in gb], 'room %.4f' % best[1][0]); return dict(P=best[0], room=best[1][0], d=best[1][1], h=None)
    ks = list(ga) + list(gb); C = []
    for P in GW(dd):
        for sd in (ga, gb):
            xs = [z for k in sd for z in zeros_at(PC[k], values(PC[k], P))]; h = fill(small(xs)); C.append((min(hfit(k, h, P)[0] for k in ks), P, xs))
    C.sort(key=lambda z: -z[0]); got = -9.
    for m, P, xs in (C[:20] + C[20::max(1, len(C) // 40)][:60]):   # also points where the zeros of one side do not fit the other
        if m < -50.: continue
        h = []
        for x in xs:
            b = HK.box(P, x)
            if b is None: break
            q = dict(N=10, C=b['C'], c=b['c'], h=b['h'], rin=[int(v) for v in b['C']['rinN']]); q['V'] = values(q, P); h.append(q)
        if len(h) < len(xs): continue
        fill(h); f = {k: hfit(k, h, P) for k in ks}; g_ = min(v[0] for v in f.values()); got = max(got, g_)
        if g_ > .002: HLP.append((P, h)); say('WIDE small boxes', [PC[k]['n'] for k in ga], [PC[k]['n'] for k in gb], 'room %.4f' % g_); return dict(P=P, room=g_, d=None, h=len(HLP) - 1, f=f)
    say('WIDE nothing', [PC[k]['n'] for k in ga], [PC[k]['n'] for k in gb], 'best direct %.4f' % (best[1][0] if best else -9.), 'best with points %.4f' % C[0][0], 'best with small boxes %.4f' % got); return None
def group_turn(ga, gb):
    """a group with turns at one point of the common box: small boxes h (zeros as the pieces ga have them) and g (as gb have them)"""
    global HK
    la, ha = inter(ga); lb, hb = inter(gb); lo, hi = [max(x, y) for x, y in zip(la, lb)], [min(x, y) for x, y in zip(ha, hb)]; C = []
    if any(l > h for l, h in zip(lo, hi)): return None
    if HK is None: HK = OB1.Helper(H['rows_tree'], OUT + '/rows')
    for P in grid(lo, hi, (0, 2, 5, 8, 11, 14, 16)):
        xs = [z for k in ga for z in zeros_at(PC[k], values(PC[k], P))]; zb = [z for k in gb for z in zeros_at(PC[k], values(PC[k], P))]; ys, us = [], []
        for x in xs: d, m, t_ = min((dist(turnz(x, t_), y), m, t_) for m, y in enumerate(zb) for t_ in range(3)); ys.append(zb[m]); us.append(t_)
        hA, hB = fill(small(xs)), fill(small(ys)); C.append((min([hfit(k, hA, P)[0] for k in ga] + [hfit(k, hB, P)[0] for k in gb]), P, xs, ys, us))
    for m, P, xs, ys, us in sorted(C, key=lambda z: -z[0])[:8]:
        if m < .04: break
        h, g = [], []
        for x, y, t_ in zip(xs, ys, us):
            q = []
            for z in (x, y):
                b = HK.box(P, z)
                if b is None: break
                r_ = dict(N=10, C=b['C'], c=b['c'], h=b['h'], rin=[int(v) for v in b['C']['rinN']]); r_['V'] = [int(v) for v in values(r_, P)]; q.append(r_)
            if len(q) < 2 or t_ and not cmpT(t_, q[0], q[1]): break
            h.append(q[0]); g.append(q[1])
        if len(h) < len(xs): continue
        fill(h); fill(g); f = {k: hfit(k, h, P) for k in ga}; f.update({k: hfit(k, g, P) for k in gb})
        if min(v[0] for v in f.values()) > .02: HLP.extend([(P, h), (P, g)]); return dict(P=P, room=min(v[0] for v in f.values()), d=None, h=len(HLP) - 2, h2=len(HLP) - 1, us=us, f=f)
    return None
# ---------------------------------------------------------------- touching end boxes
prs = []; TOUCH = [set() for _ in range(n)]; face = []; order_ = sorted(range(n), key=lambda i: LO[i][0])
for x, i in enumerate(order_):
    for j in order_[x + 1:]:
        if LO[j][0] > HI[i][0]: break
        d = [min(HI[i][k], HI[j][k]) - max(LO[i][k], LO[j][k]) for k in range(3)]
        if min(d) < 0: continue
        prs.append((i, j)); TOUCH[i].add(j); TOUCH[j].add(i)
        if sum(v == 0 for v in d) <= 1: face.append((i, j))
fs = set(face)
def need(t):
    """the groups of two end boxes at a point of their common part"""
    i, j = t; lo, hi = [max(a, b) for a, b in zip(LO[i], LO[j])], [min(a, b) for a, b in zip(HI[i], HI[j])]; sh = set(LV[i]['ks']) & set(LV[j]['ks']); ka, kb = [k for k in LV[i]['ks'] if k not in sh], [k for k in LV[j]['ks'] if k not in sh]
    if not ka and not kb: return t, []
    for P in grid(lo, hi, (8, 3, 13, 5, 11)):
        g = groups_at(ka, kb, P)
        if g is not None: return t, [(tuple(x), tuple(y), any(u)) for x, y, _, u in g]
    return t, None
with mp.get_context('fork').Pool(NP) as PO: ND = dict(PO.map(need, prs, chunksize=4))
for t in ND:
    if ND[t]: TRN |= {(a, b) for a, b, u in ND[t] if u}; ND[t] = [(a, b) for a, b, _ in ND[t]]
TRN |= {(b, a) for a, b in TRN}; TURN = bool(TRN); say('groups with a turned cube root', len(TRN) // 2)
nog = [t for t in prs if ND[t] is None and t in fs]
# the comparisons on all lanes, direct ones first: (A) every group of a face directly (cheap); (B) faces that need no small boxes are joined first; (C) only the faces that no chain reaches then get small boxes, again on all lanes
TR_ = globals().get("TRN", set()); DR, PRE = {}, {}
def dir1(q):
    la, ha = inter(q[0]); lb, hb = inter(q[1]); lo, hi = [max(x, y) for x, y in zip(la, lb)], [min(x, y) for x, y in zip(ha, hb)]; best = None
    if any(l > h for l, h in zip(lo, hi)): return q, None
    for s in ((8,), (3, 13), (1, 5, 11, 15)):
        for P in grid(lo, hi, s):
            r = direct(q[0], q[1], P)
            if r and (best is None or r[0] > best[1][0]): best = (P, r)
        if best and best[1][0] > .05: break
    return q, (dict(P=best[0], room=best[1][0], d=best[1][1], h=None) if best and best[1][0] > .01 else None)
def pre1(q): r = group_join(*q); return q, r, (None if r is None or r["h"] is None else HLP[r["h"]])
def lanes(fn, L):
    if NP == 1 or len(L) < 2 * NP: return map(fn, L)
    with mp.get_context("fork").Pool(NP) as PO: return PO.map(fn, L, chunksize=max(1, min(16, len(L) // (8 * NP))))
def take(ga, gb):
    """the comparison made beforehand; its small boxes go into the common list, unless boxes that stand there already do it"""
    if DR.get((ga, gb)) is not None: return DR[(ga, gb)]
    if (ga, gb) not in PRE: return group_join(ga, gb)
    r, h_ = PRE[(ga, gb)]
    if h_ is None: return r
    la, ha = inter(ga); lb, hb = inter(gb); lo, hi = [max(x, y) for x, y in zip(la, lb)], [min(x, y) for x, y in zip(ha, hb)]; ks = list(ga) + list(gb)
    for g, (P, h) in enumerate(HLP):
        if all(l <= p <= x for l, p, x in zip(lo, P, hi)):
            try: f = {k: hfit(k, h, P) for k in ks}
            except Exception: continue
            if min(v[0] for v in f.values()) > .02 and set(z for k in ga for z in f[k][2]) == set(z for k in gb for z in f[k][2]): return dict(P=P, room=min(v[0] for v in f.values()), d=None, h=g, f=f)
    HLP.append(h_); return dict(r, h=len(HLP) - 1)
adj = [set() for _ in range(n)]; JN = {}
def chain(i, j, P):
    D = {i: None}; q = collections.deque([i])
    while q and j not in D:
        u = q.popleft()
        for v in adj[u]:
            if v not in D and (v == j or all(LO[v][d] <= P[d] <= HI[v][d] for d in range(3))): D[v] = u; q.append(v)
    if j not in D: return None
    c = []; u = D[j]
    while u != i: c.append(u); u = D[u]
    return c[::-1]
def conn(i, j):
    lo, hi = [max(a, b) for a, b in zip(LO[i], LO[j])], [min(a, b) for a, b in zip(HI[i], HI[j])]; near = TOUCH[i] & TOUCH[j]
    for P in itertools.product(*[sorted({lo[k], hi[k]} | {w for m in near for w in (LO[m][k], HI[m][k]) if lo[k] < w < hi[k]}) for k in range(3)]):
        c = chain(i, j, P)
        if c is not None: return P, c
    return None
fail = {}
def add(t, helpers=True):
    i, j = t; g = ND[t]
    if g is None: return False
    for ga, gb in g:
        if (ga, gb) in GR or (gb, ga) in GR: continue
        if (ga, gb) in fail: return False
        r = group_turn(ga, gb) if (ga, gb) in TRN else take(ga, gb)
        if r is None: fail[(ga, gb)] = 1; return False
        GR[(ga, gb)] = r
    JN[t] = g; adj[i].add(j); adj[j].add(i); return True
for t in sorted((t for t in prs if ND[t] is not None and not ND[t]), key=lambda t: (t not in fs, t)):   # the same pieces: nothing to compare
    if t in fs or conn(*t) is None: add(t)
if os.environ.get("PREJOIN", "1") == "1":
    DR = dict(lanes(dir1, sorted({g for t in face if ND[t] for g in ND[t] if g not in TR_}))); rest = []
    for t in sorted((t for t in face if ND[t]), key=lambda t: (sum(DR.get(g) is None for g in ND[t]), len(ND[t]), t)):
        if conn(*t) is None:
            if all(DR.get(g) is not None for g in ND[t]): add(t)
            else: rest.append(t)
    t1_ = time.time()
    if rest and HK is None: HK = OB1.Helper(H["rows_tree"], OUT + "/rows")   # once, before the lanes are forked
    say("helper kernel ready", round(time.time() - t1_, 1), "s")
    n0_ = len(rest); t0_ = time.time(); nr_ = 0; rd_ = 0
    while rest:   # rounds: faces without a common end box at the same time, then the chains are looked at again
        rest = [t for t in rest if conn(*t) is None]; us_, ba_, re_ = set(), [], []
        for t in rest:
            if t[0] in us_ or t[1] in us_: re_.append(t)
            else: us_.update(t); ba_.append(t)
        todo_ = sorted({g for t in ba_ for g in ND[t] if DR.get(g) is None and g not in TR_ and g not in PRE}); nr_ += len(todo_); rd_ += 1
        for q, r, h in lanes(pre1, todo_): PRE[q] = (r, h)
        for t in ba_:
            if conn(*t) is None: add(t)
        say("round", rd_, "faces", len(ba_), "groups", len(todo_), "left", len(re_), "s", round(time.time() - t0_, 1))
        rest = re_
    say("direct comparisons", sum(r is not None for r in DR.values()), "of", len(DR), "faces that need small boxes", n0_, "rounds", rd_, "groups with small boxes made", nr_, "without result", sum(r is None for r, h in PRE.values()), "seconds", round(time.time() - t0_))
for t in sorted((t for t in face if ND[t]), key=lambda t: (len(ND[t]), t)):
    if conn(*t) is None: add(t)
def allct():
    ct = [dict() for _ in range(n)]; miss = []
    for i, j in prs:
        if j in adj[i]: continue
        c = conn(i, j)
        if c is None: miss.append((i, j)); continue
        ct[i][j] = c; ct[j][i] = (c[0], c[1][::-1])
    return ct, miss
ct, miss = allct()
if miss:
    for t in miss:
        if conn(*t) is None: add(t)
    ct, miss = allct()
say('end boxes', n, 'open', len(OPEN), 'touching', len(prs), 'faces', len(face), 'joins of end boxes', len(JN), 'groups compared', len(GR), 'through small boxes', sum(r['h'] is not None for r in GR.values()), 'small boxes', sum(len(h) for _, h in HLP), 'faces with other lists', len(nog), 'without chain', len(miss), 'longest chain', max([len(c[1]) for q in ct for c in q.values()], default=0))
if miss: open(OUT + '/NOJOIN.tsv', 'w').write(''.join('%s\t%s\t%s\t%s\t%s\n' % (nm[i], nm[j], 'other list' if ND[(i, j)] is None else [([PC[k]['n'] for k in a], [PC[k]['n'] for k in b]) for a, b in ND[(i, j)]], LO[i], LO[j]) for i, j in miss)); sys.exit(3)
# ---------------------------------------------------------------- Lean
nl = lambda v: 'nat_lit %d' % v; b6 = lambda lo, hi: '⟨%s⟩' % ', '.join(nl(v) for k in range(3) for v in (lo[k], hi[k])); li = lambda v: '[%s]' % ', '.join(map(str, v)); bl = lambda Y: '[%s]' % ', '.join('⟨%d, %d, %d⟩' % (q.a, q.b, q.r) for q in Y); z3 = lambda v: '(%d, %d, %d)' % tuple(v)
hd = ['', 'set_option autoImplicit false', 'set_option maxRecDepth 1000000', 'set_option maxHeartbeats 0', '']; op = 'open FWSG FWSG.Z FWSG.K FWSG.X PK2 PK2.RG'; DK = '(by decide +kernel)'
KLN = 'C31K.KAX' if any(p['k'] == 'X' for p in ONE) or KX2 else 'KA'; kd1 = {p['n']: p['k'] for p in ONE}
L = ['import FWSG.PairC', 'import FWSG.FactsB'] + (['import C31K.TurnV1'] if TURN else []) + (['import C31K.K71ChartZV1'] if KLN != 'KA' else []) + ['import FWSG.' + b for b in sorted({p['mod'] for p in PC})] + hd + ['/-! # FWSG.Gc%s (famsWrapB1, generated by py/fwb1_cellK_v1.py): pieces and end boxes of %s -/' % (ID, H['tree']), '', 'namespace FWSG.PQ', '', op, '', 'noncomputable section', '']
for p in PC:
    if p['N'] == 20: t_ = 'C.%s.%s' % (p['n'], p['kl']); L.append('def %s : PcQ %s FWSG.%s.C %s := ofTwo (k := %s) (J := %d) (by norm_num) C.%s.T C.%s.c C.%s.h C.%s.okc rfl C.%s.cell %s' % (p['n'], Kd, CH, KLN, k2, p['J'], *[p['n']] * 5, t_ if KLN == 'KA' or p['kl'] == 'kx' else '(fun ρ u x a b c => C31K.kax_of_ka (%s ρ u x a b c))' % t_))
    else: L.append('def %s : PcQ %s FWSG.%s.C %s := ofOne C.%s.T C.%s.c C.%s.h C.%s.okc rfl C.%s.cell %s' % (p['n'], Kd, CH, KLN, *[p['n']] * 5, ('C.%s.kl' if KLN == 'KA' or kd1[p['n']] == 'X' else '(C31K.kx C.%s.kl)') % p['n']))
L += ['', 'end', '', 'end FWSG.PQ', '', 'namespace FWSG.PL', '', op, '', 'noncomputable section', '']; pq = lambda ks: '[%s]' % ', '.join('PQ.' + PC[k]['n'] for k in ks)
for q in LV: L.append(('def %s : PcQ %s FWSG.%s.C %s := ofList (C31K.tri %s) %s %s (C31K.inL_tri (by decide +kernel))' if TURN else 'def %s : PcQ %s FWSG.%s.C %s := ofList %s %s %s (by decide +kernel)') % (q['n'], Kd, CH, KLN, pq(q['ks']), z3(q['c']), z3(q['h'])))
open(F + 'Gc%s.lean' % ID, 'w').write('\n'.join(L + ['', 'end', '', 'end FWSG.PL', ''])); mods.append(('FWSG.Gc' + ID, 12))
hn = lambda g, e: '%sk%d%s' % (ID, g, 'abcdefgh'[e])
for g in range(0, len(HLP), PH):
    tl, th = [], []
    for k in range(g, min(g + PH, len(HLP))):
        for e, q in enumerate(HLP[k][1]): l_, h_ = OB1.lines(hn(k, e), q['C'], q['c'], q['h'], CH, UNK); tl.append(l_); th.append(h_)
    b = g // PH; open(F + 'Lk%sB%04d.lean' % (ID, b), 'w').write('import PKL.CertF\nimport FWSG.Ch\nimport FWSG.%s\nimport FWSG.%sJ\n\n' % (CH, CH) + opt % 0 + '/-! # FWSG.Lk%sB%04d (famsWrapB1, generated by py/fwb1_cellK_v1.py): light certificates of small one-zero boxes at join points of %s -/\n\nopen MixTM5 MixTMKitsW192 PKL PKL.Fast\n\n' % (ID, b, H['tree']) + '\n'.join(tl))
    open(F + 'Hk%sB%04d.lean' % (ID, b), 'w').write('import FWSG.FactsB\nimport FWSG.%sK\nimport FWSG.Lk%sB%04d\n\n' % (CH, ID, b) + opt % 4000000 + '/-! # FWSG.Hk%sB%04d (famsWrapB1, generated by py/fwb1_cellK_v1.py): small one-zero boxes at join points of %s -/\n\nopen PK2 PK2.RG GBC127A1.TP NKTube NKTube.DC10\n\n' % (ID, b, H['tree']) + '\n'.join(th)); mods += [('FWSG.Lk%sB%04d' % (ID, b), 4), ('FWSG.Hk%sB%04d' % (ID, b), 11)]
def mem(x): return 'List.mem_cons_self' if x == 0 else '(List.mem_cons_of_mem _ %s)' % mem(x - 1)
def j1(a, c, P, va, vc): return '(j1_same (P := %s) (V1 := %s) (V2 := %s) (E1 := 1) (E2 := 1) C.%s.cell C.%s.cell C.%s.okc C.%s.okc C.%s.loc rfl rfl rfl rfl Sw.len8 Sw.len8 ts8 ts8 %s %s %s).2' % (z3(P), li(va), li(vc), a, c, a, c, a, DK, DK, DK)
def pt(T, P, V, a, b, Va, Vb, Xa, Xb, Y): return '(pair_of_two (k := %s) (J := %d) (P := %s) (V := %s) (V1 := %s) (V2 := %s) (E := 1) (E1 := 1) (E2 := 1) (X1 := %s) (X2 := %s) (Y := %s) (by norm_num) C.%s.cell C.%s.cell C.%s.cell C.%s.okc C.%s.okc C.%s.okc C.%s.loc C.%s.loc rfl rfl rfl rfl rfl rfl Sw.len8 Sw.len8 Sw.len8 ts8 ts8 ts8 %s).2' % (k2, T['J'], z3(P), li(V), li(Va), li(Vb), bl(Xa), bl(Xb), bl(Y), T['n'], a, b, T['n'], a, b, a, b, ' '.join([DK] * 7))
Sp = lambda x: 'ZKp C.%s.T C.%s.c C.%s.h' % (x, x, x); Sz = lambda p: Sp(p['n']) if p['N'] == 10 else 'Z2 %d (%s)' % (p['J'], Sp(p['n'])); fl_ = lambda t: ' <| '.join(['lc (%s)' % x for x in t] + ['ln'])
gname = {}; gbox = {}
def gtext(ga, gb, r):
    if 'h2' not in r: return gtext0(ga, gb, r)
    P, A, B = r['P'], [PC[k] for k in ga], [PC[k] for k in gb]; la, ha = inter(ga); lb, hb = inter(gb); mid = lambda l, h: ([(x + y) // 2 for x, y in zip(l, h)], [(y - x) // 2 for x, y in zip(l, h)]); (ca, wa), (cb_, wb) = mid(la, ha), mid(lb, hb); gbox[(ga, gb)] = (ca, wa, cb_, wb); o = []; f = r['f']; fact = {}
    for g, gs in ((r['h'], ga), (r['h2'], gb)):
        h = HLP[g][1]
        for k in gs:
            p = PC[k]; m, V, ix, Y = f[k]; e = 'e%d' % len(fact); fact[k] = e
            if p['N'] == 10: o += ['  have %s : EqAt (%s) (%s) (rZ %s) := %s' % (e, Sp(hn(g, ix[0])), Sz(p), z3(P), j1(hn(g, ix[0]), p['n'], P, h[ix[0]]['V'], V))]
            else: o += ['  have %s : EqAt (%s \u222a %s) (%s) (rZ %s) := %s' % (e, Sp(hn(g, ix[0])), Sp(hn(g, ix[1])), Sz(p), z3(P), pt(p, P, V, hn(g, ix[0]), hn(g, ix[1]), h[ix[0]]['V'], h[ix[1]]['V'], h[ix[0]]['X'], h[ix[1]]['X'], Y))]
    for i, u in enumerate(r['us']):
        a, c = hn(r['h'], i), hn(r['h2'], i); va, vc = HLP[r['h']][1][i]['V'], HLP[r['h2']][1][i]['V']
        if u: o += ['  have t%d : C31K.TwAt %s (%s) (%s) (rZ %s) := (C31K.j1_turn (P := %s) (V1 := %s) (V2 := %s) (E1 := 1) (E2 := 1) %s C.%s.cell C.%s.cell C.%s.okc C.%s.okc C.%s.loc rfl rfl rfl rfl Sw.len8 Sw.len8 ts8 ts8 %s %s %s).2' % (i, 'true' if u == 1 else 'false', Sp(a), Sp(c), z3(P), z3(P), li(va), li(vc), 'true' if u == 1 else 'false', a, c, a, c, a, DK, DK, DK)]
        else: o += ['  have t%d : EqAt (%s) (%s) (rZ %s) := %s' % (i, Sp(a), Sp(c), z3(P), j1(a, c, P, va, vc))]
    def side(gs, go, first):   # terms Sb p (tri qs) for p in gs, qs = go
        def hz(z):
            for x, k in enumerate(go):
                ix = f[k][2]
                if z in ix: w = '(C31K.sb_up (%s (q := PQ.%s) %s %s))' % ('sb_eq' if len(ix) == 1 else ('sb_l', 'sb_r')[ix.index(z)], PC[k]['n'], fact[k], mem(x)); return ('(C31K.sb_tw t%d %s)' if first else "(C31K.sb_tw' t%d %s)") % (z, w) if r['us'][z] else ('(sb_h1 t%d.symm %s)' if first else '(sb_h1 t%d %s)') % (z, w)
            raise SystemExit('zero not found')
        return ['sb_h1 %s %s' % (fact[k], hz(f[k][2][0])) if len(f[k][2]) == 1 else 'sb_h2 %s %s %s' % (fact[k], hz(f[k][2][0]), hz(f[k][2][1])) for k in gs]
    return ['theorem %s : GJ (C31K.tri %s) (C31K.tri %s) %s %s %s %s := by' % (gname[(ga, gb)], pq(ga), pq(gb), z3(ca), z3(wa), z3(cb_), z3(wb))] + o + ['  exact C31K.gjT_at (P := %s) %s %s %s %s (%s) (%s)' % (z3(P), DK, DK, DK, DK, fl_(side(ga, gb, True)), fl_(side(gb, ga, False))), '']
def gtext0(ga, gb, r):
    P, A, B = r['P'], [PC[k] for k in ga], [PC[k] for k in gb]; la, ha = inter(ga); lb, hb = inter(gb); mid = lambda l, h: ([(x + y) // 2 for x, y in zip(l, h)], [(y - x) // 2 for x, y in zip(l, h)]); (ca, wa), (cb_, wb) = mid(la, ha), mid(lb, hb); gbox[(ga, gb)] = (ca, wa, cb_, wb); o = []
    if r['d']:
        d = r['d']
        if d[0] == 'oo': x, VA, VB = d[1:]; o = ['  have h1 : EqAt (%s) (%s) (rZ %s) := %s' % (Sz(A[0]), Sz(B[0]), z3(P), j1(A[0]['n'], B[0]['n'], P, VA[0], VB[0]) if x == 0 else '(%s).symm' % j1(B[0]['n'], A[0]['n'], P, VB[0], VA[0]))]; ta, tb = ['sb_eq (q := PQ.%s) h1 %s' % (B[0]['n'], mem(0))], ['sb_eq (q := PQ.%s) h1.symm %s' % (A[0]['n'], mem(0))]
        elif d[0] == 'pp':
            x, Y, Y2, VA, VB = d[1:]; a, c, va, vc = (A[0], B[0], VA[0], VB[0]) if x == 0 else (B[0], A[0], VB[0], VA[0]); ar = 'C.%s.cell C.%s.cell C.%s.okc C.%s.okc C.%s.loc rfl rfl rfl rfl Sw.len8 Sw.len8 ts8 ts8' % (a['n'], c['n'], a['n'], c['n'], a['n'])
            t = 'jq_same (P := %s) (V1 := %s) (V2 := %s) (E1 := 1) (E2 := 1) %s %s %s %s' % (z3(P), li(va), li(vc), ar, DK, DK, DK) if Y is None else 'jq_diff (P := %s) (V1 := %s) (V2 := %s) (E1 := 1) (E2 := 1) (Y := %s) (Y\' := %s) (by norm_num) %s %s %s %s %s %s' % (z3(P), li(va), li(vc), bl(Y), bl(Y2), ar, DK, DK, DK, DK, DK)
            o = ['  have h1 : EqAt (%s) (%s) (rZ %s) := (%s).2%s' % (Sz(A[0]), Sz(B[0]), z3(P), t, '' if x == 0 else '.symm')]; ta, tb = ['sb_eq (q := PQ.%s) h1 %s' % (B[0]['n'], mem(0))], ['sb_eq (q := PQ.%s) h1.symm %s' % (A[0]['n'], mem(0))]
        else:
            sd, Y, VA, VB = d[1:]; T, VT, S, VS = (A[0], VA[0], B, VB) if sd == 0 else (B[0], VB[0], A, VA); o = ['  have h1 : EqAt (%s ∪ %s) (%s) (rZ %s) := %s' % (Sz(S[0]), Sz(S[1]), Sz(T), z3(P), pt(T, P, VT, S[0]['n'], S[1]['n'], VS[0], VS[1], ball10(S[0], VS[0]), ball10(S[1], VS[1]), Y))]
            tt, ts = ['sb_two (q1 := PQ.%s) (q2 := PQ.%s) h1 %s %s' % (S[0]['n'], S[1]['n'], mem(0), mem(1))], ['sb_l (q := PQ.%s) h1 %s' % (T['n'], mem(0)), 'sb_r (q := PQ.%s) h1 %s' % (T['n'], mem(0))]; ta, tb = (tt, ts) if sd == 0 else (ts, tt)
    else:
        g, f = r['h'], r['f']; h = HLP[g][1]; fact = {}
        for k in list(ga) + list(gb):
            if k in fact: continue
            p = PC[k]; m, V, ix, Y = f[k]; e = 'e%d' % len(fact); fact[k] = e
            if p['N'] == 10: o += ['  have %s : EqAt (%s) (%s) (rZ %s) := %s' % (e, Sp(hn(g, ix[0])), Sz(p), z3(P), j1(hn(g, ix[0]), p['n'], P, h[ix[0]]['V'], V))]
            else: o += ['  have %s : EqAt (%s ∪ %s) (%s) (rZ %s) := %s' % (e, Sp(hn(g, ix[0])), Sp(hn(g, ix[1])), Sz(p), z3(P), pt(p, P, V, hn(g, ix[0]), hn(g, ix[1]), h[ix[0]]['V'], h[ix[1]]['V'], h[ix[0]]['X'], h[ix[1]]['X'], Y))]
        def side(gs, go):   # terms Sb p qs for p in gs, qs = go
            def hz(z):   # the small box z among the pieces go
                for x, k in enumerate(go):
                    ix = f[k][2]
                    if z in ix: return '(%s (q := PQ.%s) %s %s)' % ('sb_eq' if len(ix) == 1 else ('sb_l', 'sb_r')[ix.index(z)], PC[k]['n'], fact[k], mem(x))
                raise SystemExit('zero not found')
            return ['sb_h1 %s %s' % (fact[k], hz(f[k][2][0])) if len(f[k][2]) == 1 else 'sb_h2 %s %s %s' % (fact[k], hz(f[k][2][0]), hz(f[k][2][1])) for k in gs]
        ta, tb = side(ga, gb), side(gb, ga)
    return ['theorem %s : GJ %s %s %s %s %s %s := by' % (gname[(ga, gb)], pq(ga), pq(gb), z3(ca), z3(wa), z3(cb_), z3(wb))] + o + ['  exact gj_at (P := %s) %s %s %s %s (%s) (%s)' % (z3(P), DK, DK, DK, DK, fl_(ta), fl_(tb)), '']
GL = list(GR); gmod = {}
for g in range(0, len(GL), PERJ):
    m = 'Jg%sB%04d' % (ID, g // PERJ); part = GL[g:g + PERJ]; hs = sorted({GR[q][w_] // PH for q in part for w_ in ('h', 'h2') if GR[q].get(w_) is not None}); L = ['import FWSG.Gc' + ID] + ['import FWSG.Hk%sB%04d' % (ID, b) for b in hs] + hd + ['/-! # FWSG.%s (famsWrapB1, generated by py/fwb1_cellK_v1.py): groups of pieces of %s that hold the same zeros -/' % (m, H['tree']), '', 'namespace FWSG.JG', '', op, '']
    for q in part: gname[q] = 'g%s_%d' % (ID, GL.index(q)); gmod[q] = m; L += gtext(*q, GR[q])
    open(F + m + '.lean', 'w').write('\n'.join(L + ['end FWSG.JG', ''])); mods.append(('FWSG.' + m, 13))
jm = {}; TL = list(JN)
for g in range(0, len(TL), PERL):
    m = 'Jl%sB%04d' % (ID, g // PERL); part = TL[g:g + PERL]; us = {gmod[q if q in GR else (q[1], q[0])] for t in part for q in JN[t]}; L = ['import FWSG.Gc' + ID] + ['import FWSG.' + x for x in sorted(us)] + hd + ['/-! # FWSG.%s (famsWrapB1, generated by py/fwb1_cellK_v1.py): joins of end boxes of %s from the groups of their pieces -/' % (m, H['tree']), '', 'namespace FWSG.JQ', '', op, '']
    for t in part:
        i, j = t; A, B = LV[i]['ks'], LV[j]['ks']; ta, tb = {}, {}
        for q in JN[t]:
            ga, gb = q; w = q in GR; r = q if w else (gb, ga); nmg = 'JG.%s%s' % (gname[r], '' if w else '.swap'); sub = lambda gs, ks: '(%s)' % fl_([mem(ks.index(k)) for k in gs])
            if TURN: nmg = nmg if 'h2' in GR[r] else '(C31K.gjT_of JG.%s)%s' % (gname[r], '' if w else '.swap'); sub = (lambda s0: lambda gs, ks: '(C31K.tri_mono %s)' % s0(gs, ks))(sub)
            mt_ = (lambda x: '(C31K.mem_tri %s)' % mem(x)) if TURN else mem
            for k in ga: ta[k] = 'sm_g %s %s %s %s %s' % (nmg, DK, DK, mt_(ga.index(k)), sub(gb, B))
            for k in gb: tb[k] = "sm_g' %s %s %s %s %s" % (nmg, DK, DK, mt_(gb.index(k)), sub(ga, A))
        L += ['theorem %s__%s : ∀ z : (Fin 3 → ℝ) × (ℕ → ℂ), z.1 ∈ Bx PL.%s.c PL.%s.h → z.1 ∈ Bx PL.%s.c PL.%s.h → (z ∈ PL.%s.Z ↔ z ∈ PL.%s.Z) :=' % (nm[i], nm[j], nm[i], nm[i], nm[j], nm[j], nm[i], nm[j]),
              ('  leaf_join (ps := C31K.tri %s) (qs := C31K.tri %s) (c := %s) (h := %s) (c\' := %s) (h\' := %s) (hb := C31K.inL_tri %s) (hb\' := C31K.inL_tri %s) (C31K.sm_tri (%s)) (C31K.sm_tri (%s))' % (pq(A), pq(B), z3(LV[i]['c']), z3(LV[i]['h']), z3(LV[j]['c']), z3(LV[j]['h']), DK, DK, fl_([ta.get(k) or 'sm_same (C31K.mem_tri %s)' % mem(B.index(k)) for k in A]), fl_([tb.get(k) or 'sm_same (C31K.mem_tri %s)' % mem(A.index(k)) for k in B]))) if TURN else
              '  leaf_join (ps := %s) (qs := %s) (c := %s) (h := %s) (c\' := %s) (h\' := %s) (hb := %s) (hb\' := %s) (%s) (%s)' % (pq(A), pq(B), z3(LV[i]['c']), z3(LV[i]['h']), z3(LV[j]['c']), z3(LV[j]['h']), DK, DK, fl_([ta.get(k) or 'sm_same ' + mem(B.index(k)) for k in A]), fl_([tb.get(k) or 'sm_same ' + mem(A.index(k)) for k in B])), '']
        jm[t] = ('JQ.%s__%s' % (nm[i], nm[j]), 'FWSG.' + m, 0); jm[(j, i)] = ('JQ.%s__%s' % (nm[i], nm[j]), 'FWSG.' + m, 1)
    open(F + m + '.lean', 'w').write('\n'.join(L + ['end FWSG.JQ', ''])); mods.append(('FWSG.' + m, 14))
# ---------------------------------------------------------------- the union (text of fwb1_cellS_v1.py), stages 15 to 17
a = src.index("C_ = [p['c'] for p in LV]; addr = [0] * n"); b = src.index("src = open(HERE + '/fwb1_unionQ_v3.py').read()", a); u = src[a:b].replace('py/fwb1_cellS_v1.py', 'py/fwb1_cellK_v1.py').replace("('FWSG.UZ.Tq' + ID, 14)", "('FWSG.UZ.Tq' + ID, 15)").replace("('FWSG.UZ.' + m, 15)", "('FWSG.UZ.' + m, 16)").replace("('FWSG.UZ.Uq' + ID, 16)", "('FWSG.UZ.Uq' + ID, 17)").replace('BOTH ZEROS OF', 'ALL ZEROS OF THE LIST OF').replace('both zeros over every mass', 'all zeros of the list over every mass').replace('two over a mass', 'all zeros of the list'); u = u.replace('.C KA)', '.C %s)' % KLN).replace('RecK Kd KA M Zs', 'RecK Kd %s M Zs' % KLN).replace('→ KA y :=', '→ %s y :=' % KLN); assert KLN == 'KA' or not __import__('re').search(r'\bKA\b', u); exec(compile(u, 'union', 'exec'))
# ---------------------------------------------------------------- the cover
if K7:   # end boxes trimmed to the cell, margins and half-spaces as in fwb1_cover_v2.py
    cs = open(HERE + '/fwb1_cover_v2.py').read(); a = cs.index("# half-spaces (p, q, n): p <= q m^n"); b = cs.index("KA = os.path.exists(OUT + '/kill.txt')", a); ncl = n; L_ = [dict(key=q['key'], ci=q['c'], hi_=q['h']) for q in LV] + [dict(key=q['key'], lo=[x / U for x in q['lo']], hi=[x / U for x in q['hi']], L=q['lo'], H=q['hi']) for q in OPEN]; ADR = {nm[i]: addr[i] for i in range(n)}
    G_ = dict(ADR=ADR, L_=L_, ncl=ncl, I=lambda x: int(math.ldexp(x, 64)), LO=ROOT[0], HI=ROOT[1], IJK=IJK, EX=EX, U=U, ID=ID, gcd=gcd, os=os, math=math, itertools=itertools)
    exec(compile(cs[a:b], 'cover', 'exec'), G_); g = G_; tp = g['top'](g['tr']); hs = lambda h: '⟨nat_lit %d, nat_lit %d, (%d, %d, %d)⟩' % (h[0], h[1], *h[2]); ll = lambda c: '[%s]' % ', '.join('[%s]' % ', '.join(map(str, x)) for x in c); v3 = g['v3']; O = g['O']
    L = ['import FWSG.UZ.Uq' + ID] + hd + ['/-! # FWSG.UZ.Vq%s (famsWrapB1, generated by py/fwb1_cellK_v1.py): the cell c%d%d%d lies in the masses of the record of %s (%s) and %d open boxes -/' % (ID, *IJK, H['tree'], ' '.join(H['znames']), len(O)), '', 'namespace ' + ns, '', op + ' Set', '', 'noncomputable section', '',
         '/-- the cell c%d%d%d of the grid 251/125 with a margin of 2^-11, and m3 at most 264 (1 + 2^-11)%s -/' % (*IJK, ', and the half-spaces ' + os.environ['HALF'] if os.environ.get('HALF') else ''), 'def A : List Hs := [%s]' % ', '.join(hs(h) for h in g['A']), '/-- products of half-spaces of the cell -/', 'def D : List Hs := [%s]' % ', '.join(hs(g['prod'](g['HP'][m][0])) for m in g['D']), '/-- the open boxes, in units 2^-64 -/', 'def O : List (FWSG.Tree.V3 × FWSG.Tree.V3) := [%s]' % ', '.join('(%s, %s)' % (v3(l), v3(h)) for l, h in O), '']
    L += ['def tr%d : FWSG.Tree.Tr := %s' % (i, s) for i, s in enumerate(g['defs'])] + ['/-- the cuts -/', 'def tr : FWSG.Tree.Tr := ' + tp, '', '/-- **the cell lies in the masses of the record and the open boxes** -/', 'theorem cov : Rg A ⊆ M ∪ ⋃ b ∈ O, OB FWSG.%s.C b :=' % CH, '  coverQ (C := FWSG.%s.C) (D := D) (lo := %s) (hi := %s)' % (CH, v3(ROOT[0]), v3(ROOT[1])), '    (cb := %s)' % ll(g['cb']), '    (cd := %s) (tr := tr)' % ll([g['HP'][m][0] for m in g['D']]), '    fit' + ' (by decide +kernel)' * 6, '']
    if not O: L += ['/-- **all zeros of the list over exactly the cell** -/', 'theorem cell : RecK Kd %s (Rg A) (Zs ∩ Prod.fst ⁻¹\' Rg A) := cellQ rq cov' % KLN, '']
    L += ['end', '', 'end ' + ns, '', '#print axioms %s.cov' % ns] + ([] if O else ['#print axioms %s.cell' % ns]) + ['']; open(F + 'UZ/Vq%s.lean' % ID, 'w').write('\n'.join(L)); mods.append(('FWSG.UZ.Vq' + ID, 18))
else:
    cs = open(HERE + '/fwb1_unionQ_v3.py').read(); a = cs.index("# coverage: tree of cuts from the root box, the cell exactly"); b = cs.index("open(OUT + '/build_unionQ.txt', 'w')", a); keep = PC, X; PC = [dict(cuts=[tuple(z) for z in PC[q['ks'][0]]['b']['cuts']]) for q in LV]; exec(compile(cs[a:b].replace('RecK Kd KA (Rg A)', 'RecK Kd %s (Rg A)' % KLN).replace('py/fwb1_unionQ_v3.py', 'py/fwb1_cellK_v1.py').replace("('FWSG.UZ.Vq' + ID, 17)", "('FWSG.UZ.Vq' + ID, 18)"), 'cover', 'exec')); PC, X = keep
seen = set(); mods = [m for m in mods if not (m[0] in seen or seen.add(m[0]))]; open(OUT + '/build_cell.txt', 'w').write(''.join('%s\t%d\n' % m for m in mods))
s = '%s %s zeros %d: %d end boxes, pieces %d with one zero and %d with two, %d comparisons of groups (%d through %d small boxes), open boxes %d, modules %d, %.0f s' % (ID, H['tree'], NZ, n, len(ONEB), len(TWO), len(GR), sum(r['h'] is not None for r in GR.values()), sum(len(h) for _, h in HLP), len(O), len(mods), time.time() - t0); open(OUT + '/SUMMARY_cell.txt', 'w').write(s + '\n'); print(s)
