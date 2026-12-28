#!/usr/bin/env python3
"""fwb1_cellS_v1.py ID SRC OUT NP CERT.pkl.gz ..
a box on which both zeros also pass ALONE (finished one-zero kernel pk2fast_v4 on the same box, kill H or T1 for each) becomes two one-zero boxes (17 s in Lean instead of 36 s); the others stay boxes with two zeros (fwb1_pair_v3.py, environment ONLY).
Every leaf of the tree of cuts is one piece FWSG.X.ofList over its box (module FWSG.PairC); joins at one common point (one-zero with one-zero: j1_same; pair with pair: jq_same, jq_diff; pair with two one-zero boxes: pair_of_two; else two small one-zero boxes at the point);
joins that follow from a chain are left out.  Union, cover, cell as in fwb1_unionQ_v3.py.
Modules: Lo<ID>B, Ho<ID>B (one zero), Lp Hp Lt Ht<ID>B (two zeros), Lk Hk<ID>B (small boxes), Gc<ID> (pieces PQ.., leaves PL..), Jc<ID>B, UZ/Tq Eq Uq Vq<ID>: theorem FWSG.UZ.q<ID>.cell : RecK Kd KA (Rg A) ..; list OUT/build_cell.txt.
Exit 4: no usable box; 6: a box without a kill (PAIRS.tsv); 3: two touching leaves without a join (NOJOIN.tsv).  SPLIT=0: no splitting.  MARGIN as in unionQ."""
import sys, os, pickle, gzip, time, itertools, collections, math, subprocess, multiprocessing as mp
from math import gcd
from fractions import Fraction
import numpy as np
sys.set_int_max_str_digits(0); sys.setrecursionlimit(100000); HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [HERE]
import fwb1_chartZ_v1 as Z, fwb1_chartK_v1 as ZK, fwb1_onebox_fine_h5b as OB1, fwb1_t1box_v1 as TB
from fwb1_chartZ_v1 import T6, X, XT, MT, KR, IR, OR, ident, opt, others, lst, pr, full
ID, SRC, OUT, NP = sys.argv[1:5]; NP = int(NP); t0 = time.time(); F = SRC + '/FWSG/'; os.makedirs(F + 'UZ', exist_ok=True); os.makedirs(OUT, exist_ok=True); BX = []; H = None; U = 1 << 64; PERO, PERJ, JC, JM = 24, 64, 60, 480
for f in sys.argv[5:]: d = pickle.load(gzip.open(f)); H = H or d; BX += d['boxes']
EX = [list(map(int, r)) for r in H['EX']]; UNK = H['unk']; CH = ident(EX, UNK); IJK = [int(v) for v in H['tree'][1:4]]; nall = len(BX)
BX = sorted((b for b in BX if b['kind'].lower() == 'two' and b['rc'] == 0 and b['C'] and None not in b['ci'] and None not in b['hi_']), key=lambda b: (b['number'], [tuple(c) for c in b['cuts']])); cnt = {}; NAM = []
if not BX: print(ID, 'NO USABLE BOX in', nall, 'boxes'); sys.exit(4)
for b in BX: cnt[b['number']] = cnt.get(b['number'], -1) + 1; NAM.append('%sp%dc%d' % (ID, b['number'], cnt[b['number']]))
Kd, k2 = ('(kZ FWSG.%s.C.σ)' % CH, '(k2Z FWSG.%s.C.σ)' % CH) if UNK[0] == 'Z' else ('FWSG.%s.Kd' % CH, 'k2P' if UNK == 'P' else '(k2S %s)' % UNK[1:]); KDf = Kd.replace('kZ ', 'FWSG.K.kZ ')
hpl = lambda J, j: 10 + j if j < J else 9 + j
# ---------------------------------------------------------------- one zero alone: certificate and kill
fld = lambda s, i: (lambda f: -(f >> 1) if f & 1 else f >> 1)((int(s) >> (96 * i)) & ((1 << 96) - 1)); enc = lambda v: 2 * abs(v) + (v < 0)
nd = np.cos(np.pi * (np.arange(6) + .5) / 6); UU = np.array(list(itertools.product(nd, nd, nd))); E6 = np.array(T6); M6 = UU[:, 0:1] ** E6[:, 0] * UU[:, 1:2] ** E6[:, 1] * UU[:, 2:3] ** E6[:, 2]; T4 = MT.monos(4); E4 = np.array(T4); P4 = np.linalg.pinv(UU[:, 0:1] ** E4[:, 0] * UU[:, 1:2] ** E4[:, 1] * UU[:, 2:3] ** E4[:, 2]); ix4 = [T6.index(tuple(m)) if tuple(m) in T6 else T6.index(m) for m in T4]
TF = [(1, -1, 0, 1), (128, 64, 112, 129), (128, 64, -112, 129)]; SF = [(923, -1000, 0, 1000), (923, 1000, 0, 1000), (923, 0, 1000, 1000), (923, 0, -1000, 1000), (1306, -1000, -1000, 1415), (1306, -1000, 1000, 1415), (1306, 1000, -1000, 1415), (1306, 1000, 1000, 1415)]; FM = SF if UNK[0] == 'S' else TF
pl = others(int(UNK[1])) + [int(UNK[1])] if UNK[0] == 'Z' else [0, 1, 2, 3]; P1_, O1_ = full(*(Z.killprog(EX, int(UNK[1])) if UNK[0] == 'Z' else ZK.killprog(EX, UNK)))
def margin(C, c, h):   # smallest form / its size at the nodes
    y = np.array([(M6 @ (np.array([fld(C['cen_st'][l][0][0], a) for a in range(165)], float) + 1j * np.array([fld(C['cen_st'][l][0][1], a) for a in range(165)], float))) / 2. ** 64 for l in range(10)]); p = (np.array([float(v) for v in c]) + np.array([float(v) for v in h]) * UU) / 2. ** 64
    M = np.array([np.prod([p[:, a] ** EX[a][j] for a in range(3)], axis=0) for j in pl]); S = M[0] * (M[1] + M[2] + M[3]) + M[1] * (M[2] + M[3]) + M[2] * M[3]; ts = lambda q: M[0] * (M[1] * y[q] + M[2] * y[q + 1] + M[3] * y[q + 2]) + M[1] * (M[2] * y[q + 3] + M[3] * y[q + 4]) + M[2] * M[3] * y[q + 5]
    if UNK[0] == 'Z': T = y[3] ** 2 * (M[0] * (M[1] * y[4] + M[2] * y[5]) + M[1] * M[2] * y[6]) + M[3] * (M[0] * y[7] + M[1] * y[8] + M[2] * y[9])
    elif UNK == 'P': T = ts(4)
    else: t = ts(3); T = (y[9] * t) ** 2 * t; S = S ** 3
    margin.S = S; return np.min([(a * S + b * T.real - e * T.imag) / k for a, b, e, k in FM], axis=0)
FZF = os.environ.get('FZFAST') == '1'   # the converter fz_conv_v3.py makes the kill numbers posCs itself: with room above FZROOM they are not computed here (list left empty; a box that the converter leaves in the old form then needs a second run without FZFAST)
FZR = float(os.environ.get('FZROOM', '.04'))
KX71 = globals().get('KX71', False)   # set by fwb1_cellK_v1.py
def kill1(C, c, h):
    g = margin(C, c, h)
    if g.min() > 0:
        psi = P4 @ g ** -.5; ps = (sum(enc(int(round(float(v) * 2. ** 40)) << 24) << (96 * a) for v, a in zip(psi, ix4)), 0)
        if FZF and (g / margin.S).min() > FZR: return 'H', ps, []
        rad = [int(v) for v in C['radN']]; e = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
        inv = [XT.gparX(KR, [((0, 0, 0), c[a]), (e[a], h[a])]) for a in range(3)] + [XT.gdataX(KR, 96, T6, [])] * 11 + [XT.gwiden(XT.gdataX(KR, 96, T6, [(int(a), int(b)) for a, b in C['cen_st'][l]]), rad[l] + rad[10 + l]) for l in range(10)] + [XT.gdataX(KR, 96, T6, [ps])]; regs = X.tvalues(OR, inv, P1_); cs = []
        for q in O1_: m = X.tget(OR, regs, q); a, b = int(MT.c0(KR, m.cs[0][0])), int(MT.c0(KR, m.cs[0][1])); cs.append((a, b, 64, int(XT.gmagN(IR, XT.gsub(IR, m, XT.gcstD(IR, a, b, 64))))))
        if max(q[3] / q[0] if q[0] > 0 else 99. for q in cs) < 1: return 'H', ps, cs
    if UNK[0] in 'PZ':
        q = TB.one(C, c, h, EX, UNK)
        q = q or (TB.one_parts(C, c, h, EX, UNK, 8) if KX71 else None)   # T1 on at most 8 parts (FWSG.OneP; only for fwb1_cellK_v1.py, which writes the lists of the parts)
        if q: return 'T', q
        if KX71:   # k71box_v1.py, C31K.K71ChartZV1); then the kill of the cell is C31K.KAX
            import k71box_v1 as K71
            if os.environ.get('K71DIR', '1') == '1':   # the test of the real part alone (FWSG.K71DirV1), numbers by the float twin
                import fwb1_pair71_v3 as P73
                q = P73.kill_one(C, c, h, EX, UNK)
                if q: return 'X', q
            q = K71.kill(C, c, h, EX, UNK)
            if q: return 'X', q
            q = TB.one_parts(C, c, h, EX, UNK, int(os.environ.get('PARTS1', '256')))
            if q: return 'T', q
    return None
def lines1(s, C, c, h, k):
    l, f = OB1.lines(s, C, c, h, CH, UNK)
    if k[0] == 'H':
        l = l.replace('theorem ok : certOKF', 'noncomputable def ps : List (Nat × Nat) := [%s]\ntheorem ok : certOKF' % pr(k[1])); a = f.index('theorem all :'); f = f[:a] + 'noncomputable def posCs : List (ℤ × ℤ × ℕ × ℕ) := %s\n' % lst('((%d), (%d), %d, %d)' % q for q in k[2])
        if UNK[0] == 'Z': f += 'theorem all : OKC T c h ∧ LocP T D.%s.rinN ∧ FWSG.Z.CellZ FWSG.%s.C T ∧ ∀ y ∈ FWSG.Z.RegZ FWSG.%s.C T, Z10 y.1 y.2 → TriHoldQ y :=\n  FWSG.Z.cell_factsZ (ps := D.%s.ps) (posCs := posCs) FWSG.%s.ch D.%s.ok%s\ntheorem okc : OKC T c h := all.1\ntheorem loc : LocP T D.%s.rinN := all.2.1\ntheorem cell : FWSG.K.BoxK %s FWSG.%s.C T := FWSG.K.boxZ all.2.2.1\ntheorem kl : ∀ (ρ : Fin 3 → ℝ) (u : Fin 10 → ℂ) (x : ℕ → ℂ), (ρ, x) ∈ FWSG.K.ZK FWSG.%s.C T → (%s).Rel x u → Z10 ρ u → FWSG.X.KA (ρ, u) := fun ρ u x a b c => Or.inl (all.2.2.2 (ρ, u) ⟨a.1, x, a.2.1, b⟩ c)\n' % (s, CH, CH, s, CH, s, ' (by decide +kernel)' * 12, s, KDf, CH, CH, KDf)
        else: f += 'theorem all : OKC T c h ∧ LocP T D.%s.rinN ∧ FWSG.K.BoxK FWSG.%s.Kd FWSG.%s.C T ∧ ∀ (ρ : Fin 3 → ℝ) (u : Fin 10 → ℂ) (x : ℕ → ℂ), (ρ, x) ∈ FWSG.K.ZK FWSG.%s.C T → FWSG.%s.Kd.Rel x u → Z10 ρ u → TriHoldQ (ρ, u) :=\n  FWSG.K.cell_factsK (ps := D.%s.ps) (posCs := posCs) FWSG.%s.ch D.%s.ok%s\ntheorem okc : OKC T c h := all.1\ntheorem loc : LocP T D.%s.rinN := all.2.1\ntheorem cell : FWSG.K.BoxK FWSG.%s.Kd FWSG.%s.C T := all.2.2.1\ntheorem kl : ∀ (ρ : Fin 3 → ℝ) (u : Fin 10 → ℂ) (x : ℕ → ℂ), (ρ, x) ∈ FWSG.K.ZK FWSG.%s.C T → FWSG.%s.Kd.Rel x u → Z10 ρ u → FWSG.X.KA (ρ, u) := FWSG.X.ka_h all.2.2.2\n' % (s, CH, CH, CH, CH, s, CH, s, ' (by decide +kernel)' * 12, s, CH, CH, CH, CH)
        f += 'end FWSG.C.%s\n' % s
    elif k[0] == 'X':
        import k71box_v1 as K71
        if k[1].get('dir'): import fwb1_pair71_v3 as P73
        f = f.replace('end FWSG.C.' + s, '\n'.join((P73.lean_one if k[1].get('dir') else K71.lean)(k[1], CH, UNK, 'kl')) + '\nend FWSG.C.' + s)
    else:
        f = f.replace('end FWSG.C.' + s, '\n'.join(TB.lean_one(k[1], '(FWSG.K.roZ FWSG.%s.C.σ)' % CH if UNK[0] == 'Z' else 'FWSG.K.roP', 'FWSG.%s.ch.ok' % CH, 'kl', '∀ (ρ : Fin 3 → ℝ) (u : Fin 10 → ℂ) (x : ℕ → ℂ), (ρ, x) ∈ FWSG.K.ZK FWSG.%s.C T → (%s).Rel x u → Z10 ρ u → FWSG.X.KA (ρ, u)' % (CH, KDf))) + '\nend FWSG.C.' + s)
    return l, f
import fcntl
os.makedirs(F, exist_ok=True)
with open(F + '.lock_' + CH, 'w') as lk:   # the chart modules once per source folder (same lock as in fwb1_pair_v3.py)
    fcntl.flock(lk, fcntl.LOCK_EX)
    if not os.path.exists(F + CH + '.done') and not os.path.exists(F + CH + 'K.lean'): (Z.chart(dict(EX=EX, UNK=UNK, rows_mono_py=H['rows_tree']), SRC) if UNK[0] == 'Z' else ZK.chart(EX, UNK, SRC))
    open(F + CH + '.done', 'w').write('1\n')
KER = {}
def ker():
    if 'K' not in KER: KER['K'] = OB1.Helper(H['rows_tree'], OUT + '/rows').K
    return KER['K']
def split(i):
    b, s = BX[i], NAM[i]; K = ker(); J = int(b['J']); lo, hi = np.array(b['lo'], float), np.array(b['hi'], float); c0, h0 = (lo + hi) / 2, (hi - lo) / 2; y = np.array([complex(*v) for v in b['x0']]); r = y[19] ** .5; v = np.array([y[10 + q] if q < J else 1. if q == J else y[9 + q] for q in range(10)]); c, h = [int(v_) for v_ in b['ci']], [int(v_) for v_ in b['hi_']]; o = []
    for e, sg in (('a', 1), ('b', -1)):
        g0 = y[:10] + sg * r * v; x, res = K.zero(c0, g0, 30)
        if not res < 1e-9 or np.max(np.abs(x - g0)) > 1e-3 * max(1., np.max(np.abs(x))): return i, None
        try: g = K.cell(c0, h0, x, facs=(3., 1.7), certout=True)
        except np.linalg.LinAlgError: return i, None
        if g['rc'] != 0 or not g['worst'] < .97 or not g.get('cert'): return i, None
        C = {q: g['cert'][q] for q in ('radN', 'rinN', 'cen_st', 'Y_st')}; k = kill1(C, c, h)
        if k is None: return i, None
        l, f = lines1(s + e, C, c, h, k); o.append(dict(n=s + e, C=dict(cen_st=C['cen_st']), rad=[int(v_) for v_ in C['radN']], rin=[int(v_) for v_ in C['rinN']], worst=float(g['worst']), k=k[0], L=l, F=f))
    return i, o
SP = {}
if os.environ.get('SPLIT', '1') != '0':
    with mp.get_context('fork').Pool(NP) as PO: SP = {i: o for i, o in PO.imap_unordered(split, range(len(BX)), chunksize=1) if o}
print(ID, H['tree'], CH, 'boxes', len(BX), 'split', len(SP), 'kills of the one-zero boxes', dict(collections.Counter(p['k'] for o in SP.values() for p in o)), '%.0f s' % (time.time() - t0), flush=True)
mods = []; ONE = [p for i in sorted(SP) for p in SP[i]]; blk = {}
for g in range(0, len(ONE), PERO):
    m = ONE[g:g + PERO]; b = g // PERO; T_ = any(p['k'] == 'T' for p in m); mods += [('FWSG.Lo%sB%04d' % (ID, b), 4), ('FWSG.Ho%sB%04d' % (ID, b), 11)]
    for p in m: blk[p['n']] = 'Ho%sB%04d' % (ID, b)
    open('%sLo%sB%04d.lean' % (F, ID, b), 'w').write('import PKL.CertF\nimport FWSG.Ch\nimport FWSG.%s\nimport FWSG.%sJ\n\n' % (CH, CH) + opt % 0 + '/-! # FWSG.Lo%sB%04d (famsWrapB1, generated by py/fwb1_cellS_v1.py): light certificates of one-zero boxes of %s, chart %s -/\n\nopen MixTM5 MixTMKitsW192 PKL PKL.Fast\n\n' % (ID, b, H['tree'], CH) + '\n'.join(p['L'] for p in m))
    open('%sHo%sB%04d.lean' % (F, ID, b), 'w').write('import FWSG.FactsB\nimport FWSG.%sK\nimport FWSG.Lo%sB%04d\n\n' % (CH, ID, b) + opt % 4000000 + '/-! # FWSG.Ho%sB%04d (famsWrapB1, generated by py/fwb1_cellS_v1.py): held one-zero boxes of %s, chart %s -/\n\nopen PK2 PK2.RG GBC127A1.TP NKTube NKTube.DC10\n\n' % (ID, b, H['tree'], CH) + '\n'.join(p['F'] for p in m) + '\n#print axioms FWSG.C.%s.kl\n' % m[0]['n'])
rest = [NAM[i] for i in range(len(BX)) if i not in SP]; open(OUT + '/keep.txt', 'w').write('\n'.join(rest) + '\n'); P_ = {}
mods += [('FWSG.' + CH, 0), ('FWSG.%sJ' % CH, 0), ('FWSG.%sJ_ok' % CH, 1), ('FWSG.%sK' % CH, 2)]
if rest:
    r = subprocess.run([sys.executable, '-B', HERE + '/fwb1_pair_v3.py', ID, SRC, OUT, str(NP), '0'] + sys.argv[5:], env=dict(os.environ, ONLY=OUT + '/keep.txt'), stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True); print(r.stdout.strip().split('\n')[-1][:700], flush=True)
    if r.returncode: sys.exit(r.returncode)
    P_ = {l.split('\t')[0]: l.rstrip('\n').split('\t') for l in open(OUT + '/PAIRS.tsv')}; mods += [(l.split('\t')[0], int(l.split('\t')[1])) for l in open(OUT + '/build_pair.txt')]
# ---------------------------------------------------------------- pieces and leaves
PC, LV = [], []
for i, b in enumerate(BX):
    c, h = [int(v) for v in b['ci']], [int(v) for v in b['hi_']]; ks = []
    if i in SP:
        for p in SP[i]: ks.append(len(PC)); PC.append(dict(n=p['n'], N=10, J=None, C=p['C'], rad=p['rad'], rin=p['rin'], mod=blk[p['n']]))
    else:
        q = P_[NAM[i]][1]; ks.append(len(PC)); PC.append(dict(n=NAM[i], N=20, J=int(b['J']), C=dict(cen_st=b['C']['cen_st']), rad=[int(v) for v in b['C']['radN']], rin=[int(v) for v in b['C']['rinN']], mod='Ht%sB%04d' % (ID, int(q[1:])) if q[0] == 'T' else 'Hp%sB%04d' % (ID, int(q)), kl='kl' if q[0] == 'T' else 'rq.ka'))
    for k in ks: PC[k].update(c=c, h=h)
    LV.append(dict(n=NAM[i], c=c, h=h, ks=ks, cuts=[tuple(z) for z in b['cuts']]))
n = len(LV); LO = [[c - h for c, h in zip(p['c'], p['h'])] for p in LV]; HI = [[c + h for c, h in zip(p['c'], p['h'])] for p in LV]; nm = [p['n'] for p in LV]
def dg(cur): return [(-(f >> 1) if f & 1 else f >> 1) for f in ((int(cur) >> (96 * i)) & ((1 << 96) - 1) for i in range(165))]
def digits(p):
    if 'D' not in p: p['D'] = [dg(p['C']['cen_st'][a][0][r]) for r in (0, 1) for a in range(p['N'])]
    return p['D']
def values(p, P):
    q = [P[k] - p['c'][k] for k in range(3)]; T = [[q[k] ** j * p['h'][k] ** (8 - j) for j in range(9)] for k in range(3)]; W = [T[0][m[0]] * T[1][m[1]] * T[2][m[2]] for m in T6]; H_ = (p['h'][0] * p['h'][1] * p['h'][2]) ** 8
    return [(2 * sum(v * w for v, w in zip(d, W)) + H_) // (2 * H_) for d in digits(p)]
class Bl:
    def __init__(s, a, b, r): s.a, s.b, s.r = a, b, r
    def mul(x, y): return Bl((x.a * y.a - x.b * y.b) // U, (x.a * y.b + x.b * y.a) // U, ((abs(x.a) + abs(x.b)) * y.r + (abs(y.a) + abs(y.b)) * x.r + 2 * x.r * y.r) // U + 2)
    def add(x, y): return Bl(x.a + y.a, x.b + y.b, x.r + y.r)
    def sub(x, y): return Bl(x.a - y.a, x.b - y.b, x.r + y.r)
    def ce(x): return Bl(x.a, x.b, 0)
    def up(x): return abs(x.a) + abs(x.b) + 2 * x.r
    def lo(x): return max(0, max(abs(x.a), abs(x.b)) - x.r)
    def half(x): return Bl(x.a // 2, x.b // 2, x.r // 2 + 1)
one = Bl(U, 0, 0)
def divc(u, v):
    d = v.a * v.a + v.b * v.b; l = v.lo()
    if l <= 0: return None
    a, b = (u.a * v.a + u.b * v.b) * U // d, (u.b * v.a - u.a * v.b) * U // d; return Bl(a, b, (u.sub(Bl(a, b, 0).mul(v)).up() * U + l - 1) // l)
def dirr(a, c, va, vc): return min((c['rad'][q] - a['rin'][q] - 2 - abs(va[q] - vc[q])) / c['rad'][q] for q in range(2 * a['N']))   # room of the zero of a in the tube of c
def ball10(p, V): return [Bl(V[k], V[10 + k], max(p['rin'][k], p['rin'][10 + k]) + 1) for k in range(10)]
def from_two(p, V, X1, X2):
    J = p['J']; g = X1[J].sub(X2[J]); Y = [None] * 20; o = divc(one, g)
    if o is None or abs(o.a) + abs(o.b) + o.r > 1 << 199: return -9., None
    for q in range(10): Y[q] = X1[q].add(X2[q]).half()
    for q in range(10):
        if q != J:
            Y[hpl(J, q)] = divc(X1[q].sub(X2[q]), g)
            if Y[hpl(J, q)] is None: return -9., None
    Y[19] = g.half().mul(g.half()); return min(min((p['rad'][q] - Y[q].r - 1 - abs(Y[q].a - V[q])) / p['rad'][q], (p['rad'][20 + q] - Y[q].r - 1 - abs(Y[q].b - V[20 + q])) / p['rad'][20 + q]) for q in range(20)), Y
def pairpair(A, C, V):   # two pair boxes: (room, direction, data)
    best = None
    for x, y in ((0, 1), (1, 0)):
        a, c = (A, C) if x == 0 else (C, A); va, vc = V[x], V[y]
        if a['J'] == c['J']: m = dirr(a, c, va, vc); Y = Y2 = None
        else:
            Y = [Bl(va[q], va[20 + q], max(a['rin'][q], a['rin'][20 + q]) + 1) for q in range(20)]; hb = lambda q: one if q == a['J'] else Y[hpl(a['J'], q)]; g = hb(c['J']); Y2 = [None] * 20; o = divc(one, g)
            if o is None or abs(o.a) + abs(o.b) + o.r > 1 << 199: continue
            for q in range(10): Y2[q] = Bl(Y[q].a, Y[q].b, Y[q].r)
            ok = True
            for q in range(10):
                if q != c['J']: w = divc(hb(q), g); ok = ok and w is not None; Y2[hpl(c['J'], q)] = w
            if not ok: continue
            Y2[19] = Y[19].mul(g.mul(g)); m = min(min((c['rad'][q] - Y2[q].r - 1 - abs(Y2[q].a - vc[q])) / c['rad'][q], (c['rad'][20 + q] - Y2[q].r - 1 - abs(Y2[q].b - vc[20 + q])) / c['rad'][20 + q]) for q in range(20))
        if best is None or m > best[0]: best = (m, x, Y, Y2)
    return best or (-9., 0, None, None)
def at(i, j, P):
    """room and data of the join of the leaves i, j at P: list of (kind, piece, piece, ..)"""
    A, C = [PC[k] for k in LV[i]['ks']], [PC[k] for k in LV[j]['ks']]; VA, VC = [values(p, P) for p in A], [values(p, P) for p in C]
    if len(A) == 1 and len(C) == 1: m, x, Y, Y2 = pairpair(A[0], C[0], (VA[0], VC[0])); return m, [('pp', x, Y, Y2)], VA, VC
    if len(A) == 2 and len(C) == 2:
        best = None
        for s in ((0, 1), (1, 0)):
            o = []
            for x in (0, 1):
                p, q, vp, vq = A[x], C[s[x]], VA[x], VC[s[x]]; m1, m2 = dirr(p, q, vp, vq), dirr(q, p, vq, vp); o.append((max(m1, m2), 0 if m1 >= m2 else 1, x, s[x]))
            m = min(z[0] for z in o)
            if best is None or m > best[0]: best = (m, [('oo', *z[1:]) for z in o])
        return best[0], best[1], VA, VC
    (T, VT, S, VS, sd) = (A[0], VA[0], C, VC, 0) if len(A) == 1 else (C[0], VC[0], A, VA, 1); m, Y = from_two(T, VT, ball10(S[0], VS[0]), ball10(S[1], VS[1])); return m, [('po', sd, Y)], VA, VC
def common(i, j): return [max(LO[i][k], LO[j][k]) for k in range(3)], [min(HI[i][k], HI[j][k]) for k in range(3)]
def join(t):
    i, j = t; L, H_ = common(i, j); best = None
    for s in ((8,), (3, 13), (1, 5, 11, 15)):
        for P in itertools.product(*[[(L[k] * (16 - q) + H_[k] * q) // 16 for q in s] if H_[k] > L[k] else [L[k]] for k in range(3)]):
            r = at(i, j, P)
            if best is None or r[0] > best[1][0]: best = (P, r)
        if best[1][0] > .05: break
    return (i, j) + best
face = []; prs = []; TOUCH = [set() for _ in range(n)]; order_ = sorted(range(n), key=lambda i: LO[i][0])
for x, i in enumerate(order_):
    for j in order_[x + 1:]:
        if LO[j][0] > HI[i][0]: break
        d = [min(HI[i][k], HI[j][k]) - max(LO[i][k], LO[j][k]) for k in range(3)]
        if min(d) < 0: continue
        prs.append((i, j)); TOUCH[i].add(j); TOUCH[j].add(i)
        if sum(v == 0 for v in d) <= 1: face.append((i, j))
with mp.get_context('fork').Pool(NP) as PO: R = PO.map(join, face, chunksize=2)
adj = [set() for _ in range(n)]; JN = []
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
    lo, hi = common(i, j); near = TOUCH[i] & TOUCH[j]
    for P in itertools.product(*[sorted({lo[k], hi[k]} | {w for m in near for w in (LO[m][k], HI[m][k]) if lo[k] < w < hi[k]}) for k in range(3)]):
        c = chain(i, j, P)
        if c is not None: return P, c
    return None
rooms = {}
for i, j, P, r in sorted(R, key=lambda z: -z[3][0]):
    rooms[(i, j)] = r[0]
    if r[0] <= .01 or conn(i, j) is not None: continue
    JN.append((i, j, P, r, None)); adj[i].add(j); adj[j].add(i)
HLP = []
def hroom(k, h, P):   # a leaf and the two small boxes: [(kind, data)]
    A = [PC[x] for x in LV[k]['ks']]; V = [values(p, P) for p in A]
    if len(A) == 1: m, Y = from_two(A[0], V[0], h[0]['X'], h[1]['X']); return m, V, [('T', Y)]
    best = None
    for s in ((0, 1), (1, 0)):
        m = min(dirr(h[x], A[s[x]], h[x]['V'], V[s[x]]) for x in (0, 1))
        if best is None or m > best[0]: best = (m, s)
    return best[0], V, [('O', best[1])]
def mkh(P, xs):
    o = []
    for x in xs:
        b = HK.box(P, x)
        if b is None: return None
        q = dict(N=10, C=b['C'], c=b['c'], h=b['h'], rin=[int(v) for v in b['C']['rinN']]); q['V'] = values(q, P); q['X'] = ball10(q, q['V']); o.append(q)
    return o
HK = None
def two_of(k, P):
    A = [PC[x] for x in LV[k]['ks']]; V = [values(p, P) for p in A]
    if len(A) == 2: return [[complex(v[q], v[10 + q]) / 2. ** 64 for q in range(10)] for v in V]
    y = [complex(V[0][q], V[0][20 + q]) / 2. ** 64 for q in range(20)]; s_ = y[19] ** .5; h_ = lambda q: 1. if q == A[0]['J'] else y[hpl(A[0]['J'], q)]; return [[y[q] + e * s_ * h_(q) for q in range(10)] for e in (1, -1)]
def with_help(i, j):
    global HK
    for k, (P, h) in enumerate(HLP):
        if all(max(LO[i][a], LO[j][a]) <= P[a] <= min(HI[i][a], HI[j][a]) for a in range(3)):
            a, b = hroom(i, h, P), hroom(j, h, P)
            if min(a[0], b[0]) > .03: return k, P, a, b
    if HK is None: HK = OB1.Helper(H['rows_tree'], OUT + '/rows')
    L, H_ = common(i, j); C = []
    for P in itertools.product(*[sorted({(L[k] * (16 - q) + H_[k] * q) // 16 for q in (0, 2, 5, 8, 11, 14, 16)}) for k in range(3)]):
        xs = two_of(i, P); f = [dict(N=10, rin=[1 << 20] * 20, V=[int(z.real * 2. ** 64) for z in x] + [int(z.imag * 2. ** 64) for z in x]) for x in xs]
        for q in f: q['X'] = ball10(q, q['V'])
        C.append((min(hroom(i, f, P)[0], hroom(j, f, P)[0]), P, xs))
    for m, P, xs in sorted(C, key=lambda z: -z[0])[:6]:
        if m < .04: break
        h = mkh(P, xs)
        if h is None: continue
        a, b = hroom(i, h, P), hroom(j, h, P)
        if min(a[0], b[0]) > .02: HLP.append((P, h)); return len(HLP) - 1, P, a, b
    return None
def allct():
    ct = [dict() for _ in range(n)]; miss = []
    for i, j in prs:
        if j in adj[i]: continue
        c = conn(i, j)
        if c is None: miss.append((i, j)); continue
        ct[i][j] = c; ct[j][i] = (c[0], c[1][::-1])
    return ct, miss
ct, miss = allct(); fs = set(face); nd0 = len(JN)
if miss:
    for i, j in sorted(miss, key=lambda p: (p not in fs, p)):
        if j in adj[i] or conn(i, j) is not None: continue
        r = with_help(i, j)
        if r: JN.append((i, j, r[1], None, r)); adj[i].add(j); adj[j].add(i)
    ct, miss = allct()
print(ID, 'leaves', n, 'faces', len(face), 'joins', nd0, 'joins through small boxes', len(JN) - nd0, 'small boxes', 2 * len(HLP), 'touching pairs', len(prs), 'without chain', len(miss), 'longest chain', max([len(c[1]) for q in ct for c in q.values()], default=0), '%.0f s' % (time.time() - t0), flush=True)
if miss: open(OUT + '/NOJOIN.tsv', 'w').write(''.join('%s\t%s\t%.3f\n' % (nm[i], nm[j], rooms.get((i, j), rooms.get((j, i), -99.))) for i, j in miss)); sys.exit(3)
# ---------------------------------------------------------------- Lean: pieces, leaves, joins
nl = lambda v: 'nat_lit %d' % v; b6 = lambda lo, hi: '⟨%s⟩' % ', '.join(nl(v) for k in range(3) for v in (lo[k], hi[k])); li = lambda v: '[%s]' % ', '.join(map(str, v)); bl = lambda Y: '[%s]' % ', '.join('⟨%d, %d, %d⟩' % (q.a, q.b, q.r) for q in Y); z3 = lambda v: '(%d, %d, %d)' % tuple(v)
hd = ['', 'set_option autoImplicit false', 'set_option maxRecDepth 1000000', 'set_option maxHeartbeats 0', '']; op = 'open FWSG FWSG.Z FWSG.K FWSG.X PK2 PK2.RG'
L = ['import FWSG.PairC', 'import FWSG.FactsB'] + ['import FWSG.' + b for b in sorted({p['mod'] for p in PC})] + hd + ['/-! # FWSG.Gc%s (famsWrapB1, generated by py/fwb1_cellS_v1.py): pieces and leaves of %s -/' % (ID, H['tree']), '', 'namespace FWSG.PQ', '', op, '', 'noncomputable section', '']
for p in PC:
    if p['N'] == 20: L.append('def %s : PcQ %s FWSG.%s.C KA := ofTwo (k := %s) (J := %d) (by norm_num) C.%s.T C.%s.c C.%s.h C.%s.okc rfl C.%s.cell C.%s.%s' % (p['n'], Kd, CH, k2, p['J'], *[p['n']] * 6, p['kl']))
    else: L.append('def %s : PcQ %s FWSG.%s.C KA := ofOne C.%s.T C.%s.c C.%s.h C.%s.okc rfl C.%s.cell C.%s.kl' % (p['n'], Kd, CH, *[p['n']] * 6))
L += ['', 'end', '', 'end FWSG.PQ', '', 'namespace FWSG.PL', '', op, '', 'noncomputable section', '']
for q in LV: L.append('def %s : PcQ %s FWSG.%s.C KA := ofList [%s] %s %s (by decide +kernel)' % (q['n'], Kd, CH, ', '.join('PQ.' + PC[k]['n'] for k in q['ks']), z3(q['c']), z3(q['h'])))
open(F + 'Gc%s.lean' % ID, 'w').write('\n'.join(L + ['', 'end', '', 'end FWSG.PL', ''])); mods.append(('FWSG.Gc' + ID, 12)); PH = 8
for g in range(0, len(HLP), PH):
    tl, th = [], []
    for k in range(g, min(g + PH, len(HLP))):
        for e, q in zip('ab', HLP[k][1]): l_, h_ = OB1.lines('%sk%d%s' % (ID, k, e), q['C'], q['c'], q['h'], CH, UNK); tl.append(l_); th.append(h_)
    b = g // PH; open(F + 'Lk%sB%04d.lean' % (ID, b), 'w').write('import PKL.CertF\nimport FWSG.Ch\nimport FWSG.%s\nimport FWSG.%sJ\n\n' % (CH, CH) + opt % 0 + '/-! # FWSG.Lk%sB%04d (famsWrapB1, generated by py/fwb1_cellS_v1.py): light certificates of small one-zero boxes at join points of %s -/\n\nopen MixTM5 MixTMKitsW192 PKL PKL.Fast\n\n' % (ID, b, H['tree']) + '\n'.join(tl))
    open(F + 'Hk%sB%04d.lean' % (ID, b), 'w').write('import FWSG.FactsB\nimport FWSG.%sK\nimport FWSG.Lk%sB%04d\n\n' % (CH, ID, b) + opt % 4000000 + '/-! # FWSG.Hk%sB%04d (famsWrapB1, generated by py/fwb1_cellS_v1.py): small one-zero boxes at join points of %s -/\n\nopen PK2 PK2.RG GBC127A1.TP NKTube NKTube.DC10\n\n' % (ID, b, H['tree']) + '\n'.join(th)); mods += [('FWSG.Lk%sB%04d' % (ID, b), 4), ('FWSG.Hk%sB%04d' % (ID, b), 11)]
DK = '(by decide +kernel)'; mem = lambda x, m: '(List.mem_cons_self)' if x == 0 else '(List.mem_cons_of_mem _ List.mem_cons_self)'
def j1(a, c, P, va, vc):   # EqAt (zeros of a) (zeros of c); a, c names
    return '(j1_same (P := %s) (V1 := %s) (V2 := %s) (E1 := 1) (E2 := 1) C.%s.cell C.%s.cell C.%s.okc C.%s.okc C.%s.loc rfl rfl rfl rfl Sw.len8 Sw.len8 ts8 ts8 %s %s %s).2' % (z3(P), li(va), li(vc), a, c, a, c, a, DK, DK, DK)
def pt(T, P, V, a, b, Va, Vb, Xa, Xb, Y):   # EqAt (zeros of a or b) (zeros of the pair box T)
    return '(pair_of_two (k := %s) (J := %d) (P := %s) (V := %s) (V1 := %s) (V2 := %s) (E := 1) (E1 := 1) (E2 := 1) (X1 := %s) (X2 := %s) (Y := %s) (by norm_num) C.%s.cell C.%s.cell C.%s.cell C.%s.okc C.%s.okc C.%s.okc C.%s.loc C.%s.loc rfl rfl rfl rfl rfl rfl Sw.len8 Sw.len8 Sw.len8 ts8 ts8 ts8 %s).2' % (k2, T['J'], z3(P), li(V), li(Va), li(Vb), bl(Xa), bl(Xb), bl(Y), T['n'], a, b, T['n'], a, b, a, b, ' '.join([DK] * 7))
Sp = lambda x: 'ZKp C.%s.T C.%s.c C.%s.h' % (x, x, x); S2 = lambda p: 'Z2 %d (%s)' % (p['J'], Sp(p['n']))
def final(i, j, P, a, b): return '  exact pq_list (P := %s) (ps := [%s]) (qs := [%s]) %s %s (%s) (%s)' % (z3(P), ', '.join('PQ.' + PC[k]['n'] for k in LV[i]['ks']), ', '.join('PQ.' + PC[k]['n'] for k in LV[j]['ks']), DK, DK, ' <| '.join(['lc (%s)' % x for x in a] + ['ln']), ' <| '.join(['lc (%s)' % x for x in b] + ['ln']))
def closing(i, j, P):   # terms from h : EqAt between the parts: s = matching of one-zero parts, or a pair on one or both sides
    A, C = LV[i]['ks'], LV[j]['ks']
    if len(A) == 1 and len(C) == 1: return final(i, j, P, ['sb_eq (q := PQ.%s) h1 %s' % (PC[C[0]]['n'], mem(0, 1))], ['sb_eq (q := PQ.%s) h1.symm %s' % (PC[A[0]]['n'], mem(0, 1))])
    if len(A) == 1: return final(i, j, P, ['sb_two (q1 := PQ.%s) (q2 := PQ.%s) h1 %s %s' % (PC[C[0]]['n'], PC[C[1]]['n'], mem(0, 2), mem(1, 2))], ['sb_%s (q := PQ.%s) h1 %s' % (e, PC[A[0]]['n'], mem(0, 1)) for e in 'lr'])
    return final(i, j, P, ['sb_%s (q := PQ.%s) h1 %s' % (e, PC[C[0]]['n'], mem(0, 1)) for e in 'lr'], ['sb_two (q1 := PQ.%s) (q2 := PQ.%s) h1 %s %s' % (PC[A[0]]['n'], PC[A[1]]['n'], mem(0, 2), mem(1, 2))])
def jtext(i, j, P, r, hp):
    A, C = [PC[k] for k in LV[i]['ks']], [PC[k] for k in LV[j]['ks']]; o = ['theorem %s__%s : ∀ z : (Fin 3 → ℝ) × (ℕ → ℂ), z.1 ∈ Bx PL.%s.c PL.%s.h → z.1 ∈ Bx PL.%s.c PL.%s.h → (z ∈ PL.%s.Z ↔ z ∈ PL.%s.Z) := by' % (nm[i], nm[j], nm[i], nm[i], nm[j], nm[j], nm[i], nm[j])]; S1 = lambda p: Sp(p['n'])
    if hp is None:
        m, D, VA, VC = r
        if D[0][0] == 'pp':
            x, Y, Y2 = D[0][1:]; a, c, va, vc = (A[0], C[0], VA[0], VC[0]) if x == 0 else (C[0], A[0], VC[0], VA[0]); ar = 'C.%s.cell C.%s.cell C.%s.okc C.%s.okc C.%s.loc rfl rfl rfl rfl Sw.len8 Sw.len8 ts8 ts8' % (a['n'], c['n'], a['n'], c['n'], a['n'])
            t = 'jq_same (P := %s) (V1 := %s) (V2 := %s) (E1 := 1) (E2 := 1) %s %s %s %s' % (z3(P), li(va), li(vc), ar, DK, DK, DK) if Y is None else 'jq_diff (P := %s) (V1 := %s) (V2 := %s) (E1 := 1) (E2 := 1) (Y := %s) (Y\' := %s) (by norm_num) %s %s %s %s %s %s' % (z3(P), li(va), li(vc), bl(Y), bl(Y2), ar, DK, DK, DK, DK, DK)
            o += ['  have h1 : EqAt (%s) (%s) (rZ %s) := (%s).2%s' % (S2(A[0]), S2(C[0]), z3(P), t, '' if x == 0 else '.symm')]; return o + [closing(i, j, P), '']
        if D[0][0] == 'po':
            sd, Y = D[0][1:]; (T, VT, S, VS) = (A[0], VA[0], C, VC) if sd == 0 else (C[0], VC[0], A, VA); o += ['  have h1 : EqAt (%s ∪ %s) (%s) (rZ %s) := %s' % (S1(S[0]), S1(S[1]), S2(T), z3(P), pt(T, P, VT, S[0]['n'], S[1]['n'], VS[0], VS[1], ball10(S[0], VS[0]), ball10(S[1], VS[1]), Y))]; return o + [closing(i, j, P), '']
        ta, tb = [None, None], [None, None]
        for e, (_, d, x, y) in enumerate(D):
            p, q, vp, vq = A[x], C[y], VA[x], VC[y]; o += ['  have g%d : EqAt (%s) (%s) (rZ %s) := %s' % (x, S1(p), S1(q), z3(P), j1(p['n'], q['n'], P, vp, vq) if d == 0 else '(%s).symm' % j1(q['n'], p['n'], P, vq, vp))]; ta[x] = 'sb_eq (q := PQ.%s) g%d %s' % (q['n'], x, mem(y, 2)); tb[y] = 'sb_eq (q := PQ.%s) g%d.symm %s' % (p['n'], x, mem(x, 2))
        return o + [final(i, j, P, ta, tb), '']
    k, _, ra, rb = hp; h = HLP[k][1]; na, nb = '%sk%da' % (ID, k), '%sk%db' % (ID, k); un = '%s ∪ %s' % (Sp(na), Sp(nb))
    for t, Q, (m, V, D) in (('e1', A, ra), ('e2', C, rb)):
        if D[0][0] == 'T': o += ['  have %s : EqAt (%s) (%s) (rZ %s) := %s' % (t, un, S2(Q[0]), z3(P), pt(Q[0], P, V[0], na, nb, h[0]['V'], h[1]['V'], h[0]['X'], h[1]['X'], D[0][1]))]
        else:
            s = D[0][1]
            for x, nn in ((0, na), (1, nb)): o += ['  have %s%d : EqAt (%s) (%s) (rZ %s) := %s' % (t, x, Sp(nn), S1(Q[s[x]]), z3(P), j1(nn, Q[s[x]]['n'], P, h[x]['V'], V[s[x]]))]
    ta, tc = ra[2][0], rb[2][0]
    if ta[0] == 'T' and tc[0] == 'T': return o + ['  have h1 := e1.symm.trans e2', closing(i, j, P), '']
    if ta[0] == 'O' and tc[0] == 'O':
        sa, sc = ta[1], tc[1]; a, b = [None, None], [None, None]
        for x in (0, 1): a[sa[x]] = 'sb_eq (q := PQ.%s) (e1%d.symm.trans e2%d) %s' % (C[sc[x]]['n'], x, x, mem(sc[x], 2)); b[sc[x]] = 'sb_eq (q := PQ.%s) (e2%d.symm.trans e1%d) %s' % (A[sa[x]]['n'], x, x, mem(sa[x], 2))
        return o + [final(i, j, P, a, b), '']
    tT, tO, s = ('e1', 'e2', tc[1]) if ta[0] == 'T' else ('e2', 'e1', ta[1]); x0, x1 = s.index(0), s.index(1); S = C if ta[0] == 'T' else A
    if x0 == 0: o += ['  have h1 := (EqAt.un %s0.symm %s1.symm).trans %s' % (tO, tO, tT)]
    else: o += ['  have h1 : EqAt (%s ∪ %s) (%s) (rZ %s) := by rw [Set.union_comm]; exact (EqAt.un %s0.symm %s1.symm).trans %s' % (S1(S[0]), S1(S[1]), S2(A[0] if ta[0] == 'T' else C[0]), z3(P), tO, tO, tT)]
    return o + [closing(i, j, P), '']
jm = {}
for g in range(0, len(JN), PERJ):
    m = 'Jc%sB%04d' % (ID, g // PERJ); part = JN[g:g + PERJ]; hs = sorted({q[4][0] // PH for q in part if q[4]}); L = ['import FWSG.Gc' + ID] + ['import FWSG.Hk%sB%04d' % (ID, b) for b in hs] + hd + ['/-! # FWSG.%s (famsWrapB1, generated by py/fwb1_cellS_v1.py): joins of leaves of %s at one point -/' % (m, H['tree']), '', 'namespace FWSG.JQ', '', op, '']
    for q in part: L += jtext(*q); jm[(q[0], q[1])] = ('JQ.%s__%s' % (nm[q[0]], nm[q[1]]), 'FWSG.' + m, 0); jm[(q[1], q[0])] = ('JQ.%s__%s' % (nm[q[0]], nm[q[1]]), 'FWSG.' + m, 1)
    open(F + m + '.lean', 'w').write('\n'.join(L + ['end FWSG.JQ', ''])); mods.append(('FWSG.' + m, 13))
# ---------------------------------------------------------------- the union, the cover (as in fwb1_unionQ_v3.py)
C_ = [p['c'] for p in LV]; addr = [0] * n
def build(I, a, w):
    if len(I) == 1: addr[I[0]] = a; return I[0]
    ax = max(range(3), key=lambda k: (max(HI[i][k] for i in I) - min(LO[i][k] for i in I)) / max(HI[i][k] for i in I)); I = sorted(I, key=lambda i: (C_[i][ax], C_[i])); m = len(I) // 2; return (build(I[:m], a, 2 * w), build(I[m:], a + w, 2 * w))
tree = build(list(range(n)), 0, 1); leaves = lambda t: [t] if isinstance(t, int) else leaves(t[0]) + leaves(t[1]); order = leaves(tree)
def hull(t): I = leaves(t); return [min(LO[i][k] for i in I) for k in range(3)], [max(HI[i][k] for i in I) for k in range(3)]
rt = lambda t: '.leaf PL.%s' % nm[t] if isinstance(t, int) else '.node (%s) (%s)' % (rt(t[0]), rt(t[1])); nb = {i: sorted(adj[i], key=lambda j: addr[j]) for i in order}
def dt(t):
    if isinstance(t, int): return '.leaf (%s) ⟨%s, [%s], [%s]⟩' % (nl(addr[t]), b6(LO[t], HI[t]), ', '.join(nl(addr[j]) for j in nb[t]), ', '.join('(%s, (%s, %s, %s), [%s])' % (nl(addr[j]), *map(nl, c[0]), ', '.join(nl(addr[k]) for k in c[1])) for j, c in sorted(ct[t].items(), key=lambda z: addr[z[0]]) if addr[j] > addr[t]))
    return '.node %s (%s) (%s)' % (b6(*hull(t)), dt(t[0]), dt(t[1]))
def chunks(t, f, node, pre, acc):
    if len(leaves(t)) <= 48: acc.append(f(t)); return '%s%d' % (pre, len(acc) - 1)
    a = chunks(t[0], f, node, pre, acc); b = chunks(t[1], f, node, pre, acc); return node(t) % (a, b)
RR, TT = [], []; tR = chunks(tree, rt, lambda t: '.node (%s) (%s)', 'R', RR); tT = chunks(tree, dt, lambda t: '.node ' + b6(*hull(t)) + ' (%s) (%s)', 't', TT); ns = 'FWSG.UZ.q' + ID
L = ['import FWSG.Gc' + ID] + hd + ['/-! # FWSG.UZ.Tq%s (famsWrapB1, generated by py/fwb1_cellS_v1.py): the %d leaves of %s as a tree -/' % (ID, n, H['tree']), '', 'namespace ' + ns, '', op, '', 'noncomputable section', ''] + ['def R%d : FWSG.ZU.Tr (PcQ %s FWSG.%s.C KA) := %s' % (i, Kd, CH, s) for i, s in enumerate(RR)] + ['/-- the leaves -/', 'def R : FWSG.ZU.Tr (PcQ %s FWSG.%s.C KA) := %s' % (Kd, CH, tR), ''] + ['def t%d : DT := %s' % (i, s) for i, s in enumerate(TT)]
L += ['/-- the boxes of the leaves -/', 'def t : DT := ' + tT, '', 'theorem fit : fitsQ R t = true := by decide +kernel', '/-- every two leaves that touch are joined or connected at a common point -/', 'theorem ok : t.ok = true := by decide +kernel', '', 'end', '', 'end ' + ns, '']; open(F + 'UZ/Tq%s.lean' % ID, 'w').write('\n'.join(L)); mods.append(('FWSG.UZ.Tq' + ID, 14)); E = [(i, j) for i in order for j in nb[i]]; ms = []; k = 0
for a in range(0, len(E), JM):
    e = E[a:a + JM]; m = 'Eq%sB%02d' % (ID, len(ms)); L = ['import FWSG.UZ.Tq' + ID] + ['import ' + x for x in sorted({jm[z][1] for z in e})] + hd + ['/-! # FWSG.UZ.%s (famsWrapB1, generated by py/fwb1_cellS_v1.py): joins as facts about the tree of leaves -/' % m, '', 'namespace ' + ns, '', op, '']
    for b in range(0, len(e), JC):
        q = e[b:b + JC]; L += ['def J%d : List (ℕ × ℕ) := [%s]' % (k, ', '.join('(%s, %s)' % (nl(addr[i]), nl(addr[j])) for i, j in q)), 'theorem hJ%d : ∀ p ∈ J%d, PQ R p :=' % (k, k), '  ' + ' <| '.join('fc (P := PQ R) (a := (%s, %s)) %s' % (nl(addr[i]), nl(addr[j]), jm[(i, j)][0] if not jm[(i, j)][2] else '(fun z h1 h2 => (%s z h2 h1).symm)' % jm[(i, j)][0]) for i, j in q) + ' <| fn', '']; k += 1
    open(F + 'UZ/%s.lean' % m, 'w').write('\n'.join(L + ['end ' + ns, ''])); ms.append(m); mods.append(('FWSG.UZ.' + m, 15))
L = ['import FWSG.UZ.Tq' + ID] + ['import FWSG.UZ.' + m for m in ms] + hd + ['/-! # FWSG.UZ.Uq%s (famsWrapB1, generated by py/fwb1_cellS_v1.py): **BOTH ZEROS OF %s (%s) OVER ALL %d LEAVES AS ONE RECORD** -/' % (ID, H['tree'], H.get('zero', '-'), n), '', 'namespace ' + ns, '', op + ' Set GBC127A1.TP NKTube NKTube.DC10 C143CORNR.NK.ZeroPart', '', 'noncomputable section', '', 'def Js : List (List (ℕ × ℕ)) := [%s]' % ', '.join('J%d' % i for i in range(k)),
     'theorem js_eq : eqL Js.flatten t.js = true := by decide +kernel', 'theorem hJs : ∀ l ∈ Js, ∀ p ∈ l, PQ R p :=', '  ' + ' <| '.join(['fl hJ%d' % i for i in range(k)] + ['fln']), 'theorem hJ : ∀ p ∈ t.js, PQ R p := by', '  rw [← eqL_of js_eq]', '  exact ff hJs', '', '/-- the kind of the unknowns -/', 'def Kd : KD := ' + Kd, '/-- the masses -/', 'def M : Set (Fin 3 → ℝ) := MQ R t', '/-- the chart zeros, two over a mass -/', 'def Zs : Set ((Fin 3 → ℝ) × (ℕ → ℂ)) := ZQ R t',
     '/-- **both zeros over every mass of `M`, with the kill** -/', 'theorem rq : RecK Kd KA M Zs := unionQ FWSG.%s.C_ok rfl R t fit ok hJ' % CH, '/-- the states round the zeros -/', 'def T : Set ((Fin 3 → ℝ) × (Fin 10 → ℂ)) := zt M (Kd.St Zs)', 'theorem facts : TubeFacts T M := rq.facts.1', 'theorem closed : IsClosed M := rq.facts.2.1', 'theorem zeros : ∀ ρ u, (Z10 ρ u ∧ (ρ, u) ∈ T) ↔ (ρ, u) ∈ Kd.St Zs := rq.facts.2.2.1', 'theorem kill : ∀ y ∈ T, Z10 y.1 y.2 → KA y := rq.facts.2.2.2', '', 'end', '', 'end ' + ns, '', '#print axioms %s.rq' % ns, '#print axioms %s.facts' % ns, '#print axioms %s.kill' % ns, '']
open(F + 'UZ/Uq%s.lean' % ID, 'w').write('\n'.join(L)); mods.append(('FWSG.UZ.Uq' + ID, 16))
src = open(HERE + '/fwb1_unionQ_v3.py').read(); a = src.index("# coverage: tree of cuts from the root box, the cell exactly"); b = src.index("open(OUT + '/build_unionQ.txt', 'w')", a); PCsave = PC; PC = LV; exec(compile(src[a:b].replace('py/fwb1_unionQ_v3.py', 'py/fwb1_cellS_v1.py'), 'cover', 'exec')); PC = PCsave
seen = set(); mods = [m for m in mods if not (m[0] in seen or seen.add(m[0]))]; open(OUT + '/build_cell.txt', 'w').write(''.join('%s\t%d\n' % m for m in mods))
s = '%s %s zero %s: %d leaves (%d split, %d with a pair box), %d joins (%d through small boxes), open boxes %d, modules %d, %.0f s' % (ID, H['tree'], H.get('zero', '-'), n, len(SP), n - len(SP), len(JN), len(JN) - nd0, len(O), len(mods), time.time() - t0); open(OUT + '/SUMMARY_cell.txt', 'w').write(s + '\n'); print(s)
