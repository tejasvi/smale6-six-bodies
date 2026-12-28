#!/usr/bin/env python3
"""
fwb1_pair_v3.py ID SRC OUT NP MAX CERT.pkl.gz .. the forms H as in v1; where they fail T1 over the whole box (unknowns P, and Z<k> by FWSG.PairTZ; fwb1_t1box_v1.py, FWSG.PairT; one disc for both zeros, else a disc per zero): modules Lt<ID>B, Ht<ID>B (box_facts2, theorem kl : kill KA).
v3: where T1 fails over the whole box it is tried on PARTS of the box (cuts at sixteenths of the half widths, at most PARTS = 64 of them; FWSG.PairP): the certificate stays one.
Exit 4 when the files hold boxes but none is usable (kind 'TWO' counts as 'two'); exit 6 when a box has no kill and NOKILL=1 is not set (PAIRS.tsv names them: cut these boxes).
kinds Z, P, S):
RecQ of the box), names <ID>p<number of the open leaf>c<piece>, OUT/PAIRS.tsv, build_pair.txt (module, stage).
The kill is computed here from the certificate: phi = S^(-1/4) and mu^2 between the size of the odd part and the smallest margin, both as real polynomials of degree 4.  MAX = number of boxes (0 = all)."""
# K71=1 (set by fwb1_cellK_v1.py): boxes that have neither H nor T1 are tried with HOLD or number 71 on every rotation: modules Lq, Hq, theorem kx : kill C31K.KAX, second column of PAIRS.tsv X<block>.
import sys, os, pickle, gzip, time, itertools, subprocess, multiprocessing as mp
import numpy as np
sys.set_int_max_str_digits(0); HERE = os.environ.get('FWZPIN') or os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import fwb1_chartZ_v1 as Z, fwb1_chartK_v1 as ZK, fwb1_t1box_v1 as TB
from fwb1_chartZ_v1 import T6, X, XT, MT, KR, IR, OR, G, ident, others, lst, pr, opt, ins_lean
ID, SRC, OUT, NP, MAX = sys.argv[1:6]; NP, MAX = int(NP), int(MAX); os.makedirs(OUT, exist_ok=True); t0 = time.time(); F = SRC + '/FWSG/'; PER = int(os.environ.get('PERP', '6')); H = None; BX = []
for f in sys.argv[6:]:
    d = pickle.load(gzip.open(f)); h = {k: d[k] for k in ('tree', 'unk', 'V', 'EX', 'rows_tree')}; H = H or h; assert h == H, f; BX += d['boxes']
EX = [list(map(int, r)) for r in H['EX']]; UNK = H['unk']; CH = ident(EX, UNK); nall = len(BX); BX = sorted((b for b in BX if b['kind'].lower() == 'two' and b['rc'] == 0 and b['C'] and None not in b['ci'] and None not in b['hi_']), key=lambda b: (b['number'], [tuple(c) for c in b['cuts']])); BX = BX[:MAX] if MAX else BX; NAM = []; _c = {}
if nall and not BX: print(ID, 'NO USABLE BOX in', nall, 'boxes'); sys.exit(4)
for b in BX: _c[b['number']] = _c.get(b['number'], -1) + 1; NAM.append('%sp%dc%d' % (ID, b['number'], _c[b['number']]))
if os.environ.get('ONLY'):   # names of the boxes to make (fwb1_cellS_v1.py makes the others as two one-zero boxes)
    _o = set(open(os.environ['ONLY']).read().split()); _z = [(b, n) for b, n in zip(BX, NAM) if n in _o]; BX, NAM = [z[0] for z in _z], [z[1] for z in _z]
import fcntl
class Once:   # several cells at a time in one source folder: a chart is written by one of them
    def __init__(s, n): s.n = n
    def __enter__(s): s.f = open(F + '.lock_' + s.n, 'w'); fcntl.flock(s.f, fcntl.LOCK_EX); return not os.path.exists(F + s.n + '.done')
    def __exit__(s, t, v, b):
        if t is None: open(F + s.n + '.done', 'w').write('1\n')
        fcntl.flock(s.f, fcntl.LOCK_UN); s.f.close()
os.makedirs(F, exist_ok=True)
with Once(CH) as new:
    if new and not os.path.exists(F + CH + 'K.lean'):
        if UNK[0] == 'Z': Z.chart(dict(EX=EX, UNK=UNK, rows_mono_py=H['rows_tree']), SRC)
        else: ZK.chart(EX, UNK, SRC)
N = 22; TF = [(1, -1, 0, 1), (128, 64, 112, 129), (128, 64, -112, 129)]; SF = [(923, -1000, 0, 1000), (923, 1000, 0, 1000), (923, 0, 1000, 1000), (923, 0, -1000, 1000), (1306, -1000, -1000, 1415), (1306, -1000, 1000, 1415), (1306, 1000, -1000, 1415), (1306, 1000, 1000, 1415)]
FM = SF if UNK[0] == 'S' else TF; OCT = ZK.OCT; pl = others(int(UNK[1])) + [int(UNK[1])] if UNK[0] == 'Z' else [0, 1, 2, 3]
class Prog:   # programs that follow the Lean formulas operation by operation
    def __init__(s): s.b = []
    def op(s, *t): s.b.append(t); return N + 2 + len(s.b)
    def add(s, a, b): return s.op('add', a, b)
    def mul(s, a, b): return s.op('mul', a, b)
    def k(s, a, r, i): return s.op('kmul', a, r, i)
    def ad(s, a, b): return s.add(a[0], b[0]), s.add(a[1], b[1])
    def sc(s, a, b): return s.mul(a, b[0]), s.mul(a, b[1])
    def ml(s, a, b): return s.add(s.mul(a[0], b[0]), s.mul(19, s.mul(a[1], b[1]))), s.add(s.mul(a[0], b[1]), s.mul(a[1], b[0]))
SIMPT = ('simp (config := { maxSteps := 400000000 }) only [%s, ceval, varsP, List.nil_append,\n    List.cons_append, Nat.reduceAdd, List.foldl_cons, List.foldl_nil, cstep, chartEnv, Nat.ofNat_pos, ↓reduceIte,\n    Nat.one_lt_ofNat, Nat.reduceLT, Nat.lt_add_one, lt_self_iff_false, tsub_self, Nat.reduceSub, rget, List.length_cons,\n'
            '    List.length_nil, zero_add, Nat.add_one_sub_one, List.getD_eq_getElem?_getD, getElem?_pos, List.getElem_cons_succ,\n    List.getElem_cons_zero, Option.getD_some, tsub_zero] at hR')
SIMP = {}; REG = {}   # registers of S, Te, w in the kill program (fwb1_pair71_v3.py)
def killprog(J):
    P = Prog(); one = P.op('cst', 1, 0)
    def mono(j):
        r = None
        for a in range(3):
            for _ in range(EX[a][j]): r = N + a if r is None else P.mul(r, N + a)
        return one if r is None else r
    ph = P.mul(20, 20); M = [P.mul(ph, mono(j)) for j in pl]; x = [(j, 10 + j if j < J else one if j == J else 9 + j) for j in range(10)]; ad, sc, ml = P.ad, P.sc, P.ml
    S = P.add(P.mul(M[0], P.add(P.add(M[1], M[2]), M[3])), P.add(P.mul(M[1], P.add(M[2], M[3])), P.mul(M[2], M[3])))
    ts = lambda q: ad(ad(sc(M[0], ad(ad(sc(M[1], x[q]), sc(M[2], x[q + 1])), sc(M[3], x[q + 2]))), sc(M[1], ad(sc(M[2], x[q + 3]), sc(M[3], x[q + 4])))), sc(M[2], sc(M[3], x[q + 5])))
    if UNK[0] == 'Z': T = ad(ml(ml(x[3], x[3]), ad(sc(M[0], ad(sc(M[1], x[4]), sc(M[2], x[5]))), sc(M[1], sc(M[2], x[6])))), sc(M[3], ad(ad(sc(M[0], x[7]), sc(M[1], x[8])), sc(M[2], x[9]))))
    elif UNK == 'P': T = ts(4)
    else: t = ts(3); g = ml(x[9], t); T = ml(ml(g, g), t); S = P.mul(P.mul(S, S), S)
    ms = P.mul(P.mul(21, 21), S); REG[J] = (S, T[0], ms); o = [P.add(P.add(P.k(S, c, 0), P.k(T[0], p, q)), P.k(ms, -b, 0)) for c, p, q, b in FM]; s = P.mul(ms, ms); t = P.mul(19, P.mul(T[1], T[1])); o += [P.add(P.k(s, a, 0), P.k(t, *b)) for a, b in OCT]
    return P.b, o
def full(body, outs): inp = lambda q: 2 * N + 3 + q if q < N else q - N; return G.varsP(2 * N + 3) + [('add', 3 + j, N + 3 + j) for j in range(N)] + [G.relocIns(N + 3, 3 * N + 3, inp, t) for t in body], [G.rmap(N + 3, 3 * N + 3, inp, i) for i in outs]
ROWS = '''"""rows with two zeros of the tree rows %(base)s: x = c + h v and c - h v, h^2 = D, v_%(J)d = 1 """
import importlib.util, os
def _load(n, f):
    s = importlib.util.spec_from_file_location(n, f); m = importlib.util.module_from_spec(s); s.loader.exec_module(m); return m
BASE = _load('base_%(CH)s', os.path.join(os.path.dirname(os.path.abspath(__file__)), '%(base)s')); PC2 = _load('pair_common', '%(pc)s')
NB = BASE.NX
NX = 2 * NB
NP = 3
J = %(J)d
PARAMS = BASE.PARAMS


def rows(y, p):
    y = list(y)
    c, v, D = y[:NB], y[NB:NB + J] + [1.0] + y[NB + J:2 * NB - 1], y[2 * NB - 1]
    R = BASE.rows([PC2.P2(a, b, D) for a, b in zip(c, v)], [PC2.P2(t, None, D) for t in p])
    return [r.e for r in R] + [r.o for r in R]
'''
def chart2(J):
    Q = CH + 'Q%d' % J
    base = 'rows_tree_%s.py' % CH; open(F + base, 'w').write(H['rows_tree']); fn = F + 'rows_%s.py' % Q; open(fn, 'w').write(ROWS % dict(base=base, CH=CH, J=J, pc=HERE + '/pair_common_v1.py')); RM = G.load_rows(fn); body, outB = G.chart_body(RM, RM.NX); assert RM.NX == 20
    open(F + Q + '.lean', 'w').write('import MixHoTM.V0Core\n\n' + opt % 0 + '/-! # FWSG.%s (famsWrapB1, generated by py/fwb1_pair_v1.py): doubled rows (two zeros, J = %d) of FWSG.%s, unknowns %s -/\n\nnamespace FWSG.%s\nopen MixHoTM.V0\n\nnoncomputable def body : List Ins := [%s]\n\nnoncomputable def outB : List Nat := [%s]\n\nend FWSG.%s\n' % (Q, J, CH, UNK, Q, ', '.join(ins_lean(t) for t in body), ', '.join(map(str, outB)), Q))
    subprocess.run([sys.executable, '-B', HERE + '/fwb1_cse_v1.py', F + Q + '.lean', '20', 'FWSG.%sJ' % Q, F + Q + 'J.lean', 'FWSG.' + Q], check=True); kb, ko = killprog(J); nk = len(ko); kind = UNK[0]
    k2, fk, rw = {'Z': ('k2Z C.σ', 'fZ C.σ', 'k2Z, rowZN, AcN'), 'P': ('k2P', 'fP', 'k2P, rowPN'), 'S': ('k2S %s' % UNK[1:], 'fS %s' % UNK[1:], 'k2S, rowSN')}[kind]
    simp = ('simp (config := { maxSteps := 400000000 }) only [%s, ceval, varsP, List.nil_append,\n    List.cons_append, Nat.reduceAdd, List.foldl_cons, List.foldl_nil, cstep, chartEnv, Nat.ofNat_pos, ↓reduceIte,\n    Nat.one_lt_ofNat, Nat.reduceLT, Nat.lt_add_one, lt_self_iff_false, tsub_self, Nat.reduceSub, rget, List.length_cons,\n'
            '    List.length_nil, zero_add, Nat.add_one_sub_one, List.getD_eq_getElem?_getD, getElem?_pos, List.getElem_cons_succ,\n    List.getElem_cons_zero, Option.getD_some, tsub_zero] at hR')
    SIMP[J] = simp
    def chain(j): v = ['p %d' % a for a in range(3) for _ in range(EX[a][j])]; return ' * '.join(v) if v else 'kc 1 0'
    L = ['import FWSG.PairF', 'import FWSG.%sK' % CH, 'import FWSG.' + Q, 'import FWSG.%sJ' % Q, 'import FWSG.%sJ_ok' % Q, '', opt % 40000000 + '/-! # FWSG.%sK (famsWrapB1, generated by py/fwb1_pair_v1.py): the chart of FWSG.%s for two zeros, J = %d: traces of the doubled rows and of the kill, instance of `FWSG.K.ChartK2` -/' % (Q, CH, J), '', 'namespace FWSG.%s' % Q, '',
         'open MixHoTM.V0 MixHoTM.Sem PK2 PK2.RG UTRS0M FWSG.Z FWSG.K FWSG.K.N2 FWSG.' + CH, '']
    L += ['theorem m%d (y : ℕ → ℂ) : mOf y %d = y %d := rfl' % (j, j, j) for j in range(10)] + ['theorem h%d (y : ℕ → ℂ) : hOf %d y %d = %s := rfl' % (j, J, j, 'y %d' % (10 + j if j < J else 9 + j) if j != J else '1') for j in range(10)]
    if kind == 'S': b0 = int(UNK[1]); L += ['theorem Yn%d (x : ℕ → N2) : YN %d x %d = %s := rfl' % (j, b0, j, 'ct 1' if j == b0 else 'x %d' % others(b0).index(j)) for j in range(4)]; rw += ', Yn0, Yn1, Yn2, Yn3'
    mh = ', '.join('m%d, h%d' % (j, j) for j in range(10))
    L += ['', '/-- **the traced rows** -/', 'theorem row (y p : ℕ → ℂ) : ∀ i < 20, chartRow 20 body outB y p i = row2 (%s) %d (C.M p) y i := by' % (k2, J), '  intro i hi', '  unfold chartRow',
          '  generalize hR : body.foldl (cstep (chartEnv 20 y p)) (ceval (chartEnv 20 y p) (varsP (20 + 3))) = R', '  ' + simp % 'body', '  subst hR', '  interval_cases i <;>',
          '    simp (config := { maxSteps := 400000000 }) only [outB, rget, List.length_cons, List.length_nil,', '      Nat.reduceAdd, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, zero_add, tsub_zero] <;>',
          '    simp only [row2, Nat.reduceLT, ↓reduceIte, Nat.reduceSub, %s, cub, ad, sb, ml, sc, ct, qx, cmk, M0, M1, M2, M3, %s] <;>' % (rw, mh), '    push_cast <;>', '    ring1', '',
          '/-- the program of the outputs of the kill at both zeros -/', 'def nzB : List Ins := [%s]' % ', '.join(ins_lean(t) for t in kb), 'def nzO : List ℕ := [%s]' % ', '.join(map(str, ko)), '',
          'theorem kc1z : kc 1 0 = 1 := by rw [kc_z]; norm_num'] + ['theorem W%d (p : ℕ → ℂ) : C.M p %d = %s := by rw [M%d]; first | ring1 | (rw [kc1z]; ring1)' % (i, i, chain(j), i) for i, j in enumerate(pl)]
    L += ['theorem WM (p : ℕ → ℂ) : C.M p = ![%s] := by' % ', '.join(chain(j) for j in pl), '  funext j; fin_cases j', '  exacts [W0 p, W1 p, W2 p, W3 p]', '',
          'theorem krow (y p : ℕ → ℂ) : ∀ i < %d, chartRow 22 nzB nzO y p i = pk (%s) (fun j => y 20 * y 20 * C.M p j) (qx (mOf y) (hOf %d y)) (y 19) (y 21) i := by' % (nk, fk, J), '  rw [WM, hK_eq]', '  intro i hi', '  unfold chartRow',
          '  generalize hR : nzB.foldl (cstep (chartEnv 22 y p)) (ceval (chartEnv 22 y p) (varsP (22 + 3))) = R', '  ' + simp % 'nzB', '  subst hR', '  interval_cases i <;>',
          '    simp (config := { maxSteps := 400000000 }) only [nzO, rget, List.length_cons, List.length_nil,', '      Nat.reduceAdd, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, zero_add, tsub_zero] <;>', '    rfl', '',
          '/-- **the chart for two zeros** -/', 'theorem ch : ChartK2 (%s) %d (%s) C body outB FWSG.%sJ.prog2 FWSG.%sJ.out2 FWSG.%sJ.mp nzB nzO where' % (k2, J, fk, Q, Q, Q), '  hJ := by norm_num', '  ok := C_ok', '  hσ := rfl', '  cse := FWSG.%sJ.cse' % Q, '  wf := by decide +kernel', '  out := by decide +kernel', '  row := row',
          '  kwf := by decide +kernel', '  kout := by', '    show ∀ i < %d, _' % nk, '    decide +kernel', '  kpr := PKL.progOK_of_b _ (by decide +kernel)', '  krow := krow', '', 'end FWSG.' + Q, '', '#print axioms FWSG.%s.ch' % Q]
    open(F + Q + 'K.lean', 'w').write('\n'.join(L) + '\n'); print('PAIR CHART', Q, 'body', len(body), 'kill', len(kb), 'outputs', nk, '%.0f s' % (time.time() - t0), flush=True); return Q
JS = sorted({int(b['J']) for b in BX}); CQ = {}
for J in JS:
    with Once(CH + 'Q%d' % J) as new: CQ[J] = chart2(J) if new else CH + 'Q%d' % J
KP_ = 0; KP = {J: full(*killprog(J)) for J in JS}
# nodes, polynomials
nd = np.cos(np.pi * (np.arange(6) + .5) / 6); UU = np.array(list(itertools.product(nd, nd, nd))); E6 = np.array(T6); M6 = UU[:, 0:1] ** E6[:, 0] * UU[:, 1:2] ** E6[:, 1] * UU[:, 2:3] ** E6[:, 2]; T4 = MT.monos(4); E4 = np.array(T4); M4 = UU[:, 0:1] ** E4[:, 0] * UU[:, 1:2] ** E4[:, 1] * UU[:, 2:3] ** E4[:, 2]; P4 = np.linalg.pinv(M4)
ix4 = [T6.index(tuple(m)) if tuple(m) in T6 else T6.index(m) for m in T4]; fld = lambda s, i: (lambda f: -(f >> 1) if f & 1 else f >> 1)((int(s) >> (96 * i)) & ((1 << 96) - 1)); enc = lambda v: 2 * abs(v) + (v < 0)
def stream(c): return (sum(enc(int(round(float(v) * 2. ** 40)) << 24) << (96 * a) for v, a in zip(c, ix4)), 0)
def odd(a, b, D): return a[0] * b[0] + D * a[1] * b[1], a[0] * b[1] + a[1] * b[0]
def sizes(b, J):   # S, even and odd part of T, D at the nodes, for the scaled masses (S = 1)
    C = b['C']; y = np.array([(M6 @ np.array([fld(C['cen_st'][l][0][0], a) for a in range(165)], float) + 1j * (M6 @ np.array([fld(C['cen_st'][l][0][1], a) for a in range(165)], float))) / 2. ** 64 for l in range(20)])
    p = (np.array([float(v) for v in b['ci']]) + np.array([float(v) for v in b['hi_']]) * UU) / 2. ** 64; M = np.array([np.prod([p[:, a] ** EX[a][j] for a in range(3)], axis=0) for j in pl]); SS = M[0] * (M[1] + M[2] + M[3]) + M[1] * (M[2] + M[3]) + M[2] * M[3]; M = M / np.sqrt(SS)
    D = y[19]; x = [(y[j], y[10 + j] if j < J else np.ones(len(D)) if j == J else y[9 + j]) for j in range(10)]; ad = lambda a, c: (a[0] + c[0], a[1] + c[1]); sc = lambda m, a: (m * a[0], m * a[1]); ts = lambda q: tuple(M[0] * (M[1] * x[q][e] + M[2] * x[q + 1][e] + M[3] * x[q + 2][e]) + M[1] * (M[2] * x[q + 3][e] + M[3] * x[q + 4][e]) + M[2] * M[3] * x[q + 5][e] for e in (0, 1))
    if UNK[0] == 'Z': T = ad(odd(odd(x[3], x[3], D), tuple(M[0] * (M[1] * x[4][e] + M[2] * x[5][e]) + M[1] * M[2] * x[6][e] for e in (0, 1)), D), tuple(M[3] * (M[0] * x[7][e] + M[1] * x[8][e] + M[2] * x[9][e]) for e in (0, 1)))
    elif UNK == 'P': T = ts(4)
    else: t = ts(3); g = odd(x[9], t, D); T = odd(odd(g, g, D), t, D)
    return SS, T, D
RO2 = lambda J: '(FWSG.K.roP2 %d)' % J if UNK == 'P' else '(FWSG.K.roZ2 FWSG.%s.C.σ %d)' % (CH, J)

REALM = os.environ.get('REALK', '1') if UNK[0] in 'PZ' else '0'; REALK = REALM == '1'; assert tuple(T6[0]) == (0, 0, 0)   # REALK=1: a box with real zeros takes the leaf at once; 2: only when the usual kill fails; 0: never
def real2(C, J):
    """True / False: symmetric centre with d imaginary / d real, and D of the sign of two real zeros over the box; None otherwise"""
    cs = C['cen_st']; nb = lambda im, j: im and j < 4; nb2 = lambda im, a: nb(im, a) if a < 10 else nb(im, J) != nb(im, a - 10 if a < 10 + J else a - 9) if a < 19 else False
    if any(len(q) != 1 for q in cs): return None
    for im in (True, False) if UNK == 'P' else (False,):
        if all(int(cs[a][0][0 if nb2(im, a) else 1]) == 0 for a in range(20)):
            d = [fld(cs[19][0][0], i) for i in range(len(T6))]; r = sum(abs(v) for v in d[1:]) + int(C['radN'][19])
            if (d[0] + r <= 0) if nb(im, J) else (r <= d[0]): return im
    return None
def realbox(n, b, J, C, c, h, rad):
    """the box with two real zeros by the leaf C31R.KR, or None"""
    im = real2(C, J)
    if im is None: return None
    s = NAM[n]; Q = CQ[J]; es = ('(1, 0, 0)', '(0, 1, 0)', '(0, 0, 1)'); w = 'true' if im else 'false'; Kd, k2 = ('FWSG.%s.Kd' % CH, 'FWSG.K.k2P') if UNK == 'P' else ('(FWSG.K.kZ FWSG.%s.C.σ)' % CH, '(FWSG.K.k2Z FWSG.%s.C.σ)' % CH)
    L = ['namespace FWSG.D.' + s, 'noncomputable def radN : List Nat := %s' % lst(str(v) for v in rad), 'noncomputable def rinN : List Nat := %s' % lst(str(int(v)) for v in C['rinN']), 'noncomputable def pcs : List (List ((Nat × Nat × Nat) × Int)) := %s' % lst('[((0, 0, 0), (%d)), (%s, (%d))]' % (c[a], es[a], h[a]) for a in range(3)),
         'noncomputable def parSt : List (List (Nat × Nat)) := %s' % lst(['[]'] * 20), 'noncomputable def lamSt : List (List (Nat × Nat)) := []', 'noncomputable def cenSt : List (List (Nat × Nat)) := %s' % lst(lst(pr(t) for t in q) for q in C['cen_st']), 'noncomputable def ySt : List (List (List (Nat × Nat))) := %s' % lst(lst(lst(pr(t) for t in q) for q in w_) for w_ in C['Y_st']),
         'theorem ok : certOKF K10 K6 10 6 96 FWSG.Ch.ts FWSG.Ch.tsY pcs parSt lamSt cenSt ySt radN rinN 20 FWSG.%s.body FWSG.%s.outB FWSG.%sJ.prog2 FWSG.%sJ.out2 = true := by decide +kernel' % (Q, Q, Q, Q), 'end FWSG.D.' + s, '']
    R = ['namespace FWSG.C.' + s, 'noncomputable def T : PTube1 := FWSG.K.TOf2 FWSG.%s.body FWSG.%s.outB D.%s.pcs D.%s.parSt D.%s.lamSt D.%s.cenSt D.%s.radN' % (Q, Q, s, s, s, s, s), 'def c : ℤ × ℤ × ℤ := (%d, %d, %d)' % tuple(c), 'def h : ℤ × ℤ × ℤ := (%d, %d, %d)' % tuple(h),
         'theorem all : OKC T c h ∧ LocP T D.%s.rinN ∧ FWSG.K.BoxK2 %s %d FWSG.%s.C T :=' % (s, k2, J, CH), '  FWSG.K.box_facts2 FWSG.%s.ch D.%s.ok%s' % (Q, s, ' (by decide +kernel)' * 7), 'theorem okc : OKC T c h := all.1', 'theorem loc : LocP T D.%s.rinN := all.2.1' % s, 'theorem cell : FWSG.K.BoxK2 %s %d FWSG.%s.C T := all.2.2' % (k2, J, CH),
         *(('theorem ks : C31R.symF T (C31R.nb2 %s %d) = true := by decide +kernel' % (w, J), 'theorem kd : C31R.dsgB T (C31R.nb %s %d) = true := by decide +kernel' % (w, J)) if UNK == 'P' else ('theorem ks : C31R.symF T (fun _ => false) = true := by decide +kernel', 'theorem kd : C31R.dsgB T false = true := by decide +kernel')),
         'theorem kr : ∀ (ρ : Fin 3 → ℝ) (u : Fin 10 → ℂ) (x : ℕ → ℂ), (ρ, x) ∈ FWSG.K.Z2 %d (FWSG.K.ZK FWSG.%s.C T) → (%s).Rel x u → Z10 ρ u → C31R.KR (ρ, u) := %s' % (J, CH, Kd, 'C31R.kr_real2 (by norm_num) okc cell %s ks kd' % w if UNK == 'P' else 'C31RF.Zc.kr_realZ2 okc cell ks kd'), 'end FWSG.C.' + s, '']
    return n, '\n'.join(L), '\n'.join(R), 0., 0., J, 0., 0., 'R', ()
def work(t):
    n, b = t; J = int(b['J']); C = b['C']; c, h = [int(v) for v in b['ci']], [int(v) for v in b['hi_']]; rad = [int(v) for v in C['radN']]; e = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    if REALK:
        r_ = realbox(n, b, J, C, c, h, rad)
        if r_ is not None: return r_
    SS, T, D = sizes(b, J)
    w = np.sqrt(np.abs(D)) * np.abs(T[1]) * 1.041; a = np.min([(c_ + p * T[0].real - q * T[0].imag) / k for c_, p, q, k in FM], axis=0); mg = float(np.min(a - w)); be = np.maximum(w + .5 * (a - w), 1e-3); mu = stream(P4 @ np.sqrt(be)); best = None; fast = os.environ.get('FZFAST') == '1' and mg > float(os.environ.get('FZROOM', '.04')) and not os.environ.get('FORCET') and not os.environ.get('FORCEX2')   # posCs from the converter (fwb1_cellS_v1.py, FZF)
    for sc in (np.ones(len(SS)), np.maximum(a - be, max(.15 * np.max(a - be), 1e-4))):   # the masses scaled with S = 1, or so that the smallest form is about constant
        ph = stream(P4 @ (SS * sc) ** -.25)
        if fast: best = (0., ph, []); break
        inv = [XT.gparX(KR, [((0, 0, 0), c[a_]), (e[a_], h[a_])]) for a_ in range(3)] + [XT.gdataX(KR, 96, T6, [])] * N + [XT.gwiden(XT.gdataX(KR, 96, T6, [(int(a_), int(z)) for a_, z in C['cen_st'][l]]), rad[l] + rad[20 + l]) for l in range(20)] + [XT.gdataX(KR, 96, T6, [ph]), XT.gdataX(KR, 96, T6, [mu])]
        P_, O_ = KP[J]; regs = X.tvalues(OR, inv, P_); cs = []
        for q in O_: m = X.tget(OR, regs, q); a_, z = int(MT.c0(KR, m.cs[0][0])), int(MT.c0(KR, m.cs[0][1])); cs.append((a_, z, 64, int(XT.gmagN(IR, XT.gsub(IR, m, XT.gcstD(IR, a_, z, 64))))))
        kw = max(q[3] / q[0] if q[0] > 0 else 99. for q in cs)
        if best is None or kw < best[0]: best = (kw, ph, cs)
        if kw < .9 or mg <= 0: break
    if best[0] >= 1 and mg > 0 and not fast and not os.environ.get('FORCET') and not os.environ.get('FORCEX2') and os.environ.get('FLATMU', '1') == '1':   # constant allowance for the odd part
        wm, am = float(np.max(w)), float(np.min(a))
        for f_ in (1.4, 1.2, 1.7, 2.1, 2.7):
            if best[0] < .9 or f_ * wm > .93 * am: continue
            be2 = np.full(len(SS), f_ * wm); mu2 = stream(P4 @ np.sqrt(be2))
            for sc in (np.ones(len(SS)), np.maximum(a - be2, max(.15 * np.max(a - be2), 1e-4))):
                ph = stream(P4 @ (SS * sc) ** -.25)
                inv = [XT.gparX(KR, [((0, 0, 0), c[a_]), (e[a_], h[a_])]) for a_ in range(3)] + [XT.gdataX(KR, 96, T6, [])] * N + [XT.gwiden(XT.gdataX(KR, 96, T6, [(int(a_), int(z)) for a_, z in C['cen_st'][l]]), rad[l] + rad[20 + l]) for l in range(20)] + [XT.gdataX(KR, 96, T6, [ph]), XT.gdataX(KR, 96, T6, [mu2])]
                P_, O_ = KP[J]; regs = X.tvalues(OR, inv, P_); cs = []
                for q in O_: m = X.tget(OR, regs, q); a_, z = int(MT.c0(KR, m.cs[0][0])), int(MT.c0(KR, m.cs[0][1])); cs.append((a_, z, 64, int(XT.gmagN(IR, XT.gsub(IR, m, XT.gcstD(IR, a_, z, 64))))))
                kw = max(q[3] / q[0] if q[0] > 0 else 99. for q in cs)
                if kw < best[0]: best = (kw, ph, cs); mu = mu2
                if kw < .9: break
    kw, ph, cs = best
    s = NAM[n]; Q = CQ[J]; es = ('(1, 0, 0)', '(0, 1, 0)', '(0, 0, 1)')
    L = ['namespace FWSG.D.' + s, 'noncomputable def radN : List Nat := %s' % lst(str(v) for v in rad), 'noncomputable def rinN : List Nat := %s' % lst(str(int(v)) for v in C['rinN']), 'noncomputable def pcs : List (List ((Nat × Nat × Nat) × Int)) := %s' % lst('[((0, 0, 0), (%d)), (%s, (%d))]' % (c[a], es[a], h[a]) for a in range(3)),
         'noncomputable def parSt : List (List (Nat × Nat)) := %s' % lst(['[]'] * 20), 'noncomputable def lamSt : List (List (Nat × Nat)) := []', 'noncomputable def cenSt : List (List (Nat × Nat)) := %s' % lst(lst(pr(t) for t in q) for q in C['cen_st']), 'noncomputable def ySt : List (List (List (Nat × Nat))) := %s' % lst(lst(lst(pr(t) for t in q) for q in w) for w in C['Y_st']),
         'noncomputable def xs : List (List (Nat × Nat)) := [[%s], [%s]]' % (pr(ph), pr(mu)), 'theorem ok : certOKF K10 K6 10 6 96 FWSG.Ch.ts FWSG.Ch.tsY pcs parSt lamSt cenSt ySt radN rinN 20 FWSG.%s.body FWSG.%s.outB FWSG.%sJ.prog2 FWSG.%sJ.out2 = true := by decide +kernel' % (Q, Q, Q, Q), 'end FWSG.D.' + s, '']
    Kd, k2 = ('(FWSG.K.kZ FWSG.%s.C.σ)' % CH, '(FWSG.K.k2Z FWSG.%s.C.σ)' % CH) if UNK[0] == 'Z' else ('FWSG.%s.Kd' % CH, 'FWSG.K.k2P' if UNK == 'P' else '(FWSG.K.k2S %s)' % UNK[1:])
    R = ['namespace FWSG.C.' + s, 'noncomputable def T : PTube1 := FWSG.K.TOf2 FWSG.%s.body FWSG.%s.outB D.%s.pcs D.%s.parSt D.%s.lamSt D.%s.cenSt D.%s.radN' % (Q, Q, s, s, s, s, s), 'def c : ℤ × ℤ × ℤ := (%d, %d, %d)' % tuple(c), 'def h : ℤ × ℤ × ℤ := (%d, %d, %d)' % tuple(h), 'noncomputable def posCs : List (ℤ × ℤ × ℕ × ℕ) := %s' % lst('((%d), (%d), %d, %d)' % q for q in cs),
         'theorem all : OKC T c h ∧ LocP T D.%s.rinN ∧ FWSG.K.BoxK2 %s %d FWSG.%s.C T ∧ FWSG.K.RecQ %s (FWSG.Z.MTZ FWSG.%s.C T) (FWSG.K.Z2 %d (FWSG.K.ZK FWSG.%s.C T)) :=' % (s, k2, J, CH, Kd, CH, J, CH), '  FWSG.K.pair_facts (xs := D.%s.xs) (posCs := posCs) FWSG.%s.ch D.%s.ok%s' % (s, Q, s, ' (by decide +kernel)' * 12),
         'theorem okc : OKC T c h := all.1', 'theorem loc : LocP T D.%s.rinN := all.2.1' % s, 'theorem cell : FWSG.K.BoxK2 %s %d FWSG.%s.C T := all.2.2.1' % (k2, J, CH), '/-- **both zeros over the masses of the box, with the kill** -/', 'theorem rec : FWSG.K.RecQ %s (FWSG.Z.MTZ FWSG.%s.C T) (FWSG.K.Z2 %d (FWSG.K.ZK FWSG.%s.C T)) := all.2.2.2' % (Kd, CH, J, CH), 'end FWSG.C.' + s, '']
    if kw < 1 and not os.environ.get('FORCET') and not os.environ.get('FORCEX2'): return n, '\n'.join(L), '\n'.join(R).replace('theorem rec :', 'theorem rq :'), kw, mg, J, float(np.max(w)), float(np.min(a)), 'H', ()
    q = None if os.environ.get('FORCEX2') else TB.parts(C, c, h, EX, UNK, J, int(os.environ.get('PARTS', '64')))
    x2 = x3 = None
    if q is None and os.environ.get('K71') == '1' and UNK[0] in 'PZ':   # HOLD or number 71 on every rotation (fwb1_pair71_v1.py, FWSG.Pair71)
        import fwb1_pair71_v1 as P71
        ph1 = stream(P4 @ SS ** -.25); kb_, ko_ = killprog(J)
        if os.environ.get('K71DIR', '1') == '1':
            import fwb1_pair71_v4 as P73
            x3 = P73.kill(C, c, h, EX, J, kb_, REG[J], ko_, lambda v: stream(P4 @ v), w, ph1)
        inv = lambda m_: [XT.gparX(KR, [((0, 0, 0), c[a_]), (e[a_], h[a_])]) for a_ in range(3)] + [XT.gdataX(KR, 96, T6, [])] * N + [XT.gwiden(XT.gdataX(KR, 96, T6, [(int(a_), int(z)) for a_, z in C['cen_st'][l]]), rad[l] + rad[20 + l]) for l in range(20)] + [XT.gdataX(KR, 96, T6, [ph1]), XT.gdataX(KR, 96, T6, [m_])]
        x2 = None if x3 else P71.kill2(inv, kb_, ko_, full, lambda v: stream(P4 @ v), w, c, h, EX)
    if q is None and x2 is None and x3 is None and REALM == '2':
        r_ = realbox(n, b, J, C, c, h, rad)
        if r_ is not None: return r_
    if q is None and x2 is None and x3 is None: return n, '', '', kw, mg, J, float(np.max(w)), float(np.min(a)), '-', ()
    L = [l for l in L if not l.startswith('noncomputable def xs ')] if q else [l if not l.startswith('noncomputable def xs ') else 'noncomputable def xs : List (List (Nat × Nat)) := [[%s], [%s]]' % (pr(ph1), pr((x2 or x3)['mu'])) for l in L]
    R = ['namespace FWSG.C.' + s, 'noncomputable def T : PTube1 := FWSG.K.TOf2 FWSG.%s.body FWSG.%s.outB D.%s.pcs D.%s.parSt D.%s.lamSt D.%s.cenSt D.%s.radN' % (Q, Q, s, s, s, s, s), 'def c : ℤ × ℤ × ℤ := (%d, %d, %d)' % tuple(c), 'def h : ℤ × ℤ × ℤ := (%d, %d, %d)' % tuple(h),
         'theorem all : OKC T c h ∧ LocP T D.%s.rinN ∧ FWSG.K.BoxK2 %s %d FWSG.%s.C T :=' % (s, k2, J, CH), '  FWSG.K.box_facts2 FWSG.%s.ch D.%s.ok%s' % (Q, s, ' (by decide +kernel)' * 7), 'theorem okc : OKC T c h := all.1', 'theorem loc : LocP T D.%s.rinN := all.2.1' % s, 'theorem cell : FWSG.K.BoxK2 %s %d FWSG.%s.C T := all.2.2' % (k2, J, CH)]
    st = '∀ (ρ : Fin 3 → ℝ) (u : Fin 10 → ℂ) (x : ℕ → ℂ), (ρ, x) ∈ FWSG.K.Z2 %d (FWSG.K.ZK FWSG.%s.C T) → (%s).Rel x u → Z10 ρ u → FWSG.X.KA (ρ, u)' % (J, CH, Kd)
    if x3: R += [x.replace('@S@', s) for x in P73.lean3(x3, CH, Q, UNK, J, Kd, 'DQ%sJ%d' % (ID, J))] + ['end FWSG.C.' + s, '']; return n, '\n'.join(L), '\n'.join(R), x3['room'], mg, J, float(np.max(w)), float(np.min(a)), 'X', ('D',)
    if x2: R += [x.replace('@S@', s) for x in P71.lean2(x2, CH, Q, UNK, J, Kd)] + ['end FWSG.C.' + s, '']; return n, '\n'.join(L), '\n'.join(R), x2['room'], mg, J, float(np.max(w)), float(np.min(a)), 'X', ()
    if q['kind'] == 'TP': l_, t1_, t2_ = TB.lean_parts(q, RO2(J), 'FWSG.%s.ch.ok' % Q, 'kl', st, '@NS@'); R += [x.replace('KPt %s T', 'KPt %s %d FWSG.%s.C T' % (Kd, J, CH)) for x in l_] + [t1_, t2_]; As = tuple(sorted({t_['A'] for t_ in TB.leaves_of(q['tree'])})); val = max(t_['D']['value'] for t_ in TB.leaves_of(q['tree']))
    else: R += TB.lean_two(q, RO2(J), 'FWSG.%s.ch.ok' % Q, 'kl', st); As = (); val = q['D']['value']
    R += ['end FWSG.C.' + s, '']
    return n, '\n'.join(L), '\n'.join(R), val, mg, J, float(np.max(w)), float(np.min(a)), q['kind'] + (str(q['n']) if q['kind'] == 'TP' else ''), As
with mp.get_context('fork').Pool(NP) as PO: R = sorted(PO.map(work, list(enumerate(BX)), chunksize=1))
good = [q for q in R if q[8] == 'H']; goodT = [q for q in R if q[8][0] == 'T']; goodX = [q for q in R if q[8] == 'X']; nx = (len(goodX) + PER - 1) // PER; nb = (len(good) + PER - 1) // PER; nt = (len(goodT) + PER - 1) // PER; goodR = [q for q in R if q[8] == 'R']; nr = (len(goodR) + PER - 1) // PER; blk = {}; none = [NAM[q[0]] for q in R if q[8] == '-']
for b in range(nb):
    m = good[b * PER:(b + 1) * PER]; QS = sorted({CQ[q[5]] for q in m})
    for q in m: blk[q[0]] = b
    open('%sLp%sB%04d.lean' % (F, ID, b), 'w').write('import PKL.CertF\nimport FWSG.Ch\n' + ''.join('import FWSG.%s\nimport FWSG.%sJ\n' % (q, q) for q in QS) + '\n' + opt % 0 + '/-! # FWSG.Lp%sB%04d (famsWrapB1, generated by py/fwb1_pair_v1.py): light certificates of boxes with two zeros of the tree %s (rt2Xing1), chart %s -/\n\nopen MixTM5 MixTMKitsW192 PKL PKL.Fast\n\n' % (ID, b, H['tree'], CH) + '\n'.join(q[1] for q in m))
    open('%sHp%sB%04d.lean' % (F, ID, b), 'w').write(''.join('import FWSG.%sK\n' % q for q in QS) + 'import FWSG.Lp%sB%04d\n\n' % (ID, b) + opt % 8000000 + '/-! # FWSG.Hp%sB%04d (famsWrapB1, generated by py/fwb1_pair_v1.py): held boxes with two zeros of the tree %s, chart %s -/\n\nopen PK2 PK2.RG GBC127A1.TP NKTube NKTube.DC10\n\n' % (ID, b, H['tree'], CH) + '\n'.join(q[2] for q in m) + '\n' + '\n'.join('#print axioms FWSG.C.%s.all' % NAM[q[0]] for q in m) + '\n')
for b in range(nt):
    m = goodT[b * PER:(b + 1) * PER]; QS = sorted({CQ[q[5]] for q in m})
    for q in m: blk[q[0]] = 'T%d' % b
    open('%sLt%sB%04d.lean' % (F, ID, b), 'w').write('import PKL.CertF\nimport FWSG.Ch\n' + ''.join('import FWSG.%s\nimport FWSG.%sJ\n' % (q, q) for q in QS) + '\n' + opt % 0 + '/-! # FWSG.Lt%sB%04d (famsWrapB1, generated by py/fwb1_pair_v3.py): light certificates of boxes with two zeros of %s, chart %s (kill T1) -/\n\nopen MixTM5 MixTMKitsW192 PKL PKL.Fast\n\n' % (ID, b, H['tree'], CH) + '\n'.join(q[1] for q in m))
    As = sorted({x for q in m for x in q[9] if not TB.std(x)}); ns = 'FWSG.WP.%sB%04d' % (ID, b)
    open('%sHt%sB%04d.lean' % (F, ID, b), 'w').write('import FWSG.FactsB\n' + 'import FWSG.PrtW\n' + ('import FWSG.PairTZ\n' if UNK[0] == 'Z' else '') + ''.join('import FWSG.%sK\n' % q for q in QS) + 'import FWSG.Lt%sB%04d\n\n' % (ID, b) + opt % 8000000 + '/-! # FWSG.Ht%sB%04d (famsWrapB1, generated by py/fwb1_pair_v3.py): held boxes with two zeros of %s, chart %s, kill T1 over the whole box -/\n\nopen PK2 PK2.RG GBC127A1.TP NKTube NKTube.DC10 FWSG.K\n\n' % (ID, b, H['tree'], CH) + ('\n'.join(TB.lean_w(As, ns)) + '\n' if As else '') + '\n'.join(q[2].replace('@NS@', ns) for q in m) + '\n' + '\n'.join('#print axioms FWSG.C.%s.kl' % NAM[q[0]] for q in m[:1]) + '\n')
JD = sorted({q[5] for q in goodX if 'D' in q[9]})   # J with boxes in the direct form: one register lemma each
for J in JD:
    import fwb1_pair71_v4 as P73
    if J not in SIMP: SIMP[J] = SIMPT
    killprog(J); fk_ = {'Z': 'fZ FWSG.%s.C.σ' % CH, 'P': 'fP'}[UNK[0]]; open('%sDQ%sJ%d.lean' % (F, ID, J), 'w').write(P73.regmod('DQ%sJ%d' % (ID, J), CH, CQ[J], J, fk_, REG[J], SIMP[J], opt))
for b in range(nx):
    m = goodX[b * PER:(b + 1) * PER]; QS = sorted({CQ[q[5]] for q in m}); DS = sorted({'DQ%sJ%d' % (ID, q[5]) for q in m if 'D' in q[9]})
    for q in m: blk[q[0]] = 'X%d' % b
    open('%sLq%sB%04d.lean' % (F, ID, b), 'w').write('import PKL.CertF\nimport FWSG.Ch\n' + ''.join('import FWSG.%s\nimport FWSG.%sJ\n' % (q, q) for q in QS) + '\n' + opt % 0 + '/-! # FWSG.Lq%sB%04d (famsWrapB1, generated by py/fwb1_pair_v3.py): light certificates of boxes with two zeros of %s, chart %s (kill HOLD or number 71) -/\n\nopen MixTM5 MixTMKitsW192 PKL PKL.Fast\n\n' % (ID, b, H['tree'], CH) + '\n'.join(q[1] for q in m))
    open('%sHq%sB%04d.lean' % (F, ID, b), 'w').write('import FWSG.FactsB\nimport FWSG.Pair71\n' + ('import FWSG.K71DirV1\n' if DS else '') + ''.join('import FWSG.%s\n' % q for q in DS) + ''.join('import FWSG.%sK\n' % q for q in QS) + 'import FWSG.Lq%sB%04d\n\n' % (ID, b) + opt % 8000000 + '/-! # FWSG.Hq%sB%04d (famsWrapB1, generated by py/fwb1_pair_v3.py): held boxes with two zeros of %s, chart %s, kill HOLD or number 71 on every rotation -/\n\nopen PK2 PK2.RG GBC127A1.TP NKTube NKTube.DC10 FWSG.K\n\n' % (ID, b, H['tree'], CH) + '\n'.join(q[2] for q in m) + '\n' + '\n'.join('#print axioms FWSG.C.%s.kx' % NAM[q[0]] for q in m) + '\n')
for b in range(nr):
    m = goodR[b * PER:(b + 1) * PER]; QS = sorted({CQ[q[5]] for q in m})
    for q in m: blk[q[0]] = 'R%d' % b
    open('%sLe%sB%04d.lean' % (F, ID, b), 'w').write('import PKL.CertF\nimport FWSG.Ch\n' + ''.join('import FWSG.%s\nimport FWSG.%sJ\n' % (q, q) for q in QS) + '\n' + opt % 0 + '/-! # FWSG.Le%sB%04d (generated by py/fwb1_pairR_v1.py, c31Lead2 after famsWrapB1): light certificates of boxes with two real zeros of %s, chart %s -/\n\nopen MixTM5 MixTMKitsW192 PKL PKL.Fast\n\n' % (ID, b, H['tree'], CH) + '\n'.join(q[1] for q in m))
    open('%sHe%sB%04d.lean' % (F, ID, b), 'w').write('import FWSG.FactsB\nimport C31R.RealPairV1\n' + ('import C31RF.RealPairZV1\n' if UNK[0] == 'Z' else '') + ''.join('import FWSG.%sK\n' % q for q in QS) + 'import FWSG.Le%sB%04d\n\n' % (ID, b) + opt % 8000000 + '/-! # FWSG.He%sB%04d (generated by py/fwb1_pairR_v1.py, c31Lead2 after famsWrapB1): held boxes with two real zeros of %s, chart %s: no kill is needed (C31R.kr_real2) -/\n\nopen PK2 PK2.RG GBC127A1.TP NKTube NKTube.DC10 FWSG.K\n\n' % (ID, b, H['tree'], CH) + '\n'.join(q[2] for q in m) + '\n' + '\n'.join('#print axioms FWSG.C.%s.kr' % NAM[q[0]] for q in m) + '\n')
w_ = lambda f, R_: open(OUT + '/' + f, 'w').write(''.join('\t'.join(map(str, r)) + '\n' for r in R_))
w_('PAIRS.tsv', [(NAM[q[0]], blk.get(q[0], -1), *BX[q[0]]['ci'], *BX[q[0]]['hi_'], BX[q[0]]['number'], ' '.join('%s:%r:%s' % tuple(c) for c in BX[q[0]]['cuts']) or '-', q[5], '%.3f' % q[3], '%.3f' % q[4], '%.3f' % q[6], '%.3f' % q[7], '%.3f' % BX[q[0]]['worst'], q[8]) for q in R])
w_('build_pair.txt', [('FWSG.' + CH, 0), ('FWSG.%sJ' % CH, 0), ('FWSG.%sJ_ok' % CH, 1), ('FWSG.%sK' % CH, 2)] + [(m, s) for J in JS for m, s in (('FWSG.' + CQ[J], 0), ('FWSG.%sJ' % CQ[J], 0), ('FWSG.%sJ_ok' % CQ[J], 1), ('FWSG.%sK' % CQ[J], 3))] + [('FWSG.Lp%sB%04d' % (ID, b), 4) for b in range(nb)] + [('FWSG.Hp%sB%04d' % (ID, b), 11) for b in range(nb)] + [('FWSG.Lt%sB%04d' % (ID, b), 4) for b in range(nt)] + [('FWSG.Ht%sB%04d' % (ID, b), 11) for b in range(nt)] + [('FWSG.DQ%sJ%d' % (ID, J), 5) for J in JD] + [('FWSG.Le%sB%04d' % (ID, b), 4) for b in range(nr)] + [('FWSG.He%sB%04d' % (ID, b), 11) for b in range(nr)] + [('FWSG.Lq%sB%04d' % (ID, b), 4) for b in range(nx)] + [('FWSG.Hq%sB%04d' % (ID, b), 11) for b in range(nx)])
s = '%s tree %s chart %s: boxes with two zeros %d, J %s, kill H %d (largest ratio %.3f), T1 %d (largest value %.3f; a disc per zero %d; boxes cut for the kill %d, parts in all %d), number 71 %d (%d in the direct form), two real zeros %d, NO KILL %d %s, modules L %d H %d, %.0f s' % (ID, H['tree'], CH, len(R), JS, len(good), max([q[3] for q in good], default=0), len(goodT), max([q[3] for q in goodT], default=0), 0, sum(q[8] != 'TP1' for q in goodT), sum(int(q[8][2:]) for q in goodT), len(goodX), sum('D' in q[9] for q in goodX), len(goodR), len(none), ' '.join(none[:6]), nb + nt + nx + nr, nb + nt + nx + nr, time.time() - t0); open(OUT + '/SUMMARY_pair.txt', 'w').write(s + '\n'); print(s)
if none and os.environ.get('NOKILL', '') != '1': sys.exit(6)
