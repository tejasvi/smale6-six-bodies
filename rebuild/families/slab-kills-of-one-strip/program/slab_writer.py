"""slab_writer.py: the Lean text of ONE slab section: a tube cell of one strip of chart S1, a box inside the cell, a slab of s = sqrt(r).

The program repeats the test that Lean makes, in whole numbers (Taylor models of order 2 with scale 2^80): it cuts the box (tree t1, given), the slab
(tree t2) and the ranges of T and U (trees t3, t4) until every formula holds on every piece, and writes the trees, the literals and the theorems.
Every number is computed, nothing is searched by chance and nothing is rounded by the machine: the text is a function of the arguments and of the tables in data/.
With the compiled library twin.so (program/twin.c, needs GMP) it is about 150 times faster; without it the same numbers come out of plain Python.

  slab_writer.py TUBE LINE I K STRIP PROGRAM INSTANCE S_LO S_HI 1 DEPTH_S DEPTH_T OUT.lean NAMESPACE MARGIN  --split --compact --sbox=cu,cv,hu,hv --t1json=TREE
                 --labels=.. --scsr=SC,SR  [--partner] [--trimmed] [--older-tail] [--packmid | --packall] [--labe1] [--tz | --far] [--fastsplit=3]
TUBE, STRIP: one JSON record each, as a file or as the text itself.  make_texts.py calls it for every section of a module.
"""
import json
import math
import os
import sys

ARGV0 = list(sys.argv) + ['--tmlit', '--poison']
args = [a for a in sys.argv[1:] if not a.startswith('--')]
TUBE, LINE, SUBI, SUBK, STRIP, PLEAN, ATQ = args[0], int(args[1]), int(args[2]), int(args[3]), args[4], args[5], args[6]
SLO, SHI, F1, DMS, DMQ, OUT, NS = float(args[7]), float(args[8]), int(args[9]), int(args[10]), int(args[11]), args[12], args[13]
MARGIN = int(args[14]) if len(args) > 14 else 1024
SIGMA = 0
SCAN = '--scan' in sys.argv
FORCE = '--force' in sys.argv
PARTNER = '--partner' in ARGV0
OLDER = '--older-tail' in ARGV0
TRIMMED = '--trimmed' in ARGV0
HERE = os.path.dirname(os.path.abspath(__file__)) + '/'
TABLES = HERE + '../data/'
CLPRE = TABLES + ('stage1_prefix_partner_side.json' if PARTNER else 'stage1_prefix.json')
sys.argv = [sys.argv[0], '--tight', '--rcp2']
sys.path.insert(0, HERE)
import taylor as _GT
import taylor_fast as _GF
_GF.patch(_GT)
src = open(HERE + 'line_programs.py').read().replace('\nmain()\n', '\n')
g = {'__name__': 'm3'}
exec(compile(src, 'm3', 'exec'), g)
import taylor_four as M
M.RCP2 = False
T, SC = g['T'], g['SC']
crecip1, crecip2, rcen, ceval = g['crecip'], g['crecip2'], g['rcen'], g['ceval']
OMGN = 1046960471077192669696698
HALF = 604462909807314587353088
OUTS = [2, 50, 51, 52, 54, 86, 91, 92, 93]
EBDIR = [a_.split('=', 1)[1] for a_ in ARGV0 if a_.startswith('--eb=')]
EBDIR = EBDIR[0] if EBDIR else None
EBX = [0, 1, 3, 4, 5, 6, 7, 25, 26, 27, 29, 33, 35, 87] if EBDIR else []
EBT = {}
EBSTAT = {'tried': 0, 'passed': 0, 'f1fail': 0, 'f2fail': 0, 'dbg': 0, 'parts': 0, 'partok': 0}
EBV8 = bool(EBDIR) and 'ebq8' in EBDIR
EBC8 = {}
EBFD = [a_.split('=', 1)[1] for a_ in ARGV0 if a_.startswith('--faildump=')]
EBFD = EBFD[0] if EBFD else None
EBFDN = [0]
EBTMAX = [float(a_.split('=', 1)[1]) for a_ in ARGV0 if a_.startswith('--ebtmax=')]
EB_ON = [False]
prog = json.load(open(TABLES + 'stage1_program.json'))
K1J = [a_.split('=', 1)[1] for a_ in ARGV0 if a_.startswith('--k1json=')]
K1J = K1J[0] if K1J else TABLES + 'first_test.json'
k1 = json.load(open(K1J))
TZ = '--tz' in ARGV0
K1H5 = '--k1h5' in ARGV0
k1h5j = None
FAR = '--far' in ARGV0
assert not (TZ and FAR)
PROBE = '--probe' in ARGV0
BADP = set()
tzj = json.load(open(TABLES + 'near_test.json')) if TZ else None
FSK = k1['fs']
qt = json.load(open(TABLES + 'second_test.json'))
NC = 48
clpre = json.load(open(CLPRE))

LABS = [a_.split('=', 1)[1] for a_ in ARGV0 if a_.startswith('--labels=')]
LABS = LABS[0] if LABS else None
REGION = [a_.split('=', 1)[1] for a_ in ARGV0 if a_.startswith('--region=')]
REGION = [int(x) for x in REGION[0].split(',')] if REGION else None
if REGION:
    assert not LABS, '--region excludes --labels'
    LABS = 'region'
    _zi, _sa, _sr, _e = REGION
    assert 0 <= _zi < 3 and all(x in (0, 1) for x in (_sa, _sr, _e)), REGION
    _tf = lambda x: 'true' if x else 'false'
    SSET = set(c for c in range(48) if c // 16 == _zi and (c // 8) % 2 == _sa and (c // 4) % 2 == _sr and (c // 2) % 2 == _e)
    SLEAN = '(E1Leaf.QT4.allowedList (some %d) (some %s) (some %s) (some %s) none)' % (_zi, _tf(_sa), _tf(_sr), _tf(_e))
    SLT = '(allowedList_lt (some %d) (some %s) (some %s) (some %s) none)' % (_zi, _tf(_sa), _tf(_sr), _tf(_e))
    print('region', REGION, 'cases', sorted(SSET), flush=True)
elif '--s12' in ARGV0:
    assert not LABS, '--s12 excludes --labels'
    LABS = 'S12'
    SSET = set(c for c in range(48) if (c // 2) % 2 == 0 and c % 2 == 0)
    SLEAN, SLT = 'S12', 'S12_lt'
elif LABS == 'S24':
    SSET = set(c for c in range(48) if (c // 2) % 2 == 0)
    SLEAN, SLT = 'S24', 'S24_lt'
elif LABS:
    SSET = set(int(x) for x in LABS.split(','))
    assert all(0 <= c < 48 for c in SSET), SSET
    SLEAN = '[%s]' % ', '.join(str(c) for c in sorted(SSET))
    SLT = '(by decide)'
else:
    SSET = set(range(48))
    SLEAN, SLT = None, None

HUGEH = False
GEN = False
S12M = False

assert clpre.get('in20Slot') is not None and clpre['inputs'].get('sc') == 8, 'not the clPreT json'
d = json.loads(STRIP) if STRIP.startswith('{') else json.load(open(STRIP))
CHART = d['chart']
assert CHART in ('S1', 'CL'), ('chart', CHART)
assert CHART == 'S1' or SCAN, 'texts are written for chart S1 only'
tb = json.loads(TUBE) if TUBE.startswith('{') else json.load(open(TUBE))
assert tb['line'] == LINE and tb['sub'] == [SUBI, SUBK]
assert tb['chart'] == CHART and tb['scale'] == '2^80', ('TB row chart', tb['chart'], 'record chart', CHART)
pcR = [int(x) for x in d['pc']]
QC = [int(x) for x in tb['qc']]
HQ = [int(x) for x in tb['hq']]
SCI, LCI = pcR[0] + QC[0], pcR[1] + QC[1]
TMOD = tb['module']
TTHM = tb['theorem']
TK = TTHM.rsplit('.', 1)[1].split('_')[1]
TIMP = TMOD
TMOD = TTHM.rsplit('.', 1)[0]
pc = [0, 0]
hrec = [SC, SC]
MONS = [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2)]
P = ([[(MONS[m][0], MONS[m][1], int(tb['tubes'][j]['a'][m][0])) for m in range(6)] for j in range(6)] +
     [[(MONS[m][0], MONS[m][1], int(tb['tubes'][j]['a'][m][1])) for m in range(6)] for j in range(6)])
rR = [int(tb['tubes'][j]['e']) for j in range(6)]
rI = [int(tb['tubes'][j]['e']) for j in range(6)]
HUGE = False
KJ, KI = LINE // 50, LINE % 50
CMOD = ('TM2GK.ProdB.regS_%s_trim200_v2_k%d' if TRIMMED else 'TM2GK.ProdB.regS_%s_final_v1_k%d') % (CHART, KJ)
CREC = '%s.Ck %d' % (CMOD, KI)
assert tb['cert'] == '(%s)' % CREC, (tb['cert'], CREC)


def idiv(a, b):
    return a // b


def pcoef(mons, i, k):
    return sum(c for (a, b, c) in mons if a == i and b == k)


def tshift2(mons, r, o):
    c0 = pcoef(mons, 0, 0)
    l0, l1 = pcoef(mons, 1, 0), pcoef(mons, 0, 1)
    q00, q01, q11 = pcoef(mons, 2, 0), pcoef(mons, 1, 1), pcoef(mons, 0, 2)
    c = c0 + idiv(l0 * o[0] + l1 * o[1], SC) + idiv(q00 * o[0] * o[0] + q01 * o[0] * o[1] + q11 * o[1] * o[1], SC * SC)
    L0 = l0 + idiv(2 * q00 * o[0] + q01 * o[1], SC)
    L1 = l1 + idiv(q01 * o[0] + 2 * q11 * o[1], SC)
    e = r + 2 + (idiv(abs(hrec[0]), SC) + 1) + (idiv(abs(hrec[1]), SC) + 1)
    return (c, [L0, L1], {(0, 0): q00, (0, 1): q01, (1, 1): q11}, e)


def ceval2(tree, env, X):
    t = tree[0]
    k = X.k
    if t == 'var':
        return env[tree[1]]
    if t == 'cst':
        if len(tree) == 3:
            return (T.tconst(int(tree[1]), k), T.tconst(int(tree[2]), k))
        return (T.tconst(int(tree[1]) * SC, k), T.tconst(0, k))
    if t == 'neg':
        a = ceval2(tree[1], env, X)
        return (T.tneg(a[0]), T.tneg(a[1]))
    if t == 'conj':
        a = ceval2(tree[1], env, X)
        return (a[0], T.tneg(a[1]))
    a = ceval2(tree[1], env, X)
    b = ceval2(tree[2], env, X)
    if t == 'add':
        return (T.tadd(a[0], b[0]), T.tadd(a[1], b[1]))
    if t == 'sub':
        return (T.tsub(a[0], b[0]), T.tsub(a[1], b[1]))
    if t == 'mul':
        return T.cmul(a, b, X)
    raise ValueError(t)


def stage1_exact(o, hb, scales, stop=None):
    k = 2
    X = T.Ctx(k, hb)
    env = {}
    for t in range(k):
        env[t] = ((pc[t] + o[t], [SC if s_ == t else 0 for s_ in range(k)], {p: 0 for p in T.pairs(k)}, 0), T.tconst(0, k))
    for j in range(6):
        env[2 + j] = (tshift2(P[j], rR[j], o), tshift2(P[6 + j], rI[j], o))

    def cst(re, im, e):
        return ((re, [0] * k, {p: 0 for p in T.pairs(k)}, e), (im, [0] * k, {p: 0 for p in T.pairs(k)}, e))
    zt = cst(0, 0, 0)
    rest = {0: cst(SCI, 0, 0), 1: cst(HQ[0], 0, 0), 2: cst(LCI, 0, 0), 3: cst(HQ[1], 0, 0),
            13: cst(scales[0], 0, 0), 14: cst(scales[1], 0, 0), 15: cst(scales[2], 0, 0)}
    for i_ in range(8, 24):
        env[i_] = rest.get(i_ - 8, zt)
    env0 = dict(env)
    for st in clpre['steps']:
        s_ = st['slot']
        if st['kind'] == 'ce':
            env[s_] = ceval2(st['x'], env, X)
        else:
            z = env[st['x']]
            Rr, Ri = rcen(z)
            r, rho = crecip2(z, Rr, Ri, X)
            if r is None:
                if '--dbg' in ARGV0:
                    print('    clPre rcp fail slot', s_, flush=True)
                return None
            env[s_] = r
    env2 = dict(env0)
    for i_ in range(8):
        env2[i_] = env[clpre['clSlot'][i_]]
    env2[20] = env[clpre['in20Slot']]
    for i_ in range(24, prog['N0'] if prog.get('N0', 24) > 24 else 24):
        env2[i_] = zt
    for st in prog['steps']:
        s_ = st['slot']
        if st['kind'] == 'ce':
            env2[s_] = ceval2(st['x'], env2, X)
        else:
            z = env2[st['x']]
            Rr, Ri = rcen(z)
            r, rho = crecip2(z, Rr, Ri, X)
            if r is None:
                if '--dbg' in ARGV0:
                    print('    root program rcp fail slot', s_, st.get('name'), flush=True)
                return None
            env2[s_] = r
        if stop and st.get('name') == stop:
            return env2, s_
    return env2


def getd(lst, i):
    return lst[i] if i < len(lst) else 0


def setl(lst, i, v):
    out = list(lst)
    if i < len(out):
        out[i] = v
    return out


def halfL(b, dm):
    c, h = getd(b[0], dm), getd(b[1], dm)
    return (setl(b[0], dm, c - h + h // 2), setl(b[1], dm, h // 2))


def halfR(b, dm):
    c, h = getd(b[0], dm), getd(b[1], dm)
    return (setl(b[0], dm, c + h // 2), setl(b[1], dm, h - h // 2))


def leaves(tr, b):
    if tr is None:
        return [b]
    dm, l, r = tr
    return leaves(l, halfL(b, dm)) + leaves(r, halfR(b, dm))


def tr_text(tr):
    if tr is None:
        return 'Tr.lf'
    dm, l, r = tr
    return '(Tr.nd %d %s %s)' % (dm, tr_text(l), tr_text(r))


class _Budget(Exception):
    pass


BUDGET_HIT = [0]


def adaptive(b, ok, dims, dmax, budget=None):
    fails = []
    cnt = [0]

    def rec(bx, depth, rot):
        cnt[0] += 1
        if budget is not None and cnt[0] > budget:
            raise _Budget()
        if ok(bx):
            return None
        if depth >= dmax:
            fails.append(bx)
            return None
        dm = dims[rot % len(dims)]
        return (dm, rec(halfL(bx, dm), depth + 1, rot + 1), rec(halfR(bx, dm), depth + 1, rot + 1))
    try:
        tr = rec(b, 0, 0)
    except _Budget:
        BUDGET_HIT[0] += 1
        return None, [b]
    return tr, fails


def _tvars(t, acc):
    if isinstance(t, list) and t:
        if t[0] == 'var':
            acc.add(t[1])
        else:
            for u in t[1:]:
                _tvars(u, acc)
    return acc


_TV = {}


def run3P(steps, env, X):
    npz = 0
    for st in steps:
        s_ = st['slot']
        if st['kind'] == 'ce':
            key = id(st)
            if key not in _TV:
                _TV[key] = _tvars(st['x'], set())
            if any(env.get(v) is None for v in _TV[key]):
                env[s_] = None
                npz += 1
                continue
            env[s_] = M.ceval(st['x'], env, X)
        else:
            a = env.get(st['x'])
            if a is None:
                env[s_] = None
                npz += 1
                continue
            if st['kind'] == 'rcp':
                r, rho = (M.crecip2 if M.RCP2 else M.crecip)(a, X)
            else:
                r = M.csqrtT(a, X)
            env[s_] = r
            if r is None:
                npz += 1
    return env, npz


def fmOKP(env, f, h):
    return any(all(env.get(a // 4) is not None and M.atomOK(env, a, h) for a in cl) for cl in f)


def _lit_tm(a, kx):
    c, l, Q, e = a
    l2 = [l[i] if i < len(l) else 0 for i in range(kx)]
    Q2 = {p: (Q.get(p, 0) if (p[0] < 2 and p[1] < 2) else 0) for p in T.pairs(kx)}
    return (c, l2, Q2, e)


def lit_ball(L, h1, kx):
    if '--tmlit' in ARGV0:
        return (_lit_tm(L[0], kx), _lit_tm(L[1], kx))
    return (M.reshape(M.tball(L[0], h1), kx), M.reshape(M.tball(L[1], h1), kx))


def k1_pass(lits, h1, b2):
    hb = [getd(b2[1], t) for t in range(3)]
    X = M.Ctx(3, hb)
    env = {s_: M.tcst(0, 0, 3) for s_ in range(94)}
    for s_ in OUTS:
        env[s_] = lit_ball(lits[s_], h1, 3)
    env[8] = ((getd(b2[0], 2), [0, 0, SC], {p: 0 for p in T.pairs(3)}, 0), T.tconst(0, 3))
    env[9] = ((-HALF, [0, 0, 0], {p: 0 for p in T.pairs(3)}, 1), (OMGN, [0, 0, 0], {p: 0 for p in T.pairs(3)}, 1))
    env[10] = ((-HALF, [0, 0, 0], {p: 0 for p in T.pairs(3)}, 1), (-OMGN, [0, 0, 0], {p: 0 for p in T.pairs(3)}, 1))
    if '--poison' in ARGV0:
        env, npz = run3P(k1['steps'], env, X)
        if '--dbg' in ARGV0:
            print('    K1 tail poisoned slots', npz, flush=True)
            for c in range(16, NC):
                cs = k1['cases'][c]
                bad = [kk for kk in ('ZIm', 'N', 'q_den', 'q_iden', 'tst', 'q_M0', 'q_sig6', 'q_den3', 'q_iden3', 'W', 'Wm1')
                       if kk in cs and env.get(cs[kk]) is None]
                def _cv(kk):
                    z = env.get(cs.get(kk, -1))
                    if z is None:
                        return 'None'
                    cr, ci = z[0][0] / SC, z[1][0] / SC
                    dv = (M.tdev(z[0], hb) + M.tdev(z[1], hb)) / SC
                    return '%.3g%+.3gi~%.2g' % (cr, ci, dv)
                print('     case %d poisoned %s | ZIm %s den %s tst %s sig6 %s' % (c, bad[:3], _cv('ZIm'), _cv('q_den'),
                      _cv('tst'), _cv('q_sig6')), flush=True)
        return [fmOKP(env, FSK[c], hb) for c in range(NC)]
    env, bad = M.run3(k1['steps'], env, X)
    if bad is not None:
        if '--dbg' in ARGV0:
            nm = {v: k_ for k_, v in k1['names'].items()} if isinstance(k1.get('names'), dict) else {}
            print('    K1 tail bad at', bad, nm.get(bad if isinstance(bad, int) else -1, ''), flush=True)
        return [False] * NC
    return [M.fmOK(env, FSK[c], hb) for c in range(NC)]


def k1h5_pass_s(lits, h1, b2):
    hb = [getd(b2[1], t) for t in range(3)]
    X = M.Ctx(3, hb)
    env = {s_: M.tcst(0, 0, 3) for s_ in range(94)}
    for s_ in OUTS:
        env[s_] = lit_ball(lits[s_], h1, 3)
    env[8] = ((getd(b2[0], 2), [0, 0, SC], {p: 0 for p in T.pairs(3)}, 0), T.tconst(0, 3))
    env[9] = ((-HALF, [0, 0, 0], {p: 0 for p in T.pairs(3)}, 1), (OMGN, [0, 0, 0], {p: 0 for p in T.pairs(3)}, 1))
    env[10] = ((-HALF, [0, 0, 0], {p: 0 for p in T.pairs(3)}, 1), (-OMGN, [0, 0, 0], {p: 0 for p in T.pairs(3)}, 1))
    env, npz = run3P(k1h5j['steps'], env, X)
    if npz:
        if '--dbg' in ARGV0:
            print('    K1H5 s [%.6g, %.6g]: poisoned %d' % ((getd(b2[0], 2) - hb[2]) / SC, (getd(b2[0], 2) + hb[2]) / SC, npz), flush=True)
        return False
    oks = [(c not in SSET) or fmOKP(env, k1h5j['fs'][c], hb) for c in range(len(k1h5j['fs']))]
    if '--dbg' in ARGV0 and not all(oks):
        print('    K1H5 s [%.6g, %.6g]: formulas %d/%d, failing %s' % ((getd(b2[0], 2) - hb[2]) / SC, (getd(b2[0], 2) + hb[2]) / SC,
              sum(oks), len(oks), [c for c in range(len(oks)) if not oks[c]]), flush=True)
    return all(oks)


def tz_pass(lits, h1, b2):
    hb = [getd(b2[1], t) for t in range(3)]
    X = M.Ctx(3, hb)
    env = {s_: M.tcst(0, 0, 3) for s_ in range(94)}
    for s_ in OUTS:
        env[s_] = lit_ball(lits[s_], h1, 3)
    env[8] = ((getd(b2[0], 2), [0, 0, SC], {p: 0 for p in T.pairs(3)}, 0), T.tconst(0, 3))
    env[9] = ((-HALF, [0, 0, 0], {p: 0 for p in T.pairs(3)}, 1), (OMGN, [0, 0, 0], {p: 0 for p in T.pairs(3)}, 1))
    env[10] = ((-HALF, [0, 0, 0], {p: 0 for p in T.pairs(3)}, 1), (-OMGN, [0, 0, 0], {p: 0 for p in T.pairs(3)}, 1))
    env, npz = run3P(tzj['steps'], env, X)
    return all(fmOKP(env, tzj['atoms'][c], hb) for c in range(16))


def q_ok(lits, h1, b3, fs):
    hb = [getd(b3[1], t) for t in range(4)]
    X = M.Ctx(4, hb)
    env = {s_: M.tcst(0, 0, 4) for s_ in range(94)}
    for s_ in OUTS:
        env[s_] = lit_ball(lits[s_], h1, 4)
    env[8] = ((getd(b3[0], 2), [0, 0, SC, 0], {p: 0 for p in T.pairs(4)}, 0), T.tconst(0, 4))
    env[9] = ((-HALF, [0, 0, 0, 0], {p: 0 for p in T.pairs(4)}, 1), (OMGN, [0, 0, 0, 0], {p: 0 for p in T.pairs(4)}, 1))
    env[10] = ((-HALF, [0, 0, 0, 0], {p: 0 for p in T.pairs(4)}, 1), (-OMGN, [0, 0, 0, 0], {p: 0 for p in T.pairs(4)}, 1))
    env[12] = ((getd(b3[0], 3), [0, 0, 0, SC], {p: 0 for p in T.pairs(4)}, 0), T.tconst(0, 4))
    env, npz = run3P(qt['steps'], env, X)
    return all(fmOKP(env, f, hb) for f in fs)


def masks(route):
    src_ = qth if SPLIT else qt
    fT = [[[]] if (route[c] or c not in SSET) else src_['fsT'][c] for c in range(NC)]
    fU = [[[]] if (route[c] or c not in SSET) else src_['fsU'][c] for c in range(NC)]
    return fT, fU


SPLIT = '--split' in ARGV0
if SPLIT:
    assert LABS, '--split needs --labels'
    qth = json.load(open(TABLES + ('second_test_split_older.json' if OLDER else 'second_test_split.json')))
    NA, N2, NB1, N3 = int(qth['splitA']), int(qth['n2']), int(qth['splitB1']), int(qth['n3'])
    STEPSA, STEPSB = qth['steps'][:NA], qth['steps'][NA:]
    STEPSB1 = STEPSB[:NB1]
    assert STEPSB[0]['slot'] == N2, (STEPSB[0]['slot'], N2)
    assert N2 + NB1 == N3 and STEPSB[NB1]['slot'] == N3, (N2, NB1, N3)
    for c_ in range(48):
        assert qth['fsT'][c_][:4] == qth['fsT0'][c_], c_
        assert all(a_ // 4 < N3 for cl_ in qth['fsT0'][c_] for a_ in cl_), c_
    _rd = set()
    for st_ in STEPSB:
        if st_['kind'] == 'ce':
            _tvars(st_['x'], _rd)
        else:
            _rd.add(st_['x'])
    for f_ in qth['fsT'] + qth['fsU']:
        for cl_ in f_:
            for a_ in cl_:
                _rd.add(a_ // 4)
    MID = sorted(x for x in _rd if 94 <= x < N2)
    print('split (QT4h2): part A %d steps, part B %d steps from %d (B1 %d), mid slots %d' % (len(STEPSA), len(STEPSB), N2, NB1,
          len(MID)), flush=True)


def tm3_ext(a, kx):
    c, l, Q, e = a
    l2 = [l[i] if i < 3 else 0 for i in range(kx)]
    Q2 = {p: (Q.get(p, 0) if (p[0] < 3 and p[1] < 3) else 0) for p in T.pairs(kx)}
    return (c, l2, Q2, e)


def partA(lits, h1, b2):
    hb = [getd(b2[1], t) for t in range(3)]
    X = M.Ctx(3, hb)
    env = {s_: M.tcst(0, 0, 3) for s_ in range(94)}
    for s_ in OUTS:
        env[s_] = lit_ball(lits[s_], h1, 3)
    env[8] = ((getd(b2[0], 2), [0, 0, SC], {p: 0 for p in T.pairs(3)}, 0), T.tconst(0, 3))
    env[9] = ((-HALF, [0, 0, 0], {p: 0 for p in T.pairs(3)}, 1), (OMGN, [0, 0, 0], {p: 0 for p in T.pairs(3)}, 1))
    env[10] = ((-HALF, [0, 0, 0], {p: 0 for p in T.pairs(3)}, 1), (-OMGN, [0, 0, 0], {p: 0 for p in T.pairs(3)}, 1))
    env, npz = run3P(STEPSA, env, X)
    if '--dbg' in ARGV0:
        _miss = [m for m in MID if env.get(m) is None]
        print('    partA: poisoned steps %d, mid slots missing %d of %d, first missing %s' % (npz, len(_miss), len(MID), _miss[:8]),
              flush=True)
    mids = []
    for m in MID:
        z = env.get(m)
        if z is None:
            continue
        mids.append((m, ((z[0][0], z[0][1], z[0][2], z[0][3] + MARGIN), (z[1][0], z[1][1], z[1][2], z[1][3] + MARGIN))))
    return mids


_RDS = {}


def _reads_of(steps, fs):
    key = (id(steps), id(fs))
    if key not in _RDS:
        rd = set()
        for st_ in steps:
            if st_['kind'] == 'ce':
                _tvars(st_['x'], rd)
            else:
                rd.add(st_['x'])
        for f_ in fs:
            for cl_ in f_:
                for a_ in cl_:
                    rd.add(a_ // 4)
        _RDS[key] = set(x for x in rd if 94 <= x < N2)
    return _RDS[key]


def eb_tail(c):
    if c not in EBT:
        import os as _os
        p_ = _os.path.join(EBDIR, (('tail8t_T_i%d.json' if 'ebq8t' in EBDIR else 'tail8m_T_i%d.json' if 'ebq8m' in EBDIR else 'tail8_T_i%d.json') % c) if EBV8 else ('tail6_ctL%dp.json' % c))
        EBT[c] = json.load(open(p_)) if _os.path.exists(p_) else None
    return EBT[c]


def eb_consts8(lits, s_c):
    key = (id(lits), s_c)
    if key not in EBC8:
        import mpmath as _mp
        import ebq8_consts_v1 as _E8
        _dps = _mp.mp.dps
        st1 = {}
        for s_ in (0, 2, 3, 4, 5, 6, 7, 25, 26, 29, 33, 35, 50, 51, 52, 54, 86, 87, 91, 92):
            L = lits[s_]
            st1[s_] = _mp.mpc(_mp.mpf(L[0][0]) / SC, _mp.mpf(L[1][0]) / SC)
        st1[8] = _mp.mpc(_mp.mpf(s_c) / SC)
        cs8, info8 = _E8.consts(st1)
        _mp.mp.dps = _dps
        EBC8[key] = (cs8, info8)
        if '--dbg' in ARGV0 and len(EBC8) <= 4:
            print('    EB8 consts at s %.6f: log2 det5 %.2f, log2 P_den %.2f, scales %s' % (
                s_c / SC, info8['log2_det5'], info8['log2_Pden'],
                [(sl, c_[0].bit_length() - 81) for sl, c_ in cs8 if sl in (16, 17, 19, 20, 18, 15)]), flush=True)
    return EBC8[key]


def eb_part_ok(lits, h1, b3, k):
    tl = eb_tail(k)
    if tl is None:
        return False, None
    EBSTAT['parts'] += 1
    hb = [getd(b3[1], t) for t in range(4)]
    X = M.Ctx(4, hb)
    z4 = {p: 0 for p in T.pairs(4)}
    env = {s_: M.tcst(0, 0, 4) for s_ in range(int(tl['n0']))}
    for s_ in OUTS + EBX:
        env[s_] = lit_ball(lits[s_], h1, 4)
    env[8] = ((getd(b3[0], 2), [0, 0, SC, 0], dict(z4), 0), T.tconst(0, 4))
    env[9] = ((-HALF, [0, 0, 0, 0], dict(z4), 1), (OMGN, [0, 0, 0, 0], dict(z4), 1))
    env[10] = ((-HALF, [0, 0, 0, 0], dict(z4), 1), (-OMGN, [0, 0, 0, 0], dict(z4), 1))
    env[12] = ((getd(b3[0], 3), [0, 0, 0, SC], dict(z4), 0), T.tconst(0, 4))
    env[13] = M.tcst(int(EBTMAX[0] * SC) if EBTMAX else Tn, 0, 4)
    cs8, _info = eb_consts8(lits, getd(b3[0], 2))
    for sl, c_ in cs8:
        env[sl] = M.tcst(c_[0], c_[1], 4)
    env, npz = run3P(tl['steps'], env, X)
    fs_ = tl['fsE']
    assert len(fs_) == 2, 'v8 fsE = [F1, F2]'
    f1 = fmOKP(env, fs_[0], hb)
    f2 = fmOKP(env, fs_[1], hb)
    return f1 and f2, (f1, f2, env, hb, tl, npz)


def eb_case_ok(lits, h1, b3, c):
    EBSTAT['tried'] += 1
    if EBV8:
        ok = True
        for k in (2 * c, 2 * c + 1):
            okk, det = eb_part_ok(lits, h1, b3, k)
            if okk:
                EBSTAT['partok'] += 1
                continue
            ok = False
            if det is None:
                break
            f1, f2, env, hb, tl, npz = det
            if not f1:
                EBSTAT['f1fail'] += 1
            if not f2:
                EBSTAT['f2fail'] += 1
            if EBFD and EBFDN[0] < 3000:
                EBFDN[0] += 1
                rg_ = tl['regs']

                def _rv(nm):
                    z = env.get(rg_.get(nm)) if rg_.get(nm) is not None else None
                    if z is None:
                        return None
                    return [z[0][0] / SC, z[1][0] / SC, (M.tdev(z[0], hb) + M.tdev(z[1], hb)) / SC]
                uc_, vc_, uh_, vh_ = getd(b3[0], 0), getd(b3[0], 1), getd(b3[1], 0), getd(b3[1], 1)
                sc_, tc_, sh_, th_ = getd(b3[0], 2), getd(b3[0], 3), getd(b3[1], 2), getd(b3[1], 3)

                def _x0(u_):
                    return (pcR[0] + QC[0] + u_ * HQ[0] / SC) / SC

                def _x1(v_):
                    return (pcR[1] + QC[1] + v_ * HQ[1] / SC) / SC
                with open(EBFD, 'a') as fh_:
                    fh_.write(json.dumps({'chart': CHART, 'line': LINE, 'record': CREC, 'root': d.get('root'),
                                          'pc': [str(x) for x in pcR], 'h': d.get('h'), 'cell': [SUBI, SUBK],
                                          'qc': [str(x) for x in QC], 'hq': [str(x) for x in HQ],
                                          'uv_box': [[(uc_ - uh_) / SC, (uc_ + uh_) / SC], [(vc_ - vh_) / SC, (vc_ + vh_) / SC]],
                                          'chart_box': [[_x0(uc_ - uh_), _x0(uc_ + uh_)], [_x1(vc_ - vh_), _x1(vc_ + vh_)]],
                                          'sK': [(sc_ - sh_) / SC, (sc_ + sh_) / SC], 't': [(tc_ - th_) / SC, (tc_ + th_) / SC],
                                          'label': c, 'part': k, 'eps3': 1 if k % 2 == 0 else -1, 'F1': f1, 'F2': f2,
                                          'QZ': _rv('QZ'), 'QU': _rv('QU'), 'EBn': _rv('EB'), 'G': _rv('G')}) + '\n')
            if '--dbg' in ARGV0 and EBSTAT['dbg'] < 8:
                EBSTAT['dbg'] += 1
                rg = tl['regs']

                def _cv(nm):
                    z = env.get(rg.get(nm)) if rg.get(nm) is not None else None
                    if z is None:
                        return 'None'
                    return '%.4g%+.4gi~%.2g' % (z[0][0] / SC, z[1][0] / SC, (M.tdev(z[0], hb) + M.tdev(z[1], hb)) / SC)
                print('    EB8 dbg label %d part %d s [%.5g, %.5g] t [%.5g, %.5g]: F1 %s F2 %s poisoned %d | QU %s QZ %s EBn %s G %s '
                      'det5sq %s Pdensq %s' % (c, k, (getd(b3[0], 2) - hb[2]) / SC, (getd(b3[0], 2) + hb[2]) / SC,
                                               (getd(b3[0], 3) - hb[3]) / SC, (getd(b3[0], 3) + hb[3]) / SC, f1, f2, npz,
                                               _cv('QU'), _cv('QZ'), _cv('EB'), _cv('G'), _cv('det5sq'), _cv('Pdensq')), flush=True)
            break
        if ok:
            EBSTAT['passed'] += 1
        return ok
    tl = eb_tail(c)
    if tl is None:
        return False
    hb = [getd(b3[1], t) for t in range(4)]
    X = M.Ctx(4, hb)
    z4 = {p: 0 for p in T.pairs(4)}
    env = {s_: M.tcst(0, 0, 4) for s_ in range(int(tl['n0']))}
    for s_ in OUTS + EBX:
        env[s_] = lit_ball(lits[s_], h1, 4)
    env[8] = ((getd(b3[0], 2), [0, 0, SC, 0], dict(z4), 0), T.tconst(0, 4))
    env[9] = ((-HALF, [0, 0, 0, 0], dict(z4), 1), (OMGN, [0, 0, 0, 0], dict(z4), 1))
    env[10] = ((-HALF, [0, 0, 0, 0], dict(z4), 1), (-OMGN, [0, 0, 0, 0], dict(z4), 1))
    env[12] = ((getd(b3[0], 3), [0, 0, 0, SC], dict(z4), 0), T.tconst(0, 4))
    env[13] = M.tcst(int(EBTMAX[0] * SC) if EBTMAX else Tn, 0, 4)
    for s_ in (16, 17, 18):
        env[s_] = M.tcst(SC, 0, 4)
    for s_ in range(94, 119):
        env[s_] = M.tcst(0, 0, 4)
    env, npz = run3P(tl['steps'], env, X)
    fs_ = tl['fsE']
    f1s = [fmOKP(env, fs_[k], hb) for k in range(0, len(fs_), 2)]
    f2s = [fmOKP(env, fs_[k + 1], hb) for k in range(0, len(fs_), 2)]
    ok = len(fs_) % 2 == 0 and all(f1s) and all(f2s)
    if not all(f1s):
        EBSTAT['f1fail'] += 1
    if not all(f2s):
        EBSTAT['f2fail'] += 1
    if ok:
        EBSTAT['passed'] += 1
    return ok


def q_ok_split(lits, h1, mids, b3, fs, steps=None):
    _have = set(m for m, _ in mids)
    if not _reads_of(STEPSB if steps is None else steps, fs) <= _have:
        return False
    hb = [getd(b3[1], t) for t in range(4)]
    X = M.Ctx(4, hb)
    env = {s_: M.tcst(0, 0, 4) for s_ in range(N2)}
    for s_ in OUTS:
        env[s_] = lit_ball(lits[s_], h1, 4)
    for m, L in mids:
        env[m] = (tm3_ext(L[0], 4), tm3_ext(L[1], 4))
    env[8] = ((getd(b3[0], 2), [0, 0, SC, 0], {p: 0 for p in T.pairs(4)}, 0), T.tconst(0, 4))
    env[9] = ((-HALF, [0, 0, 0, 0], {p: 0 for p in T.pairs(4)}, 1), (OMGN, [0, 0, 0, 0], {p: 0 for p in T.pairs(4)}, 1))
    env[10] = ((-HALF, [0, 0, 0, 0], {p: 0 for p in T.pairs(4)}, 1), (-OMGN, [0, 0, 0, 0], {p: 0 for p in T.pairs(4)}, 1))
    env[12] = ((getd(b3[0], 3), [0, 0, 0, SC], {p: 0 for p in T.pairs(4)}, 0), T.tconst(0, 4))
    env, npz = run3P(STEPSB if steps is None else steps, env, X)
    if not EBDIR or not EB_ON[0]:
        return all(fmOKP(env, f, hb) for f in fs)
    for c_, f in enumerate(fs):
        if fmOKP(env, f, hb):
            continue
        if not eb_case_ok(lits, h1, b3, c_):
            return False
    return True


import os as _twos
import ctypes as _twct
import time as _twtime
TW = False
TWT = False
TWCHK = bool(_twos.environ.get('TW_CHECK'))
TWREG = int(_twos.environ.get('TW_REG', '0') or 0)
TWSTATS = bool(_twos.environ.get('TW_STATS'))
TWST = {'k1': 0, 'pA': 0, 'tz': 0, 'tree': 0, 'k1_s': 0.0, 'pA_s': 0.0, 'tz_s': 0.0, 'tree_s': 0.0, 'chk_s': 0.0, 'reg': 0,
        'regk1': 0, 'regpA': 0, 'regq': 0, 'fallback': 0}
_TWLIB = _twos.environ.get('TW_LIB', HERE + 'twin.so')
_TWWHY = 'on'
if _twos.environ.get('TW_OFF'):
    _TWWHY = 'TW_OFF'
elif K1H5 or EBDIR or ('--dbg' in ARGV0) or ('--tmlit' not in ARGV0) or ('--poison' not in ARGV0):
    _TWWHY = 'mode'
elif not _twos.path.exists(_TWLIB):
    _TWWHY = 'nolib ' + _TWLIB
else:
    def _tw_tok(t, out):
        op = t[0]
        if op == 'var':
            out.append('v%d' % int(t[1]))
        elif op == 'cst':
            out.append(('c%d' % int(t[1])) if len(t) == 2 else ('k%d,%d' % (int(t[1]), int(t[2]))))
        elif op == 'icst':
            out.append('i')
        elif op == 'neg' or op == 'conj':
            out.append('n' if op == 'neg' else 'j')
            _tw_tok(t[1], out)
        elif op in ('add', 'sub', 'mul'):
            out.append(op[0])
            _tw_tok(t[1], out)
            _tw_tok(t[2], out)
        else:
            raise ValueError(op)

    def _tw_prog(steps):
        out = [str(len(steps))]
        for st in steps:
            if st['kind'] == 'ce':
                tk = []
                _tw_tok(st['x'], tk)
                out.append('C %d %s' % (int(st['slot']), ' '.join(tk)))
            else:
                out.append('%s %d %d' % ('R' if st['kind'] == 'rcp' else 'S', int(st['slot']), int(st['x'])))
        return '\n'.join(out)

    def _tw_fset(fs):
        out = [str(len(fs))]
        for f in fs:
            p = [str(len(f))]
            for cl in f:
                p.append(str(len(cl)))
                p += [str(int(a)) for a in cl]
            out.append(' '.join(p))
        return '\n'.join(out)

    def _tw_rd(steps):
        rd = set()
        for st in steps:
            if st['kind'] == 'ce':
                _tvars(st['x'], rd)
            else:
                rd.add(st['x'])
        return rd
    try:
        _sp = ['HALF %d' % HALF, 'OMGN %d' % OMGN, 'MARGIN %d' % MARGIN, 'OUTS %d %s' % (len(OUTS), ' '.join(str(x) for x in OUTS))]
        _sp += ['PK1 ' + _tw_prog(k1['steps']), 'FK1 ' + _tw_fset([FSK[c] for c in range(NC)])]
        if TZ:
            _sp += ['PTZ ' + _tw_prog(tzj['steps']), 'FTZ ' + _tw_fset([tzj['atoms'][c] for c in range(16)])]
        _twt_ok = False
        if SPLIT:
            _atoms = set(a // 4 for f in qth['fsT'] + qth['fsU'] + qth['fsT0'] for cl in f for a in cl)
            _rB = sorted(x for x in _tw_rd(STEPSB) if 94 <= x < N2)
            _rB1 = sorted(x for x in _tw_rd(STEPSB1) if 94 <= x < N2)
            _twt_ok = (not any(94 <= x < N2 for x in _atoms)) and len(MID) <= 1024 and len(_rB) <= 1024 and len(OUTS) <= 64
            _sp += ['N2 %d' % N2, 'NB1 %d' % NB1, 'MID %d %s' % (len(MID), ' '.join(str(x) for x in MID)),
                    'RDB %d %s' % (len(_rB), ' '.join(str(x) for x in _rB)), 'RDB1 %d %s' % (len(_rB1), ' '.join(str(x) for x in _rB1)),
                    'PA ' + _tw_prog(STEPSA), 'PB ' + _tw_prog(STEPSB),
                    'FT ' + _tw_fset([qth['fsT'][c] for c in range(NC)]), 'FU ' + _tw_fset([qth['fsU'][c] for c in range(NC)]),
                    'FT0 ' + _tw_fset([qth['fsT0'][c] for c in range(NC)])]
        _TW = _twct.CDLL(_TWLIB)
        _TW.tw_init.argtypes = [_twct.c_char_p]
        _TW.tw_init.restype = _twct.c_int
        _TW.tw_set_lits.argtypes = [_twct.c_char_p]
        _TW.tw_set_lits.restype = _twct.c_int
        _TW.tw_k1.argtypes = [_twct.c_char_p, _twct.c_char_p]
        _TW.tw_k1.restype = _twct.c_int
        _TW.tw_tz.argtypes = [_twct.c_char_p]
        _TW.tw_tz.restype = _twct.c_int
        _TW.tw_partA.argtypes = [_twct.c_char_p, _twct.c_char_p, _twct.c_long]
        _TW.tw_partA.restype = _twct.c_long
        _TW.tw_tree.argtypes = [_twct.c_int, _twct.c_char_p, _twct.c_char_p, _twct.c_int, _twct.c_char_p, _twct.c_long,
                                _twct.POINTER(_twct.c_long)]
        _TW.tw_tree.restype = _twct.c_long
        _TW.tw_dump.argtypes = [_twct.c_int, _twct.c_char_p, _twct.c_long]
        _TW.tw_dump.restype = _twct.c_long
        _TW.tw_qok.argtypes = [_twct.c_int, _twct.c_char_p, _twct.c_char_p]
        _TW.tw_qok.restype = _twct.c_int
        if hasattr(_TW, 'tw_set_fast'):
            _TW.tw_set_fast.argtypes = [_twct.c_int]
            _TW.tw_set_fast.restype = None
            _TW.tw_set_fast(0 if _twos.environ.get('TW_NOFAST') else 1)
        if hasattr(_TW, 'tw_stats'):
            _TW.tw_stats.argtypes = [_twct.c_char_p, _twct.c_long]
            _TW.tw_stats.restype = _twct.c_long
        if hasattr(_TW, 'tw_set_lazy'):
            _TW.tw_set_lazy.argtypes = [_twct.c_int]
            _TW.tw_set_lazy.restype = None
            _TW.tw_set_lazy(0 if _twos.environ.get('TW_EAGER') else 1)
        if hasattr(_TW, 'tw_set_diag') and _twos.environ.get('TW_DIAG'):
            _TW.tw_set_diag.argtypes = [_twct.c_int]
            _TW.tw_set_diag.restype = None
            _TW.tw_set_diag(1)
        if _TW.tw_init('\n'.join(_sp).encode()) != 0:
            raise RuntimeError('tw_init')
        _TWB = _twct.create_string_buffer(1 << 24)
        TW = True
        TWT = SPLIT and _twt_ok
        if not TWT:
            _TWWHY = 'on (trees in Python)'
    except Exception as _twe:
        TW = False
        _TWWHY = 'init failed %r' % (_twe,)


def _tw_box(b, k):
    return (' '.join(str(getd(b[0], t)) for t in range(k)) + ' ' + ' '.join(str(getd(b[1], t)) for t in range(k))).encode()


def _tw_set_lits(lits):
    p = []
    for s_ in OUTS:
        for part in (0, 1):
            c_, l_, Q_, e_ = lits[s_][part]
            p += [c_, l_[0] if len(l_) > 0 else 0, l_[1] if len(l_) > 1 else 0, Q_.get((0, 0), 0), Q_.get((0, 1), 0), Q_.get((1, 1), 0), e_]
    if _TW.tw_set_lits(' '.join(str(int(x)) for x in p).encode()) != 0:
        raise RuntimeError('tw_set_lits')


def _tw_tmlist(a, k):
    c_, l_, Q_, e_ = a
    return [c_] + [l_[t] if t < len(l_) else 0 for t in range(k)] + [Q_.get(p, 0) for p in T.pairs(k)] + [e_]


def _tw_regcmp(tag, envp, k):
    n = _TW.tw_dump(k, _TWB, len(_TWB))
    if n < 0:
        raise SystemExit('TW_REG %s: dump buffer too small' % tag)
    cd = {}
    for ln in _twct.string_at(_TWB, n).decode().split('\n'):
        if ln.strip():
            v = [int(x) for x in ln.split()]
            cd[v[0]] = v[1:]
    pd = {}
    for s_, z_ in envp.items():
        if z_ is not None:
            pd[s_] = _tw_tmlist(z_[0], k) + _tw_tmlist(z_[1], k)
    if cd != pd:
        ks = sorted(set(cd) | set(pd))
        bad = [s_ for s_ in ks if cd.get(s_) != pd.get(s_)]
        raise SystemExit('TW_REG MISMATCH %s: %d slots differ, first %s: C %s PY %s' % (tag, len(bad), bad[0], cd.get(bad[0]), pd.get(bad[0])))
    TWST['reg'] += sum(len(v) for v in pd.values())


def _tw_env_k1(lits, b2):
    hb = [getd(b2[1], t) for t in range(3)]
    X = M.Ctx(3, hb)
    env = {s_: M.tcst(0, 0, 3) for s_ in range(94)}
    for s_ in OUTS:
        env[s_] = lit_ball(lits[s_], hb, 3)
    env[8] = ((getd(b2[0], 2), [0, 0, SC], {p: 0 for p in T.pairs(3)}, 0), T.tconst(0, 3))
    env[9] = ((-HALF, [0, 0, 0], {p: 0 for p in T.pairs(3)}, 1), (OMGN, [0, 0, 0], {p: 0 for p in T.pairs(3)}, 1))
    env[10] = ((-HALF, [0, 0, 0], {p: 0 for p in T.pairs(3)}, 1), (-OMGN, [0, 0, 0], {p: 0 for p in T.pairs(3)}, 1))
    return env, X


def _tw_k1(lits, hb_, b):
    t0 = _twtime.perf_counter()
    if _TW.tw_k1(_tw_box(b, 3), _TWB) < 0:
        raise SystemExit('tw_k1 box parse')
    r = [ch == '1' for ch in _TWB.value.decode()]
    TWST['k1'] += 1
    TWST['k1_s'] += _twtime.perf_counter() - t0
    if TWREG and TWST['regk1'] < TWREG:
        TWST['regk1'] += 1
        env, X = _tw_env_k1(lits, b)
        env, _ = run3P(k1['steps'], env, X)
        _tw_regcmp('k1', env, 3)
    if TWCHK:
        t1 = _twtime.perf_counter()
        rp = k1_pass(lits, hb_, b)
        TWST['chk_s'] += _twtime.perf_counter() - t1
        if rp != r:
            raise SystemExit('TW_CHECK MISMATCH k1 box %s: C %s PY %s' % (b, r, rp))
    return r


def _tw_tz(lits, hb_, b):
    t0 = _twtime.perf_counter()
    r = _TW.tw_tz(_tw_box(b, 3))
    if r < 0:
        raise SystemExit('tw_tz box parse')
    r = bool(r)
    TWST['tz'] += 1
    TWST['tz_s'] += _twtime.perf_counter() - t0
    if TWCHK:
        rp = tz_pass(lits, hb_, b)
        if rp != r:
            raise SystemExit('TW_CHECK MISMATCH tz box %s: C %s PY %s' % (b, r, rp))
    return r


def _tw_tm3(w):
    return (w[0], [w[1], w[2], w[3]], {(0, 0): w[4], (0, 1): w[5], (0, 2): w[6], (1, 1): w[7], (1, 2): w[8], (2, 2): w[9]}, w[10])


def _tw_partA(lits, hb_, b):
    t0 = _twtime.perf_counter()
    n = _TW.tw_partA(_tw_box(b, 3), _TWB, len(_TWB))
    if n < 0:
        raise SystemExit('tw_partA buffer / parse')
    mids = []
    for ln in _twct.string_at(_TWB, n).decode().split('\n'):
        if ln.strip():
            v = [int(x) for x in ln.split()]
            mids.append((v[0], (_tw_tm3(v[1:12]), _tw_tm3(v[12:23]))))
    TWST['pA'] += 1
    TWST['pA_s'] += _twtime.perf_counter() - t0
    if TWREG and TWST['regpA'] < TWREG:
        TWST['regpA'] += 1
        env, X = _tw_env_k1(lits, b)
        env, _ = run3P(STEPSA, env, X)
        _tw_regcmp('partA', env, 3)
    if TWCHK:
        t1 = _twtime.perf_counter()
        mp = partA(lits, hb_, b)
        TWST['chk_s'] += _twtime.perf_counter() - t1
        if [(m, (_tw_tmlist(L[0], 3), _tw_tmlist(L[1], 3))) for m, L in mp] != [(m, (_tw_tmlist(L[0], 3), _tw_tmlist(L[1], 3))) for m, L in mids]:
            raise SystemExit('TW_CHECK MISMATCH partA box %s' % (b,))
    return mids


def _tw_tree(which, b, rt, dmax, lits=None, hb_=None, mids=None, fT=None, fU=None, fT0=None):
    t0 = _twtime.perf_counter()
    mask = ''.join('1' if (rt[c] or c not in SSET) else '0' for c in range(NC)).encode()
    nf = _twct.c_long(0)
    n = _TW.tw_tree(which, _tw_box(b, 4), mask, dmax, _TWB, len(_TWB), _twct.byref(nf))
    if n < 0:
        TWST['fallback'] += 1
        return None
    code = _twct.string_at(_TWB, n).decode()
    pos = [0]
    fails = []
    fast = {}

    def rec(bx):
        ch = code[pos[0]]
        if ch == 'N':
            dm = int(code[pos[0] + 1])
            pos[0] += 2
            l_ = rec(halfL(bx, dm))
            r_ = rec(halfR(bx, dm))
            return (dm, l_, r_)
        pos[0] += 1
        if ch == 'X':
            fails.append(bx)
        elif which == 0:
            fast[tuple(map(tuple, bx))] = (ch == 'F')
        return None
    tr = rec(b)
    if pos[0] != len(code) or len(fails) != nf.value:
        raise SystemExit('tw_tree decode mismatch')
    TWST['tree'] += 1
    TWST['tree_s'] += _twtime.perf_counter() - t0
    if TWREG and TWST['regq'] < TWREG and mids is not None:
        TWST['regq'] += 1
        _r = _TW.tw_qok(1, _tw_box(b, 4), mask)
        hb = [getd(b[1], t) for t in range(4)]
        X = M.Ctx(4, hb)
        env = {s_: M.tcst(0, 0, 4) for s_ in range(N2)}
        for s_ in OUTS:
            env[s_] = lit_ball(lits[s_], hb_, 4)
        for m, L in mids:
            env[m] = (tm3_ext(L[0], 4), tm3_ext(L[1], 4))
        env[8] = ((getd(b[0], 2), [0, 0, SC, 0], {p: 0 for p in T.pairs(4)}, 0), T.tconst(0, 4))
        env[9] = ((-HALF, [0, 0, 0, 0], {p: 0 for p in T.pairs(4)}, 1), (OMGN, [0, 0, 0, 0], {p: 0 for p in T.pairs(4)}, 1))
        env[10] = ((-HALF, [0, 0, 0, 0], {p: 0 for p in T.pairs(4)}, 1), (-OMGN, [0, 0, 0, 0], {p: 0 for p in T.pairs(4)}, 1))
        env[12] = ((getd(b[0], 3), [0, 0, 0, SC], {p: 0 for p in T.pairs(4)}, 0), T.tconst(0, 4))
        if _reads_of(STEPSB, fU) <= set(m for m, _ in mids):
            env, _ = run3P(STEPSB, env, X)
            _tw_regcmp('qB', env, 4)
    if TWCHK:
        t1 = _twtime.perf_counter()
        FC0 = dict(FASTC)
        if which == 0:
            def qf(by):
                if q_ok_split(lits, hb_, mids, by, fT0, STEPSB1):
                    FASTC[tuple(map(tuple, by))] = True
                    return True
                ok_ = q_ok_split(lits, hb_, mids, by, fT)
                if ok_:
                    FASTC[tuple(map(tuple, by))] = False
                return ok_
        else:
            def qf(by):
                return q_ok_split(lits, hb_, mids, by, fU)
        trp, fp = adaptive(b, qf, [3], dmax, None)
        fastp = {k_: v_ for k_, v_ in FASTC.items() if k_ not in FC0 or FC0[k_] != v_}
        FASTC.clear()
        FASTC.update(FC0)
        TWST['chk_s'] += _twtime.perf_counter() - t1
        if trp != tr or fp != fails or fastp != fast:
            raise SystemExit('TW_CHECK MISMATCH tree which %d box %s: trees equal %s fails %d/%d fast %d/%d' % (
                which, b, trp == tr, len(fp), len(fails), len(fastp), len(fast)))
    FASTC.update(fast)
    return tr, fails


def _tw_stats():
    if TWSTATS:
        _cs = ''
        if TW and hasattr(_TW, 'tw_stats'):
            _cb = _twct.create_string_buffer(4096)
            _TW.tw_stats(_cb, 4096)
            _cs = ' | C ' + _cb.value.decode()
        sys.stderr.write('TWSTATS %s %s%s\n' % (_TWWHY, json.dumps({k_: (round(v_, 3) if isinstance(v_, float) else v_) for k_, v_ in TWST.items()}), _cs))


import atexit as _twatexit
_twatexit.register(_tw_stats)


cs = int(round((SLO + SHI) / 2 * SC))
sr = int(math.ceil((SHI - SLO) / 2 * SC)) + 1
_SCSR = [a_.split('=', 1)[1] for a_ in ARGV0 if a_.startswith('--scsr=')]
if _SCSR:
    cs, sr = [int(x) for x in _SCSR[0].split(',')]
    assert sr > 0 and cs - sr >= 0 and cs + sr <= SC + 2 ** 40, ('--scsr outside [0, SC + 2^40]', cs, sr)
    print('slab override sc %d sr %d (s in [%.9f, %.9f])' % (cs, sr, (cs - sr) / SC, (cs + sr) / SC), flush=True)
SBOX = [a_ for a_ in ARGV0 if a_.startswith('--sbox=')]
assert SBOX, 'this program needs --sbox=cu,cv,hu,hv'
CU, CV, HU, HV = [int(x) for x in SBOX[0].split('=', 1)[1].split(',')]
assert HU > 0 and HV > 0 and abs(CU) + HU <= SC and abs(CV) + HV <= SC, 'sub-box outside the cell'
B0 = ([CU, CV, cs, 0], [HU, HV, sr, 0])
for a_ in sys.argv:
    pass
SUBBOX = [a_ for a_ in ARGV0 if a_.startswith('--subbox=')]
if SUBBOX:
    Fs, Is = SUBBOX[0].split('=')[1].split(',')
    Fs, Is = int(Fs), int(Is)

    def _uni(levels, dims):
        if levels == 0:
            return None
        dm = dims[levels % len(dims)]
        sub = _uni(levels - 1, dims)
        return (dm, sub, sub)
    B0 = leaves(_uni(2 * Fs, [0, 1]), B0)[Is]
smin = (cs - sr) / SC
if K1H5:
    smin = max(smin, 1e-3)
Tval = 1.25 * (1 + smin * smin) ** 2 / smin ** 3
_TOV = [float(a_.split('=', 1)[1]) for a_ in ARGV0 if a_.startswith('--T=')]
if _TOV:
    Tval = _TOV[0]
    print('T override', Tval, flush=True)
Tn = int(math.ceil(Tval * SC))
Un = -((-(SC * SC)) // Tn)
e0 = stage1_exact([0, 0], [hrec[0] // 8, hrec[1] // 8], [SC, SC, SC], stop=('den_s' if HUGEH else 'den'))
if e0 is None:
    raise SystemExit('scale pass fails')
z = e0[0][e0[1]]
parts = g['split_e'](int(round(math.log2(math.hypot(z[0][0], z[1][0]) / SC))))
scales = [2 ** (80 - e) for e in parts]
t1 = None
for lev in range(F1):
    pass


def uniform(levels, dims):
    if levels == 0:
        return None
    dm = dims[levels % len(dims)]
    sub = uniform(levels - 1, dims)
    return (dm, sub, sub)


t1 = uniform(2 * F1, [0, 1]) if F1 > 0 else None
T1J = [a_.split('=', 1)[1] for a_ in ARGV0 if a_.startswith('--t1json=')]
if T1J:
    def _tr_of(x):
        if x is None:
            return None
        return (int(x[0]), _tr_of(x[1]), _tr_of(x[2]))
    t1 = _tr_of(json.load(open(T1J[0])))
    print('stage-1 tree from', T1J[0], flush=True)
L1 = leaves(t1, B0)
print('record %s line %d root %s chart %s sigma %d slab [%.5f, %.5f] scales %s Tn/SC %.3f stage-1 leaves %d'
      % ('trimmed' if TRIMMED else 'final', LINE, d.get('root'), d.get('chart'), SIGMA, SLO, SHI, parts, Tn / SC, len(L1)), flush=True)
LITS, T2, BT, BU, T3, T4, RT = [], [], [], [], [], [], []
MIDS = {}
MIDL = []
FASTC = {}
FASTSPLIT = int(([a_.split('=', 1)[1] for a_ in ARGV0 if a_.startswith('--fastsplit=')] or ['0'])[0])
FSSTAT = [0, 0]


def _fs_build(b_, k_, lits_, hb_, mids_, fT0_):
    if q_ok_split(lits_, hb_, mids_, b_, fT0_, STEPSB1):
        return True, None, [b_]
    if k_ <= 0:
        return False, None, []
    okL, tL, fL = _fs_build(halfL(b_, 3), k_ - 1, lits_, hb_, mids_, fT0_)
    if not okL:
        return False, None, []
    okR, tR, fR = _fs_build(halfR(b_, 3), k_ - 1, lits_, hb_, mids_, fT0_)
    if not okR:
        return False, None, []
    return True, (3, tL, tR), fL + fR


def _fs_tree(tr_, b_, depth_, lits_, hb_, mids_, fT0_):
    if tr_ is None:
        key_ = tuple(map(tuple, b_))
        if FASTC.get(key_) is False and depth_ < DMQ:
            k_ = min(FASTSPLIT, DMQ - depth_)
            okL, tL, fL = _fs_build(halfL(b_, 3), k_ - 1, lits_, hb_, mids_, fT0_)
            if okL:
                okR, tR, fR = _fs_build(halfR(b_, 3), k_ - 1, lits_, hb_, mids_, fT0_)
                if okR:
                    del FASTC[key_]
                    for f_ in fL + fR:
                        FASTC[tuple(map(tuple, f_))] = True
                    FSSTAT[0] += 1
                    FSSTAT[1] += len(fL) + len(fR)
                    return (3, tL, tR)
        return None
    dm_, l_, r_ = tr_
    return (dm_, _fs_tree(l_, halfL(b_, dm_), depth_ + 1, lits_, hb_, mids_, fT0_),
            _fs_tree(r_, halfR(b_, dm_), depth_ + 1, lits_, hb_, mids_, fT0_))
nfail = 0
stats = {'om_leaves': 0, 't_leaves': 0, 'u_leaves': 0}
for i, b1 in enumerate(L1):
    o = [getd(b1[0], 0) - pc[0], getd(b1[0], 1) - pc[1]]
    hb = [getd(b1[1], 0), getd(b1[1], 1)]
    env = stage1_exact(o, hb, scales)
    if env is None:
        print('  stage-1 leaf %d FAILS' % i)
        nfail += 1
        LITS.append(None)
        T2.append(None)
        BT.append([])
        BU.append([])
        T3.append([])
        T4.append([])
        RT.append([])
        MIDL.append([])
        continue
    lits = {s_: ((env[s_][0][0], env[s_][0][1], env[s_][0][2], env[s_][0][3] + MARGIN),
                 (env[s_][1][0], env[s_][1][1], env[s_][1][2], env[s_][1][3] + MARGIN)) for s_ in (OUTS + EBX)}
    LITS.append(lits)
    if TW:
        _tw_set_lits(lits)
    RES2 = {}

    def s_ok(bx):
        if K1H5:
            okz = k1h5_pass_s(lits, hb, bx)
            if okz:
                RES2[tuple(map(tuple, bx))] = ([True] * NC, None, None, None, None)
            return okz
        if TZ:
            okz = (_tw_tz(lits, hb, bx) if TW else tz_pass(lits, hb, bx))
            if okz:
                RES2[tuple(map(tuple, bx))] = ([True] * NC, None, None, None, None)
            return okz
        rt = (_tw_k1(lits, hb, bx) if TW else k1_pass(lits, hb, bx))
        rt = [rt[c] or (c not in SSET) for c in range(NC)]
        if PROBE:
            rt = [rt[c] or (c in BADP) for c in range(NC)]
        if all(rt):
            RES2[tuple(map(tuple, bx))] = (rt, None, None, None, None)
            return True
        QMAX = [int(a_.split('=')[1]) for a_ in ARGV0 if a_.startswith('--qmax=')]
        if QMAX and NC - sum(rt) > QMAX[0] and getd(bx[1], 2) * (2 ** DMS) > getd(b1[1], 2) + 2 ** DMS:
            print('    s-leaf c %d h %d: K1 %d/48 -> split s (qmax) fail %s' % (getd(bx[0], 2), getd(bx[1], 2), sum(rt),
                  [c for c in range(NC) if not rt[c]]), flush=True)
            return False
        if '--k1first' in ARGV0 and getd(bx[1], 2) * (2 ** DMS) > getd(b1[1], 2) + 2 ** DMS:
            print('    s-leaf c %d h %d: K1 %d/48 -> split s (k1first) fail %s' % (getd(bx[0], 2), getd(bx[1], 2), sum(rt),
                  [c for c in range(NC) if not rt[c]]), flush=True)
            return False
        fT, fU = masks(rt)
        bT = (setl(bx[0], 3, Tn // 2), setl(bx[1], 3, Tn - Tn // 2))
        bU = (setl(bx[0], 3, Un // 2), setl(bx[1], 3, Un - Un // 2))
        if SPLIT:
            mids = (_tw_partA(lits, hb, bx) if TW else partA(lits, hb, bx))
            MIDS[tuple(map(tuple, bx))] = mids
            fT0 = [[[]] if (rt[c] or c not in SSET) else qth['fsT0'][c] for c in range(NC)]

            def qf(by, fs_, mids=mids, fT0=fT0):
                if fs_ is fT and q_ok_split(lits, hb, mids, by, fT0, STEPSB1):
                    FASTC[tuple(map(tuple, by))] = True
                    return True
                ok_ = q_ok_split(lits, hb, mids, by, fs_)
                if fs_ is fT and ok_:
                    FASTC[tuple(map(tuple, by))] = False
                return ok_
            tdims = [3]
        else:
            qf = lambda by, fs_: q_ok(lits, hb, by, fs_)
            tdims = [3, 3, 3, 2]
        _QB = [int(a_.split('=')[1]) for a_ in ARGV0 if a_.startswith('--qbudget=')]
        _QB = _QB[0] if _QB else None
        EB_ON[0] = True
        _twr = _tw_tree(0, bT, rt, DMQ, lits, hb, mids, fT, fU, fT0) if (TWT and _QB is None) else None
        t3, f3 = _twr if _twr is not None else adaptive(bT, lambda by: qf(by, fT), tdims, DMQ, _QB)
        EB_ON[0] = False
        if FASTSPLIT > 0 and SPLIT and not f3:
            t3 = _fs_tree(t3, bT, 0, lits, hb, mids, fT0)
        if f3:
            _bh = BUDGET_HIT[0]
            print('    s-leaf c %d h %d: K1 %d/48, t-tree FAIL %d (e.g. t in [%.4g, %.4g])%s Q cases %s' % (
                getd(bx[0], 2), getd(bx[1], 2), sum(rt), len(f3), (getd(f3[0][0], 3) - getd(f3[0][1], 3)) / SC,
                (getd(f3[0][0], 3) + getd(f3[0][1], 3)) / SC, ' [qbudget exceeded: whole range counted as one failure]'
                if _bh else '', [c for c in range(NC) if not rt[c]]), flush=True)
            BUDGET_HIT[0] = 0
            if PROBE and not (getd(bx[1], 2) * (2 ** DMS) > getd(b1[1], 2) + 2 ** DMS):
                BADP.update(c for c in range(NC) if not rt[c])
                RES2[tuple(map(tuple, bx))] = ([True] * NC, None, None, None, None)
                return True
            return False
        _twr = _tw_tree(1, bU, rt, DMQ, lits, hb, mids, fT, fU, fT0) if (TWT and _QB is None) else None
        t4, f4 = _twr if _twr is not None else adaptive(bU, lambda by: qf(by, fU), tdims, DMQ, _QB)
        if f4:
            print('    s-leaf c %d h %d: K1 %d/48, t-tree ok %d leaves, u-tree FAIL %d%s' % (
                getd(bx[0], 2), getd(bx[1], 2), sum(rt), len(leaves(t3, bT)), len(f4),
                (' Q cases %s' % [c for c in range(NC) if not rt[c]]) if PROBE else ''), flush=True)
            if PROBE and not (getd(bx[1], 2) * (2 ** DMS) > getd(b1[1], 2) + 2 ** DMS):
                BADP.update(c for c in range(NC) if not rt[c])
                RES2[tuple(map(tuple, bx))] = ([True] * NC, None, None, None, None)
                return True
            return False
        print('    s-leaf c %d h %d: K1 %d/48, t-leaves %d, u-leaves %d' % (
            getd(bx[0], 2), getd(bx[1], 2), sum(rt), len(leaves(t3, bT)), len(leaves(t4, bU))), flush=True)
        RES2[tuple(map(tuple, bx))] = (rt, bT, bU, t3, t4)
        return True
    t2, f2 = adaptive(b1, s_ok, [2], DMS)
    if f2:
        print('  stage-1 leaf %d: %d s-leaves not closed by K1 / Q at depth %d' % (i, len(f2), DMS))
        nfail += len(f2)
    T2.append(t2)
    L2 = leaves(t2, b1)
    stats['om_leaves'] += len(L2)
    bts, bus, t3s, t4s, rts, mds = [], [], [], [], [], []
    for j, b2 in enumerate(L2):
        key = tuple(map(tuple, b2))
        rt, bT, bU, t3, t4 = RES2.get(key, ([False] * NC, None, None, None, None))
        mds.append(MIDS.get(key, []))
        if bT is None:
            bT = (setl(b2[0], 3, Tn // 2), setl(b2[1], 3, Tn - Tn // 2))
            bU = (setl(b2[0], 3, Un // 2), setl(b2[1], 3, Un - Un // 2))
        stats['t_leaves'] += len(leaves(t3, bT))
        stats['u_leaves'] += len(leaves(t4, bU))
        bts.append(bT)
        bus.append(bU)
        t3s.append(t3)
        t4s.append(t4)
        rts.append(rt)
    BT.append(bts)
    BU.append(bus)
    T3.append(t3s)
    T4.append(t4s)
    RT.append(rts)
    MIDL.append(mds)
    nq = sum(1 for rt in rts for c in range(NC) if not rt[c])
    print('  stage-1 leaf %d: s-leaves %d, Q-route (s-leaf, case) pairs %d, t-leaves %d, u-leaves %d' % (
        i, len(L2), nq, sum(len(leaves(t, b)) for t, b in zip(t3s, bts)), sum(len(leaves(t, b)) for t, b in zip(t4s, bus))),
        flush=True)
NFAST = 0
if SPLIT:
    for i_ in range(len(L1)):
        if LITS[i_] is None:
            continue
        for j_ in range(len(BT[i_])):
            for lb_ in leaves(T3[i_][j_], BT[i_][j_]):
                NFAST += 1 if FASTC.get(tuple(map(tuple, lb_)), False) else 0
NNOQ = sum(1 for rl in RT for rt in rl if rt and all(rt))
print('EB t-leaf fallback (%s): tried %d passed %d (F1 fails %d, F2 fails %d; parts run %d, parts ok %d)' % ('v8' if EBV8 else 'v6', EBSTAT['tried'], EBSTAT['passed'], EBSTAT['f1fail'], EBSTAT['f2fail'], EBSTAT['parts'], EBSTAT['partok'])) if EBDIR else None
print('TOTAL stage-1 %d, omega s-leaves %d (no-Q %d), Q t-leaves %d (fast %d), u-leaves %d, failures %d'
      % (len(L1), stats['om_leaves'], NNOQ, stats['t_leaves'], NFAST, stats['u_leaves'], nfail))
if FASTSPLIT > 0:
    print('FASTSPLIT %d: slow leaves split %d -> fast leaves %d' % (FASTSPLIT, FSSTAT[0], FSSTAT[1]))
if PROBE:
    print('PROBE BAD %s stage1-fails %d' % (sorted(BADP), nfail), flush=True)
    if nfail:
        sys.exit(3)
    if BADP:
        sys.exit(2)
if SCAN:
    sys.exit(2 if nfail else 0)
if nfail and not FORCE:
    sys.exit(2)
if HUGEH:
    assert SPLIT, '--hugeH Lean emission targets JK2Red.K1H2.restBoxKillAll_K1crossLGP2SH2_PGH (needs --split)'
    assert '.' in ATQ, '--hugeH: pass the full instance name, e.g. JK2Red.R5htHV1.atqR5htHV1'


OLDER_NAMES = [
    ('import MPC1.H3.Gen2SH3V1\n', 'import MinkACoreK1Gen2SH2V1\n'),
    ('import MPC1.H3.LabelPartK1H3V1\n', 'import E1Leaf.LabelPartK1V1\n'),
    ('`MPC1.H3.restBoxKillAll_K1crossLGP_gen2SH3`', '`MinkA.CoreK1.R5.restBoxKillAll_K1crossLGP_gen2SH2`'),
    ('split QT4h3 rescaled-W tail + fast path', 'split QT4h2 + fast path'),
    ('  MPC1.H3.restBoxKillAll_K1crossLGP_gen2SH3_labE1 ', '  MinkA.CoreK1.R5.restBoxKillAll_K1crossLGP_gen2SH2_labE1 '),
    ('  MPC1.H3.restBoxKillAll_K1crossLGP_gen2SH3 ', '  restBoxKillAll_K1crossLGP_gen2SH2 '),
    ('E1Leaf.QT4h3.qTail4h3', 'E1Leaf.QT4h2.qTail4h2'),
    ('MPC1.H3.fsT0RSH3', 'fsT0RSH2'),
    ('MPC1.H3.fsTRSH3', 'fsTRSH2'),
    ('MPC1.H3.fsURSH3', 'fsURSH2'),
    ('MPC1.H3.noQ', 'noQ'),
]


def _ncdefs(txt):
    if OLDER:
        for a_, b_ in OLDER_NAMES:
            txt = txt.replace(a_, b_)
        assert 'H3' not in txt.split('namespace ', 1)[1], 'a newer name survived'
    txt = '\n'.join(('noncomputable ' + l) if l.startswith('def ') else l for l in txt.split('\n'))
    if PARTNER:
        assert CHART == 'S1', '--partner: chart S1 only'
        txt = txt.replace('import MPC1.S1ConsTSV1\n', 'import MPC1.S1ConsTSNV1\n')
        txt = txt.replace('MPC1.S1PreT.', 'MPC1.S1PreTN.')
        txt = txt.replace('MPC1.S1ConsT.hS1_S1TS ', 'MPC1.S1ConsTN.hS1_S1TSN ')
        txt = txt.replace('MPC1.S1ConsT.S1SetTS ', 'MPC1.S1ConsTN.S1SetTSN ')
        txt = txt.replace('`MPC1.S1ConsT.hS1_S1TS`', '`MPC1.S1ConsTN.hS1_S1TSN` (PARTNER side, sigma B)')
        assert 'MPC1.S1ConsT.' not in txt and 'MPC1.S1PreT.' not in txt, 'a record-side name survived the partner rename'
    return txt

def li(x):
    return '(%d)' % x if x < 0 else str(x)


COMPACT = '--compact' in ARGV0
PACKALL2 = '--packall2' in ARGV0
PACKALL = '--packall' in ARGV0 or PACKALL2
PACKMID = '--packmid' in ARGV0 or PACKALL
PKNS = 'MPC1.Pack2' if PACKALL else 'MPC1.Pack'


def tm_text(a):
    c, l, Q, e = a
    if COMPACT:
        return '(tmLc 2 %s [%s, %s] [%s, %s, %s] %s)' % (li(c), li(l[0]), li(l[1]), li(Q[(0, 0)]), li(Q[(0, 1)]), li(Q[(1, 1)]), li(e))
    return ('(⟨%s, fun t => if t = 0 then %s else if t = 1 then %s else 0, fun s t => if s = 0 ∧ t = 0 then %s else '
            'if s = 0 ∧ t = 1 then %s else if s = 1 ∧ t = 1 then %s else 0, %s⟩ : TM)'
            % (li(c), li(l[0]), li(l[1]), li(Q[(0, 0)]), li(Q[(0, 1)]), li(Q[(1, 1)]), li(e)))


def box_text(b):
    return '([%s], [%s])' % (', '.join(li(x) for x in b[0]), ', '.join(li(x) for x in b[1]))


def poly_text(mons):
    return '[' + ', '.join('(%d, %d, %s)' % (a, b, li(c)) for (a, b, c) in mons) + ']'


def ite(vals, var, default='0'):
    s = default
    for k_ in range(len(vals) - 1, -1, -1):
        s = 'if %s = %d then %s else %s' % (var, k_, vals[k_], s)
    return s


SIG = 'true' if SIGMA else 'false'
HG = 'true' if HUGE else 'false'
HEADS = dict(l_.rstrip('\n').split('\t', 1) for l_ in open(HERE + 'stored_head.txt') if '\t' in l_)
Lsrc = []
A = Lsrc.append
assert SPLIT and LABS, 'this program targets restBoxKillAll_K1crossLGP_gen2SH2: needs --split and --labels / --region'
assert not SUBBOX, 'this program: use --sbox, not --subbox'
A('import MPC1.S1ConsTSV1')
A('import %s' % CMOD)
A('import %s' % TIMP)
A('import MinkACoreK1AtomsQV1')
if COMPACT:
    A('import MinkALitV1')
if PACKMID:
    A('import MPC1.PackV2' if PACKALL else 'import MPC1.PackV1')
A('import MPC1.H3.Gen2SH3V1')
if '--labe1' in ARGV0:
    A('import MPC1.H3.LabelPartK1H3V1')
if TZ:
    A('import E1Leaf.TZConsV1')
if FAR:
    A('import E1Leaf.StripKillV1')
A('')
A('set_option autoImplicit false')
A('set_option maxRecDepth 100000')
if '--profile' in ARGV0:
    A('set_option profiler true')
    A('set_option profiler.threshold 100')
A('')
A(HEADS['first'] % NS)
A(HEADS['tube of a trimmed strip' if TRIMMED else 'tube']
  % (TTHM, SUBI, SUBK, LINE, CREC))
A(HEADS['slab']
  % (d.get('root'), SLO, SHI, PLEAN, parts))
A('`MPC1.H3.restBoxKillAll_K1crossLGP_gen2SH3` (kL = 2; label set SLAB, split QT4h3 rescaled-W tail + fast path, noQ s-leaves).')
A('Stage-1 leaves %d, s-leaves %d, Q-route (s-leaf, case) pairs %d, Q t-leaves %d, u-leaves %d; literal margin %d.'
  % (len(L1), stats['om_leaves'], sum(1 for rl in RT for rt in rl for c in range(NC) if not rt[c]), stats['t_leaves'],
     stats['u_leaves'], MARGIN))
A(HEADS['route'])
A('')
A('namespace %s' % NS)
A('')
A('open HA1.GK HA1.GK.TM2 L8B.F1.Iv MinkALeaf MinkA.CoreK1.R5 RCF2.EC')
A('')
A('/-- the record (tm2gk1 packed constant) -/')
A('noncomputable abbrev cRec : K03HGB.CB.CertB2 := %s' % CREC)
A('')
A('def kS : Int × Int × Int := (%d, %d, %d)' % tuple(scales))
A('def cuS : Int := %d' % CU)
A('def cvS : Int := %d' % CV)
A('def huS : Int := %d' % HU)
A('def hvS : Int := %d' % HV)
A('def scS : Int := %d' % cs)
A('def srS : Int := %d' % sr)
A('def scI : Int := %d' % SCI)
A('def lcI : Int := %d' % LCI)
A('def Tn : Int := %d' % Tn)
A('def Un : Int := %d' % Un)
A('def t1 : Tr := %s' % tr_text(t1))
A('')
A('-- stage-1 literals per stage-1 leaf')
A('set_option maxHeartbeats 0 in')
if PACKALL:
    def _zz2(x):
        return 2 * x if x >= 0 else -2 * x - 1
    _OB, _OW = [], []
    for i in range(len(L1)):
        ds = []
        for s_ in OUTS:
            for part in (0, 1):
                c_, l_, Q_, e_ = LITS[i][s_][part]
                ds += [_zz2(x) for x in (c_, l_[0], l_[1], Q_[(0, 0)], Q_[(0, 1)], Q_[(1, 1)], e_)]
        w = max([z.bit_length() for z in ds] + [1])
        B = 0
        for k_, z in enumerate(ds):
            B |= z << (w * k_)
        _OB.append(B)
        _OW.append(w)
    A('/-- stage-1 literal tables, bignum-PACKED (MPC1.PackV2.outsP2: 14 zigzag digits per slot) -/')
    A('def outsBL : List Nat := [%s]' % ', '.join('0x%x' % B for B in _OB))
    A('def outsWL : List Nat := [%s]' % ', '.join(str(w) for w in _OW))
    A('def outsS : List Nat := [%s]' % ', '.join(str(x) for x in OUTS))
    A('def outsOf (i : Nat) : List (Nat × CTM) := MPC1.Pack2.outsP2 (outsBL.getD i 0) (outsWL.getD i 1) outsS')
else:
    A('def outsL : List (List (Nat × CTM)) := [')
    rows = []
    for i in range(len(L1)):
        lits = LITS[i]
        rows.append('  [' + ',\n   '.join('(%d, (%s,\n     %s))' % (s_, tm_text(lits[s_][0]), tm_text(lits[s_][1])) for s_ in OUTS) + ']')
    A(',\n'.join(rows) + ']')
    A('def outsOf (i : Nat) : List (Nat × CTM) := outsL.getD i []')
A('set_option maxHeartbeats 0 in')
A('def t2L : List Tr := [%s]' % ', '.join(tr_text(t) for t in T2))
A('def t2Of (i : Nat) : Tr := t2L.getD i Tr.lf')
A('set_option maxHeartbeats 0 in')
A('def bTL : List (List BoxL) := [%s]' % ', '.join('[' + ', '.join(box_text(b) for b in bl) + ']' for bl in BT))
A('set_option maxHeartbeats 0 in')
A('def bUL : List (List BoxL) := [%s]' % ', '.join('[' + ', '.join(box_text(b) for b in bl) + ']' for bl in BU))
A('def bTOf (i j : Nat) : BoxL := (bTL.getD i []).getD j ([], [])')
A('def bUOf (i j : Nat) : BoxL := (bUL.getD i []).getD j ([], [])')
A('set_option maxHeartbeats 0 in')
A('def t3L : List (List Tr) := [%s]' % ', '.join('[' + ', '.join(tr_text(t) for t in tl) + ']' for tl in T3))
A('set_option maxHeartbeats 0 in')
A('def t4L : List (List Tr) := [%s]' % ', '.join('[' + ', '.join(tr_text(t) for t in tl) + ']' for tl in T4))
A('def t3Of (i j : Nat) : Tr := (t3L.getD i []).getD j Tr.lf')
A('def t4Of (i j : Nat) : Tr := (t4L.getD i []).getD j Tr.lf')
A('-- route bits per (stage-1 leaf, s-leaf): true = K1-NP, false = QT4 root condition')
A('set_option maxHeartbeats 0 in')
A('def routeL : List (List (List Bool)) := [%s]' % ', '.join('[' + ', '.join('[' + ', '.join('true' if x else 'false' for x in rt) + ']' for rt in rl) + ']' for rl in RT))
A('def routeOf (i j c : Nat) : Bool := ((routeL.getD i []).getD j []).getD c false')
if SPLIT:
    def tm3_text(a):
        c, l, Q, e = a
        if COMPACT:
            return '(tmLc 3 %s [%s, %s, %s] [%s, %s, %s, %s, %s, %s] %s)' % (li(c), li(l[0]), li(l[1]), li(l[2]), li(Q[(0, 0)]),
                li(Q[(0, 1)]), li(Q[(0, 2)]), li(Q[(1, 1)]), li(Q[(1, 2)]), li(Q[(2, 2)]), li(e))
        return ('(⟨%s, fun t => if t = 0 then %s else if t = 1 then %s else if t = 2 then %s else 0, fun s t => '
                'if s = 0 ∧ t = 0 then %s else if s = 0 ∧ t = 1 then %s else if s = 0 ∧ t = 2 then %s else '
                'if s = 1 ∧ t = 1 then %s else if s = 1 ∧ t = 2 then %s else if s = 2 ∧ t = 2 then %s else 0, %s⟩ : TM)'
                % (li(c), li(l[0]), li(l[1]), li(l[2]), li(Q[(0, 0)]), li(Q[(0, 1)]), li(Q[(0, 2)]), li(Q[(1, 1)]),
                   li(Q[(1, 2)]), li(Q[(2, 2)]), li(e)))
    if PACKMID:
        def _zz(x):
            return 2 * x if x >= 0 else -2 * x - 1

        def _tm3d(a):
            c, l, Q, e = a
            return [c, l[0], l[1], l[2], Q[(0, 0)], Q[(0, 1)], Q[(0, 2)], Q[(1, 1)], Q[(1, 2)], Q[(2, 2)], e]
        _BL, _WL, _SL = [], [], []
        for mdl in MIDL:
            bl, wl, sl = [], [], []
            for md in mdl:
                ds = []
                for m, L in md:
                    ds += [_zz(x) for x in _tm3d(L[0])] + [_zz(x) for x in _tm3d(L[1])]
                w = max([z.bit_length() for z in ds] + [1]) if ds else 0
                B = 0
                for k_, z in enumerate(ds):
                    B |= z << (w * k_)
                bl.append(B)
                wl.append(w)
                sl.append([m for m, _ in md])
            _BL.append(bl)
            _WL.append(wl)
            _SL.append(sl)
        _nes = [x for sl in _SL for x in sl if x]
        _same = bool(_nes) and all(x == _nes[0] for x in _nes)
        A('set_option maxHeartbeats 0 in')
        A('/-- QT4h2 part-A mid literal tables, bignum-PACKED (MPC1.PackV1: zigzag digits of width w, 22 per slot; w = 0 = no mids) -/')
        A('def midBL : List (List Nat) := [%s]' % ',\n  '.join('[' + ', '.join('0x%x' % B for B in bl) + ']' for bl in _BL))
        A('def midWL : List (List Nat) := [%s]' % ', '.join('[' + ', '.join(str(w) for w in wl) + ']' for wl in _WL))
        if _same:
            A('def midS : List Nat := [%s]' % ', '.join(str(x) for x in _nes[0]))
            A('def midOf (i j : Nat) : List (Nat × CTM) := ' + PKNS + '.midP ((midBL.getD i []).getD j 0) ((midWL.getD i []).getD j 0) '
              '(if (midWL.getD i []).getD j 0 = 0 then [] else midS)')
        else:
            A('def midSL : List (List (List Nat)) := [%s]' % ', '.join(
                '[' + ', '.join('[' + ', '.join(str(x) for x in s_) + ']' for s_ in sl) + ']' for sl in _SL))
            A('def midOf (i j : Nat) : List (Nat × CTM) := ' + PKNS + '.midP ((midBL.getD i []).getD j 0) ((midWL.getD i []).getD j 0) '
              '((midSL.getD i []).getD j [])')
        print('packmid: tables %d, max width %d, slot list %s' % (sum(len(bl) for bl in _BL), max([w for wl in _WL for w in wl] + [0]),
              'shared' if _same else 'per (i, j)'), flush=True)
    else:
        A('set_option maxHeartbeats 0 in')
        A('/-- QT4h2 part-A mid literals per (stage-1 leaf, s-leaf) -/')
        A('def midL : List (List (List (Nat × CTM))) := [%s]' % ',\n  '.join(
            '[' + ', '.join('[' + ', '.join('(%d, (%s, %s))' % (m, tm3_text(L[0]), tm3_text(L[1])) for m, L in md) + ']'
                            for md in mdl) + ']' for mdl in MIDL))
        A('def midOf (i j : Nat) : List (Nat × CTM) := (midL.getD i []).getD j []')
A('')
A('theorem hch : cRec.chart = K03HGB.CB.ChartB.S1 := by decide +kernel')
A('theorem hscI : scI = cRec.base.pc 0 + %s.qa_%s := by decide +kernel' % (TMOD, TK))
A('theorem hlcI : lcI = cRec.base.pc 1 + %s.qb_%s := by decide +kernel' % (TMOD, TK))
A('')
R0 = '(RCF3.CLConsT.sbox cuS cvS huS hvS scS srS)'
XT = '%s.X%s_%s' % (TMOD, str(tb['nsteps']) if 'nsteps' in tb else '', TK)
B1 = '((leafBoxes t1 ' + R0 + ').getD %d ([], []))'
AT = ATQ
B2T = '((leafBoxes (t2Of i) ((leafBoxes t1 ' + R0 + ').getD i ([], []))).getD j ([], []))'


def b2e(i, j):
    return '((leafBoxes (t2Of %d) %s).getD %d ([], []))' % (i, B1 % i, j)


A('theorem len1 : (leafBoxes t1 %s).length = %d := by decide +kernel' % (R0, len(L1)))
RCLT = '(RCF3.CLConsT.restCLT scI %s.ha_%s lcI %s.hb_%s kS.1 kS.2.1 kS.2.2)' % (TMOD, TK, TMOD, TK)
for i in range(len(L1)):
    A('set_option maxHeartbeats 0 in')
    A('theorem s1_%d : MPC1.S1G.stage1G MPC1.S1PreT.preT MPC1.S1PreT.slotT MPC1.S1PreT.in20Slot (E1Leaf.KRec.recOfTM2 %s) 2 (oOf (kdOfP (E1Leaf.KRec.recOfTM2 %s)) %s) (hbOf %s)'
      % (i, XT, XT, B1 % i, B1 % i))
    A('    %s %s.ps (outsOf %d) = true ∧ E1F3.CLCons.noRestCL (outsOf %d) = true := by'
      % (RCLT, ATQ, i, i))
    A('  decide +kernel')
    A('theorem nr_%d : ∀ sL ∈ outsOf %d, sL.1 ≠ 8 ∧ sL.1 ≠ 9 ∧ sL.1 ≠ 10 ∧ sL.1 ≠ 12 := by decide +kernel' % (i, i))
A('')
A('theorem hok1 : ∀ i < (leafBoxes t1 %s).length,' % R0)
A('    MPC1.S1G.stage1G MPC1.S1PreT.preT MPC1.S1PreT.slotT MPC1.S1PreT.in20Slot (E1Leaf.KRec.recOfTM2 %s) 2 (oOf (kdOfP (E1Leaf.KRec.recOfTM2 %s)) ((leafBoxes t1 %s).getD i ([], [])))' % (XT, XT, R0))
A('      (hbOf ((leafBoxes t1 %s).getD i ([], []))) %s %s.ps (outsOf i) = true ∧' % (R0, RCLT, ATQ))
A('      E1F3.CLCons.noRestCL (outsOf i) = true := by')
A('  intro i hi')
A('  rw [len1] at hi')
A('  interval_cases i')
for i in range(len(L1)):
    A('  · exact s1_%d' % i)
A('')
A('theorem hnoR : ∀ i < (leafBoxes t1 %s).length, ∀ sL ∈ outsOf i, sL.1 ≠ 8 ∧ sL.1 ≠ 9 ∧ sL.1 ≠ 10 ∧ sL.1 ≠ 12 := by' % R0)
A('  intro i hi')
A('  rw [len1] at hi')
A('  interval_cases i')
for i in range(len(L1)):
    A('  · exact nr_%d' % i)
A('')
if TZ:
    SETZ = '(MPC1.S1ConsT.S1SetTS cRec %s.qa_%s %s.ha_%s %s.qb_%s %s.hb_%s cuS cvS huS hvS scS srS Rg)' % (TMOD, TK, TMOD, TK, TMOD, TK, TMOD, TK)
    A('open MinkA.CoreK1')
    A('')
    for i in range(len(L1)):
        L2 = leaves(T2[i], L1[i])
        A('theorem len2_%d : (leafBoxes (t2Of %d) %s).length = %d := by rfl' % (i, i, B1 % i, len(L2)))
        for j in range(len(L2)):
            A('set_option maxHeartbeats 0 in')
            A('theorem tz_%d_%d : stage2PK 2 3 (hbOf %s) (outsOf %d) isRK1 (env2K1K 2 %s) 94 E1Leaf.TZ.tzTail E1Leaf.TZ.tzAtoms 0 = true := by'
              % (i, j, b2e(i, j), i, b2e(i, j)))
            A('  decide +kernel')
            A('theorem s01_%d_%d : sameK 2 %s %s = true := by decide' % (i, j, B1 % i, b2e(i, j)))
    A('')
    A('theorem hokT : ∀ i < (leafBoxes t1 %s).length, ∀ j < (leafBoxes (t2Of i) ((leafBoxes t1 %s).getD i ([], []))).length,' % (R0, R0))
    A('    stage2PK 2 (2 + 1) (hbOf %s) (outsOf i) isRK1 (env2K1K 2 %s) 94 E1Leaf.TZ.tzTail E1Leaf.TZ.tzAtoms 0 = true ∧' % (B2T, B2T))
    A('    sameK 2 ((leafBoxes t1 %s).getD i ([], [])) %s = true := by' % (R0, B2T))
    A('  intro i hi')
    A('  rw [len1] at hi')
    A('  interval_cases i')
    for i in range(len(L1)):
        L2 = leaves(T2[i], L1[i])
        A('  · intro j hj')
        A('    rw [len2_%d] at hj' % i)
        A('    interval_cases j')
        for j in range(len(L2)):
            A('    · exact ⟨tz_%d_%d, s01_%d_%d⟩' % (i, j, i, j))
    A('')
    A('theorem hnoR3 : ∀ i < (leafBoxes t1 %s).length, ∀ sL ∈ outsOf i, sL.1 ≠ 8 ∧ sL.1 ≠ 9 ∧ sL.1 ≠ 10 :=' % R0)
    A('  fun i hi sL hs => ⟨(hnoR i hi sL hs).1, (hnoR i hi sL hs).2.1, (hnoR i hi sL hs).2.2.1⟩')
    A('')
    A(HEADS['near part'])
    A('theorem killNear (Rg : Set RG.GPt) (hRg : ∀ p ∈ Rg, ∃ r : ℝ, 0 < r ∧ p.2.2.2.2 = (r : ℂ)) :')
    A('    RG.RestBoxKillAll {p | p ∈ %s ∧ RCSTRIP.zetaNear1 p} :=' % SETZ)
    A('  E1Leaf.TZ.restBoxKillAll_near_tz 2 %s (leafBoxes t1 %s).length (fun i => (leafBoxes t1 %s).getD i ([], [])) outsOf t2Of'
      % (SETZ, R0, R0))
    A('    (MPC1.S1ConsT.hS1_S1TS %s cRec hch %s %s.qa_%s %s.ha_%s %s.qb_%s %s.hb_%s scI lcI (by decide) (by decide) hscI hlcI'
      % (ATQ, XT, TMOD, TK, TMOD, TK, TMOD, TK, TMOD, TK))
    A('      %s kS.1 kS.2.1 kS.2.2 cuS cvS huS hvS scS srS t1 outsOf Rg hRg hok1) hnoR3 hokT' % TTHM)
    A('')
    A('end %s' % NS)
    A('')
    A('#print axioms %s.killNear' % NS)
    _txt = '\n'.join(Lsrc) + '\n'
    open(OUT, 'w').write(_ncdefs(_txt))
    print('wrote', OUT, 'lines', len(Lsrc))
    raise SystemExit(0)
for i in range(len(L1)):
    L2 = leaves(T2[i], L1[i])
    A('theorem len2_%d : (leafBoxes (t2Of %d) %s).length = %d := by rfl' % (i, i, B1 % i, len(L2)))
    if SPLIT:
        A('theorem lt94_%d : (outsOf %d).all (fun sL => decide (sL.1 < 94)) = true := by decide' % (i, i))
    for j in (range(0) if (PACKALL2 and SPLIT) else range(len(L2))):
        A('set_option maxHeartbeats 0 in')
        A('theorem om_%d_%d : stage2P 3 (hbOf %s) (outsOf %d) isRK1 (env2K1K 2 %s) 94 E1Leaf.K1NPQ2.k1npq2Tail'
          % (i, j, b2e(i, j), i, b2e(i, j)))
        A('    %s 0 = true := by' % (('(fsK1R2S (routeOf %d %d) S24)' if LABS else '(fsK1R2 (routeOf %d %d))') % (i, j)))
        A('  decide +kernel')
        A('theorem s01_%d_%d : sameK 2 %s %s = true := by decide' % (i, j, B1 % i, b2e(i, j)))
        if SPLIT and all(RT[i][j]):
            A('theorem nq_%d_%d : (MPC1.H3.noQ (routeOf %d %d) S24) = true := by decide' % (i, j, i, j))
            continue
        if SPLIT:
            A('set_option maxHeartbeats 0 in')
            A('theorem pA_%d_%d : stage2A (hbOf %s) (outsOf %d) isRK1 (env2K1K 2 %s) 94 E1Leaf.QT4h3.qTail4h3A (midOf %d %d) = true := by'
              % (i, j, b2e(i, j), i, b2e(i, j), i, j))
            A('  decide +kernel')
        A('theorem cT_%d_%d : coverTK 2 %s (bTOf %d %d) 0 Tn = true := by decide' % (i, j, b2e(i, j), i, j))
        A('theorem cU_%d_%d : coverTK 2 %s (bUOf %d %d) 0 Un = true := by decide' % (i, j, b2e(i, j), i, j))
        for tag, TT_, BB_, fs in (('qT', T3, BT, 'fsTR'), ('qU', T4, BU, 'fsUR')):
            tre = TT_[i][j]
            bx = BB_[i][j]
            nl = len(leaves(tre, bx))
            tOf = 't3Of' if tag == 'qT' else 't4Of'
            bOf = 'bTOf' if tag == 'qT' else 'bUOf'
            A('theorem len%s_%d_%d : (leafBoxes (%s %d %d) (%s %d %d)).length = %d := by rfl' % (tag, i, j, tOf, i, j, bOf, i, j, nl))
            for kk in (range(0) if (PACKALL and SPLIT) else range(nl)):
                lb = '((leafBoxes (%s %d %d) (%s %d %d)).getD %d ([], []))' % (tOf, i, j, bOf, i, j, kk)
                A('set_option maxHeartbeats 0 in')
                if SPLIT and tag == 'qT':
                    fast_ = FASTC.get(tuple(map(tuple, leaves(tre, bx)[kk])), False)
                    A('theorem %s_%d_%d_%d : (stage2Bq (hbOf %s) (outsOf %d) (midOf %d %d) isRQ4 (env2Q4K 2 %s) 565 E1Leaf.QT4h3.qTail4h3B1'
                      % (tag, i, j, kk, lb, i, i, j, lb))
                    A('    (MPC1.H3.fsT0RSH3 (routeOf %d %d) S24) = true ∨ stage2Bq (hbOf %s) (outsOf %d) (midOf %d %d) isRQ4 (env2Q4K 2 %s) 565'
                      % (i, j, lb, i, i, j, lb))
                    A('    E1Leaf.QT4h3.qTail4h3B (MPC1.H3.fsTRSH3 (routeOf %d %d) S24) = true) ∧ sameK 3 %s %s = true :=' % (i, j, b2e(i, j), lb))
                    A('  ⟨%s (by decide +kernel), by decide⟩' % ('Or.inl' if fast_ else 'Or.inr'))
                    continue
                elif SPLIT:
                    A('theorem %s_%d_%d_%d : stage2Bq (hbOf %s) (outsOf %d) (midOf %d %d) isRQ4 (env2Q4K 2 %s) 565 E1Leaf.QT4h3.qTail4h3B'
                      % (tag, i, j, kk, lb, i, i, j, lb))
                    A('    (MPC1.H3.%sSH3 (routeOf %d %d) S24) = true ∧ sameK 3 %s %s = true :=' % (fs, i, j, b2e(i, j), lb))
                else:
                    A('theorem %s_%d_%d_%d : stage2P 4 (hbOf %s) (outsOf %d) isRQ4 (env2Q4K 2 %s) 94 E1Leaf.QT4.qTail4'
                      % (tag, i, j, kk, lb, i, lb))
                    A('    (%s (routeOf %d %d)) 0 = true ∧ sameK 2 %s %s = true :=' % (fs, i, j, B1 % i, lb))
                A('  ⟨by decide +kernel, by decide⟩')
            if PACKALL and SPLIT:
                A('set_option maxHeartbeats 0 in')
            A('theorem %sall_%d_%d : ∀ k < (leafBoxes (%s %d %d) (%s %d %d)).length,' % (tag, i, j, tOf, i, j, bOf, i, j))
            if SPLIT and tag == 'qT':
                A('    (stage2Bq (hbOf ((leafBoxes (%s %d %d) (%s %d %d)).getD k ([], []))) (outsOf %d) (midOf %d %d) isRQ4'
                  % (tOf, i, j, bOf, i, j, i, i, j))
                A('      (env2Q4K 2 ((leafBoxes (%s %d %d) (%s %d %d)).getD k ([], []))) 565 E1Leaf.QT4h3.qTail4h3B1 (MPC1.H3.fsT0RSH3 (routeOf %d %d) S24) = true ∨'
                  % (tOf, i, j, bOf, i, j, i, j))
                A('     stage2Bq (hbOf ((leafBoxes (%s %d %d) (%s %d %d)).getD k ([], []))) (outsOf %d) (midOf %d %d) isRQ4'
                  % (tOf, i, j, bOf, i, j, i, i, j))
                A('      (env2Q4K 2 ((leafBoxes (%s %d %d) (%s %d %d)).getD k ([], []))) 565 E1Leaf.QT4h3.qTail4h3B (MPC1.H3.fsTRSH3 (routeOf %d %d) S24) = true) ∧'
                  % (tOf, i, j, bOf, i, j, i, j))
                A('      sameK 3 %s ((leafBoxes (%s %d %d) (%s %d %d)).getD k ([], [])) = true := by' % (b2e(i, j), tOf, i, j, bOf, i, j))
            elif SPLIT:
                A('    stage2Bq (hbOf ((leafBoxes (%s %d %d) (%s %d %d)).getD k ([], []))) (outsOf %d) (midOf %d %d) isRQ4'
                  % (tOf, i, j, bOf, i, j, i, i, j))
                A('      (env2Q4K 2 ((leafBoxes (%s %d %d) (%s %d %d)).getD k ([], []))) 565 E1Leaf.QT4h3.qTail4h3B (MPC1.H3.%sSH3 (routeOf %d %d) S24) = true ∧'
                  % (tOf, i, j, bOf, i, j, fs, i, j))
                A('      sameK 3 %s ((leafBoxes (%s %d %d) (%s %d %d)).getD k ([], [])) = true := by' % (b2e(i, j), tOf, i, j, bOf, i, j))
            else:
                A('    stage2P 4 (hbOf ((leafBoxes (%s %d %d) (%s %d %d)).getD k ([], []))) (outsOf %d) isRQ4'
                  % (tOf, i, j, bOf, i, j, i))
                A('      (env2Q4K 2 ((leafBoxes (%s %d %d) (%s %d %d)).getD k ([], []))) 94 E1Leaf.QT4.qTail4 (%s (routeOf %d %d)) 0 = true ∧'
                  % (tOf, i, j, bOf, i, j, fs, i, j))
                A('      sameK 2 %s ((leafBoxes (%s %d %d) (%s %d %d)).getD k ([], [])) = true := by' % (B1 % i, tOf, i, j, bOf, i, j))
            if PACKALL and SPLIT:
                LBk = '((leafBoxes (%s %d %d) (%s %d %d)).getD k ([], []))' % (tOf, i, j, bOf, i, j)
                if tag == 'qT':
                    chk = ('(stage2Bq (hbOf %s) (outsOf %d) (midOf %d %d) isRQ4 (env2Q4K 2 %s) 565 E1Leaf.QT4h3.qTail4h3B1 (MPC1.H3.fsT0RSH3 (routeOf %d %d) S24) ||'
                           '\n        stage2Bq (hbOf %s) (outsOf %d) (midOf %d %d) isRQ4 (env2Q4K 2 %s) 565 E1Leaf.QT4h3.qTail4h3B (MPC1.H3.fsTRSH3 (routeOf %d %d) S24)) &&'
                           '\n        sameK 3 %s %s' % (LBk, i, i, j, LBk, i, j, LBk, i, i, j, LBk, i, j, b2e(i, j), LBk))
                else:
                    chk = ('stage2Bq (hbOf %s) (outsOf %d) (midOf %d %d) isRQ4 (env2Q4K 2 %s) 565 E1Leaf.QT4h3.qTail4h3B (MPC1.H3.%sSH3 (routeOf %d %d) S24) &&'
                           '\n        sameK 3 %s %s' % (LBk, i, i, j, LBk, fs, i, j, b2e(i, j), LBk))
                A('  have hall : (List.range (leafBoxes (%s %d %d) (%s %d %d)).length).all (fun k =>' % (tOf, i, j, bOf, i, j))
                A('        %s) = true := by' % chk)
                A('    decide +kernel')
                A('  intro k hk')
                A('  have h1 := List.all_eq_true.mp hall k (List.mem_range.mpr hk)')
                A('  simp only [Bool.and_eq_true, Bool.or_eq_true] at h1')
                A('  exact h1')
                continue
            A('  intro k hk')
            A('  rw [len%s_%d_%d] at hk' % (tag, i, j))
            A('  interval_cases k')
            for kk in range(nl):
                A('  · exact %s_%d_%d_%d' % (tag, i, j, kk))
A('')
if PACKALL2 and SPLIT:
    import re as _re

    def _subi(t, n):
        return _re.sub(r"(?<![A-Za-z0-9_.'])i(?![A-Za-z0-9_'])", str(n), t)
    _R0 = 'RCF3.CLConsT.sbox cuS cvS huS hvS scS srS'
    _B1 = '((leafBoxes t1 (%s)).getD i ([], []))' % _R0
    _B2 = '((leafBoxes (t2Of i) %s).getD j ([], []))' % _B1
    _LT = '((leafBoxes (t3Of i j) (bTOf i j)).getD k ([], []))'
    _LU = '((leafBoxes (t4Of i j) (bUOf i j)).getD k ([], []))'
    _K1F = '(fsK1R2S (routeOf i j) S24)' if LABS else '(fsK1R2 (routeOf i j))'
    _BODY = [
        '    stage2P 3',
        '      (hbOf %s) (outsOf i) isRK1' % _B2,
        '      (env2K1K 2 %s) 94 E1Leaf.K1NPQ2.k1npq2Tail' % _B2,
        '      %s 0 = true ∧' % _K1F,
        '    sameK 2 %s %s = true ∧' % (_B1, _B2),
        '    ((MPC1.H3.noQ (routeOf i j) S24) = true ∨ (',
        '    stage2A (hbOf %s) (outsOf i) isRK1 (env2K1K 2 %s) 94 E1Leaf.QT4h3.qTail4h3A (midOf i j) = true ∧' % (_B2, _B2),
        '    (outsOf i).all (fun sL => decide (sL.1 < 94)) = true ∧',
        '    coverTK 2 %s (bTOf i j) 0 Tn = true ∧' % _B2,
        '    coverTK 2 %s (bUOf i j) 0 Un = true ∧' % _B2,
        '    (∀ k < (leafBoxes (t3Of i j) (bTOf i j)).length,',
        '      (stage2Bq (hbOf %s)' % _LT,
        '        (outsOf i) (midOf i j) isRQ4 (env2Q4K 2 %s) 565 E1Leaf.QT4h3.qTail4h3B1' % _LT,
        '        (MPC1.H3.fsT0RSH3 (routeOf i j) S24) = true ∨',
        '       stage2Bq (hbOf %s)' % _LT,
        '        (outsOf i) (midOf i j) isRQ4 (env2Q4K 2 %s) 565 E1Leaf.QT4h3.qTail4h3B' % _LT,
        '        (MPC1.H3.fsTRSH3 (routeOf i j) S24) = true) ∧ sameK 3 %s %s = true) ∧' % (_B2, _LT),
        '    (∀ k < (leafBoxes (t4Of i j) (bUOf i j)).length,',
        '      stage2Bq (hbOf %s)' % _LU,
        '        (outsOf i) (midOf i j) isRQ4 (env2Q4K 2 %s) 565 E1Leaf.QT4h3.qTail4h3B' % _LU,
        '        (MPC1.H3.fsURSH3 (routeOf i j) S24) = true ∧ sameK 3 %s %s = true)))' % (_B2, _LU)]
    _BOOL = [
        '      (stage2P 3 (hbOf %s) (outsOf i) isRK1 (env2K1K 2 %s) 94 E1Leaf.K1NPQ2.k1npq2Tail %s 0 &&' % (_B2, _B2, _K1F),
        '       (sameK 2 %s %s &&' % (_B1, _B2),
        '        (MPC1.H3.noQ (routeOf i j) S24 ||',
        '         (stage2A (hbOf %s) (outsOf i) isRK1 (env2K1K 2 %s) 94 E1Leaf.QT4h3.qTail4h3A (midOf i j) &&' % (_B2, _B2),
        '          ((outsOf i).all (fun sL => decide (sL.1 < 94)) &&',
        '           (coverTK 2 %s (bTOf i j) 0 Tn &&' % _B2,
        '            (coverTK 2 %s (bUOf i j) 0 Un &&' % _B2,
        '             ((List.range (leafBoxes (t3Of i j) (bTOf i j)).length).all (fun k =>',
        '                (stage2Bq (hbOf %s) (outsOf i) (midOf i j) isRQ4 (env2Q4K 2 %s) 565 E1Leaf.QT4h3.qTail4h3B1 (MPC1.H3.fsT0RSH3 (routeOf i j) S24) ||' % (_LT, _LT),
        '                 stage2Bq (hbOf %s) (outsOf i) (midOf i j) isRQ4 (env2Q4K 2 %s) 565 E1Leaf.QT4h3.qTail4h3B (MPC1.H3.fsTRSH3 (routeOf i j) S24)) &&' % (_LT, _LT),
        '                sameK 3 %s %s) &&' % (_B2, _LT),
        '              (List.range (leafBoxes (t4Of i j) (bUOf i j)).length).all (fun k =>',
        '                stage2Bq (hbOf %s) (outsOf i) (midOf i j) isRQ4 (env2Q4K 2 %s) 565 E1Leaf.QT4h3.qTail4h3B (MPC1.H3.fsURSH3 (routeOf i j) S24) &&' % (_LU, _LU),
        '                sameK 3 %s %s)))))))))' % (_B2, _LU)]
    for i in range(len(L1)):
        A('set_option maxHeartbeats 0 in')
        A('theorem hok2i_%d : ∀ j < (leafBoxes (t2Of %d) %s).length,' % (i, i, _subi(_B1, i)))
        for l_ in _BODY:
            A(_subi(l_, i))
        A('    := by')
        A('  have h : (List.range (leafBoxes (t2Of %d) %s).length).all (fun j =>' % (i, _subi(_B1, i)))
        for l_ in _BOOL:
            A(_subi(l_, i))
        A('      ) = true := by')
        A('    decide +kernel')
        A('  intro j hj')
        A('  have hj1 := List.all_eq_true.mp h j (List.mem_range.mpr hj)')
        A('  simp only [Bool.and_eq_true, Bool.or_eq_true] at hj1')
        A('  obtain ⟨hA, hB, hC⟩ := hj1')
        A('  refine ⟨hA, hB, ?_⟩')
        A('  rcases hC with hC | ⟨hD, hE, hF, hG, hT, hU⟩')
        A('  · exact Or.inl hC')
        A('  · refine Or.inr ⟨hD, hE, hF, hG, ?_, ?_⟩')
        A('    · intro k hk')
        A('      have hk1 := List.all_eq_true.mp hT k (List.mem_range.mpr hk)')
        A('      simp only [Bool.and_eq_true, Bool.or_eq_true] at hk1')
        A('      exact hk1')
        A('    · intro k hk')
        A('      have hk1 := List.all_eq_true.mp hU k (List.mem_range.mpr hk)')
        A('      simp only [Bool.and_eq_true] at hk1')
        A('      exact hk1')
    A('')
    A('theorem hok2 : ∀ i < (leafBoxes t1 (%s)).length, ∀ j < (leafBoxes (t2Of i) %s).length,' % (_R0, _B1))
    for l_ in _BODY:
        A(l_)
    A('    := by')
    A('  intro i hi')
    A('  rw [len1] at hi')
    A('  interval_cases i')
    for i in range(len(L1)):
        A('  · exact hok2i_%d' % i)
else:
    A('theorem hok2 : ∀ i < (leafBoxes t1 (RCF3.CLConsT.sbox cuS cvS huS hvS scS srS)).length, ∀ j < (leafBoxes (t2Of i) ((leafBoxes t1 (RCF3.CLConsT.sbox cuS cvS huS hvS scS srS)).getD i ([], []))).length,')
    A('    stage2P 3')
    A('      (hbOf ((leafBoxes (t2Of i) ((leafBoxes t1 (RCF3.CLConsT.sbox cuS cvS huS hvS scS srS)).getD i ([], []))).getD j ([], []))) (outsOf i) isRK1')
    A('      (env2K1K 2 ((leafBoxes (t2Of i) ((leafBoxes t1 (RCF3.CLConsT.sbox cuS cvS huS hvS scS srS)).getD i ([], []))).getD j ([], []))) 94 E1Leaf.K1NPQ2.k1npq2Tail')
    A('      %s 0 = true ∧' % ('(fsK1R2S (routeOf i j) S24)' if LABS else '(fsK1R2 (routeOf i j))'))
    A('    sameK 2 ((leafBoxes t1 (RCF3.CLConsT.sbox cuS cvS huS hvS scS srS)).getD i ([], [])) ((leafBoxes (t2Of i) ((leafBoxes t1 (RCF3.CLConsT.sbox cuS cvS huS hvS scS srS)).getD i ([], []))).getD j ([], [])) = true ∧')
    if SPLIT:
        A('    ((MPC1.H3.noQ (routeOf i j) S24) = true ∨ (')
        A('    stage2A (hbOf %s) (outsOf i) isRK1 (env2K1K 2 %s) 94 E1Leaf.QT4h3.qTail4h3A (midOf i j) = true ∧' % (B2T, B2T))
        A('    (outsOf i).all (fun sL => decide (sL.1 < 94)) = true ∧')
    A('    coverTK 2 ((leafBoxes (t2Of i) ((leafBoxes t1 (RCF3.CLConsT.sbox cuS cvS huS hvS scS srS)).getD i ([], []))).getD j ([], [])) (bTOf i j) 0 Tn = true ∧')
    A('    coverTK 2 ((leafBoxes (t2Of i) ((leafBoxes t1 (RCF3.CLConsT.sbox cuS cvS huS hvS scS srS)).getD i ([], []))).getD j ([], [])) (bUOf i j) 0 Un = true ∧')
    if SPLIT:
        A('    (∀ k < (leafBoxes (t3Of i j) (bTOf i j)).length,')
        A('      (stage2Bq (hbOf ((leafBoxes (t3Of i j) (bTOf i j)).getD k ([], [])))')
        A('        (outsOf i) (midOf i j) isRQ4 (env2Q4K 2 ((leafBoxes (t3Of i j) (bTOf i j)).getD k ([], []))) 565 E1Leaf.QT4h3.qTail4h3B1')
        A('        (MPC1.H3.fsT0RSH3 (routeOf i j) S24) = true ∨')
        A('       stage2Bq (hbOf ((leafBoxes (t3Of i j) (bTOf i j)).getD k ([], [])))')
        A('        (outsOf i) (midOf i j) isRQ4 (env2Q4K 2 ((leafBoxes (t3Of i j) (bTOf i j)).getD k ([], []))) 565 E1Leaf.QT4h3.qTail4h3B')
        A('        (MPC1.H3.fsTRSH3 (routeOf i j) S24) = true) ∧ sameK 3 %s ((leafBoxes (t3Of i j) (bTOf i j)).getD k ([], [])) = true) ∧' % B2T)
        A('    (∀ k < (leafBoxes (t4Of i j) (bUOf i j)).length,')
        A('      stage2Bq (hbOf ((leafBoxes (t4Of i j) (bUOf i j)).getD k ([], [])))')
        A('        (outsOf i) (midOf i j) isRQ4 (env2Q4K 2 ((leafBoxes (t4Of i j) (bUOf i j)).getD k ([], []))) 565 E1Leaf.QT4h3.qTail4h3B')
        A('        (MPC1.H3.fsURSH3 (routeOf i j) S24) = true ∧ sameK 3 %s ((leafBoxes (t4Of i j) (bUOf i j)).getD k ([], [])) = true))) := by' % B2T)
    else:
        A('    (∀ k < (leafBoxes (t3Of i j) (bTOf i j)).length,')
        A('      stage2P 4 (hbOf ((leafBoxes (t3Of i j) (bTOf i j)).getD k ([], [])))')
        A('        (outsOf i) isRQ4 (env2Q4K 2 ((leafBoxes (t3Of i j) (bTOf i j)).getD k ([], []))) 94 E1Leaf.QT4.qTail4')
        A('        (fsTR (routeOf i j)) 0 = true ∧ sameK 2 ((leafBoxes t1 (RCF3.CLConsT.sbox cuS cvS huS hvS scS srS)).getD i ([], [])) ((leafBoxes (t3Of i j) (bTOf i j)).getD k ([], [])) = true) ∧')
        A('    (∀ k < (leafBoxes (t4Of i j) (bUOf i j)).length,')
        A('      stage2P 4 (hbOf ((leafBoxes (t4Of i j) (bUOf i j)).getD k ([], [])))')
        A('        (outsOf i) isRQ4 (env2Q4K 2 ((leafBoxes (t4Of i j) (bUOf i j)).getD k ([], []))) 94 E1Leaf.QT4.qTail4')
        A('        (fsUR (routeOf i j)) 0 = true ∧ sameK 2 ((leafBoxes t1 (RCF3.CLConsT.sbox cuS cvS huS hvS scS srS)).getD i ([], [])) ((leafBoxes (t4Of i j) (bUOf i j)).getD k ([], [])) = true) := by')
    A('  intro i hi')
    A('  rw [len1] at hi')
    A('  interval_cases i')
    for i in range(len(L1)):
        L2 = leaves(T2[i], L1[i])
        A('  · intro j hj')
        A('    rw [len2_%d] at hj' % i)
        A('    interval_cases j')
        for j in range(len(L2)):
            if SPLIT and all(RT[i][j]):
                A('    · exact ⟨om_%d_%d, s01_%d_%d, Or.inl nq_%d_%d⟩' % (i, j, i, j, i, j))
            elif SPLIT:
                A('    · exact ⟨om_%d_%d, s01_%d_%d, Or.inr ⟨pA_%d_%d, lt94_%d, cT_%d_%d, cU_%d_%d, qTall_%d_%d, qUall_%d_%d⟩⟩'
                  % (i, j, i, j, i, j, i, i, j, i, j, i, j, i, j))
            else:
                A('    · exact ⟨om_%d_%d, s01_%d_%d, cT_%d_%d, cU_%d_%d, qTall_%d_%d, qUall_%d_%d⟩' % (i, j, i, j, i, j, i, j, i, j, i, j))
A('')
SETT = '(MPC1.S1ConsT.S1SetTS cRec %s.qa_%s %s.ha_%s %s.qb_%s %s.hb_%s cuS cvS huS hvS scS srS Rg)' % (TMOD, TK, TMOD, TK, TMOD, TK, TMOD, TK)
if FAR:
    SETT = '{p | p ∈ %s ∧ ¬ RCSTRIP.zetaNear1 p}' % SETT
A('/-- **the kill of this (tight cell, slab)** -/')
A('theorem kill (Rg : Set RG.GPt) (hRg : ∀ p ∈ Rg, ∃ r : ℝ, 0 < r ∧ p.2.2.2.2 = (r : ℂ))')
if '--labe1' in ARGV0:
    assert LABS and LABS not in ('S24', 'region'), '--labe1 needs an explicit --labels list'
    A('    : RG.RestBoxKillAll (E1Leaf.LabelPart.LabRegion %s SLAB) :=' % SETT)
    A('  MPC1.H3.restBoxKillAll_K1crossLGP_gen2SH3_labE1 %s SLAB %s Tn Un (by unfold Tn; norm_num) (by unfold SC Un Tn; norm_num)' % (SETT, SLT))
    A('    (leafBoxes t1 %s).length (fun i => (leafBoxes t1 %s).getD i ([], [])) outsOf t2Of routeOf midOf bTOf bUOf t3Of t4Of'
      % (R0, R0))
    A('    (MPC1.S1ConsT.hS1_S1TS %s cRec hch %s %s.qa_%s %s.ha_%s %s.qb_%s %s.hb_%s scI lcI (by decide) (by decide) hscI hlcI'
      % (ATQ, XT, TMOD, TK, TMOD, TK, TMOD, TK, TMOD, TK))
    A('      %s kS.1 kS.2.1 kS.2.2 cuS cvS huS hvS scS srS t1 outsOf Rg hRg hok1) hnoR hok2' % TTHM)
    A('')
    A('end %s' % NS)
    A('')
    A('#print axioms %s.kill' % NS)
    _txt = '\n'.join(Lsrc) + '\n'
    _txt = _txt.replace(' S24)', ' SLAB)')
    _txt = _txt.replace('SLAB', SLEAN)
    open(OUT, 'w').write(_ncdefs(_txt))
    print('wrote', OUT, 'lines', len(Lsrc))
    raise SystemExit(0)
if REGION:
    A('    (hReg : ∀ p ∈ %s, p ∈ E1Leaf.QT4.LabelRegion %d %s %s)' % (SETT, _zi, _tf(_sa), _tf(_sr)))
    A('    (heps : ∀ p ∈ %s, GBCore.EndFactsGP p → ∀ rho eps : ℂ, RCF2.BaseRel p rho eps → (eps = -1 ↔ %s = true))'
      % (SETT, _tf(_e)))
    HLAB = '(hLab_of_region %d %s %s %s %s hReg heps)' % (_zi, _tf(_sa), _tf(_sr), _tf(_e), SETT)
else:
    A('    (hLab : ∀ p ∈ %s, GBCore.EndFactsGP p → ∀ (s : ℝ) (a2v : ℂ), 0 < s → p.2.2.2.2 = ((s ^ 2 : ℝ) : ℂ) →' % SETT)
    A('      RCF2.a2p p ^ 2 = a2v ^ 2 → ∀ rho eps : ℂ, RCF2.BaseRel p rho eps →')
    A('        E1Leaf.QT4.labelIdx s a2v (RCF2.zetap p) (RCF2.alphap p) rho eps (RCF2.a2p p) ∈ SLAB)')
    HLAB = 'hLab'
A('    : RG.RestBoxKillAll %s :=' % SETT)
A('  MPC1.H3.restBoxKillAll_K1crossLGP_gen2SH3 %s SLAB %s Tn Un (by unfold Tn; norm_num) (by unfold SC Un Tn; norm_num)' % (SETT, SLT))
A('    (leafBoxes t1 %s).length (fun i => (leafBoxes t1 %s).getD i ([], [])) outsOf t2Of routeOf midOf bTOf bUOf t3Of t4Of'
  % (R0, R0))
if FAR:
    A('    (fun p hp => (MPC1.S1ConsT.hS1_S1TS %s cRec hch %s %s.qa_%s %s.ha_%s %s.qb_%s %s.hb_%s scI lcI (by decide) (by decide) hscI hlcI'
      % (ATQ, XT, TMOD, TK, TMOD, TK, TMOD, TK, TMOD, TK))
    A('      %s kS.1 kS.2.1 kS.2.2 cuS cvS huS hvS scS srS t1 outsOf Rg hRg hok1) p hp.1) hnoR %s hok2' % (TTHM, HLAB))
else:
    A('    (MPC1.S1ConsT.hS1_S1TS %s cRec hch %s %s.qa_%s %s.ha_%s %s.qb_%s %s.hb_%s scI lcI (by decide) (by decide) hscI hlcI'
      % (ATQ, XT, TMOD, TK, TMOD, TK, TMOD, TK, TMOD, TK))
    A('      %s kS.1 kS.2.1 kS.2.2 cuS cvS huS hvS scS srS t1 outsOf Rg hRg hok1) hnoR %s hok2' % (TTHM, HLAB))
A('')
A('end %s' % NS)
A('')
A('#print axioms %s.kill' % NS)
_txt = '\n'.join(Lsrc) + '\n'
_txt = _txt.replace(' S24)', ' SLAB)')
_txt = _txt.replace('SLAB', SLEAN)
open(OUT, 'w').write(_ncdefs(_txt))
print('wrote', OUT, 'lines', len(Lsrc))
