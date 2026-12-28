"""Writes one Lean file for one stored box: python3 -I -B gen_from_tree.py ROWS LINE SIGMA PROGRAM.json NAME ATOMS SLO SHI F1 DMS DMQ OUT MODULE flags."""
import json
import math
import os
import sys

_HERE = os.path.dirname(os.path.abspath(__file__))
_DATA = os.path.join(os.path.dirname(_HERE), 'data')
sys.path.insert(0, _HERE)

ARGV0 = list(sys.argv) + ['--tmlit', '--poison']
args = [a for a in sys.argv[1:] if not a.startswith('--')]
RECF, LINE, SIGMA, PROGJ, PLEAN, ATQ = args[0], int(args[1]), int(args[2]), args[3], args[4], args[5]
SLO, SHI, F1, DMS, DMQ, OUT, NS = float(args[6]), float(args[7]), int(args[8]), int(args[9]), int(args[10]), args[11], args[12]
MARGIN = int(args[13]) if len(args) > 13 else 1024
SCAN = '--scan' in sys.argv
FORCE = '--force' in sys.argv
TMIN = [float(a_.split('=', 1)[1]) for a_ in ARGV0 if a_.startswith('--tmin=')]
from fractions import Fraction as _Fr
TMINQ = [_Fr(a_.split('=', 1)[1]) for a_ in ARGV0 if a_.startswith('--tmin=')]
SIDEF = [a_.split('=', 1)[1] for a_ in sys.argv if a_.startswith('--sidecar=')]
SIDE = json.load(open(SIDEF[0])) if SIDEF else None
S1MOD = SIDE['lean_module'] if SIDE else None
S1MF = [a_.split('=', 1)[1] for a_ in sys.argv if a_.startswith('--s1mod=')]
S1J = json.load(open(S1MF[0])) if S1MF else None
if S1J:
    assert not SIDE, '--s1mod excludes --sidecar'
    SIDEF = [S1MF[0]]
    SIDE = {'root_box': [[S1J['B0'][0][0], S1J['B0'][0][1]], [S1J['B0'][1][0], S1J['B0'][1][1]]], 'chart': 's1mod', 'leaves': [],
            'lean_module': S1J['module'], 'kg_scales_e': [0, 0, 0], 'sc': 0, 'sh': 0}
    S1MOD = S1J.get('ns', S1J['module'])
    S1IMP = S1J.get('import') or (S1J['module'].rsplit('.', 1)[0]
                                  if 'ns' not in S1J and __import__('re').fullmatch(r'G[0-9]+', S1J['module'].rsplit('.', 1)[-1]) else S1J['module'])
sys.argv = [sys.argv[0], '--tight', '--rcp2']
src = open(_HERE + '/tm2_slp_mirror_v3.py').read().replace('\nmain()\n', '\n')
g = {'__name__': 'm3'}
exec(compile(src, 'm3', 'exec'), g)
import tm2mir_v1 as M
PACKTM2 = '--packtm2' in ARGV0
if PACKTM2:
    import packtm_v2 as PT2


def _pt2tm(a, k):
    c_, l_, Q_, e_ = a
    return (c_, {t_: l_[t_] for t_ in range(k)}, {p_: v_ for p_, v_ in Q_.items() if p_[0] <= p_[1] < k}, e_)


def _pt2row(k, ents):
    parts = PT2._chunks(ents, PT2._ent_bits(k), 60000) if ents else [[]]
    return '[' + ', '.join(PT2.lean_lit(PT2.enc_outs(k, p_)) for p_ in parts) + ']'
M.RCP2 = False
T, SC = g['T'], g['SC']
T0N = (TMINQ[0] * SC).__floor__() if TMINQ else 0
TMAXQ = [_Fr(a_.split('=', 1)[1]) for a_ in ARGV0 if a_.startswith('--tmax=')]
TWU = '--twu' in ARGV0
TMAX = bool(TMAXQ) and not TWU
TMAXU = bool(TMAXQ) and TWU
assert TMAXQ or not TWU, '--twu needs --tmax=TH'
if TMAXQ:
    assert TMINQ and TMAXQ[0] > TMINQ[0] and '--split' in ARGV0 and ('--gen' in ARGV0 or '--s12' in ARGV0) and '--s12' not in ARGV0 \
        and '--hugeH' not in ARGV0 and '--coarsen' not in ARGV0 and not any(a_.startswith('--twin=') for a_ in ARGV0) \
        and '--hoist' not in ARGV0 and not any(a_.startswith('--sidecar=') for a_ in ARGV0) and '--n1tail' not in ARGV0, \
        '--tmax: with --tmin (T0 < TH) --gen --split (no --s12 / --hugeH / --coarsen / --twin / --hoist / --sidecar / --n1tail)'
TWINQ = [_Fr(x_) for a_ in ARGV0 if a_.startswith('--twin=') for x_ in a_.split('=', 1)[1].split(',')]
TWIN = bool(TWINQ)
if TWIN:
    assert len(TWINQ) == 2 and TMINQ and TMINQ[0] <= TWINQ[0] < TWINQ[1], '--twin=a,b needs --tmin=T0 with T0 <= a < b'
    assert '--s12' not in ARGV0 and '--split' in ARGV0, '--twin: gen2SH2 split path (no --s12 yet)'
TWA = (-((-TWINQ[0] * SC).__floor__())) if TWIN else 0
TWB = (TWINQ[1] * SC).__floor__() if TWIN else 0
crecip1, crecip2, rcen, ceval = g['crecip'], g['crecip2'], g['rcen'], g['ceval']
OMGN = 1046960471077192669696698
HALF = 604462909807314587353088
OUTS = [2, 50, 51, 52, 54, 86, 91, 92, 93]
_OUTSL = [a_.split('=', 1)[1] for a_ in ARGV0 if a_.startswith('--outs=')]
if _OUTSL:
    OUTS = [int(x) for x in _OUTSL[0].split(',')]
    assert all(0 <= x and x not in (8, 9, 10, 12) for x in OUTS), ('--outs: no rest slots 8 / 9 / 10 / 12', OUTS)
S1ONLY = '--s1only' in ARGV0
S1EXPORT = ([a_.split('=', 1)[1] for a_ in ARGV0 if a_.startswith('--s1export=')] or [None])[0]
PROGLN = ([a_.split('=', 1)[1] for a_ in ARGV0 if a_.startswith('--prog=')] or [None])[0]
TAIL2F = [a_.split('=', 1)[1] for a_ in ARGV0 if a_.startswith('--tail2=')]
TAIL2 = json.load(open(TAIL2F[0])) if TAIL2F else None
if TAIL2:
    assert S1ONLY and PROGLN, '--tail2 needs --s1only and --prog=<program constant> (stage 1 = hS1_PG_raw)'
    T2LEAN = ([a_.split('=', 1)[1] for a_ in ARGV0 if a_.startswith('--tail2lean=')] or [None])[0]
    T2FS = ([a_.split('=', 1)[1] for a_ in ARGV0 if a_.startswith('--fs2lean=')] or [None])[0]
    assert T2LEAN and T2FS, '--tail2 needs --tail2lean=<List Step constant> and --fs2lean=<List (List Nat) constant>'
    T2N1 = int(TAIL2['n1'])
    T2STEPS = TAIL2['steps']
    T2FM = [[int(a_) for a_ in cl_] for cl_ in TAIL2['fm']]
    assert [int(st_['slot']) for st_ in T2STEPS] == list(range(T2N1, T2N1 + len(T2STEPS))), '--tail2: slots must run n1, n1+1, ..'
    T2CS = [(int(kv_.split(':')[0]), int(kv_.split(':')[1])) for a_ in ARGV0 if a_.startswith('--restc=')
            for kv_ in a_.split('=', 1)[1].split(',') if kv_]
    assert len(set(k_ for k_, _ in T2CS)) == len(T2CS) and all(10 < k_ < T2N1 for k_, _ in T2CS), ('--restc slots', T2CS)
    MREQ2 = int(([a_.split('=', 1)[1] for a_ in ARGV0 if a_.startswith('--mreq2=')] or [len(T2STEPS)])[0])
    assert 0 <= MREQ2 <= len(T2STEPS), MREQ2
if '--outs07' in ARGV0:
    assert '--hugeH' not in ARGV0 and '--sidecar' not in ' '.join(ARGV0) and '--s1mod' not in ' '.join(ARGV0), \
        '--outs07: t85b plain / hugeT stage 1 (hS1_PG family) only'
    OUTS = [0, 1, 2, 3, 4, 5, 6, 7, 50, 51, 52, 54, 86, 91, 92, 93]
prog = json.load(open(PROGJ))
K1J = [a_.split('=', 1)[1] for a_ in ARGV0 if a_.startswith('--k1json=')]
K1J = K1J[0] if K1J else _DATA + '/k1npq_r5f_v2.json'
k1 = json.load(open(K1J))
FSK = k1['fs']
qt = json.load(open(_DATA + '/qtail_r5_v4.json'))
NC = 48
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
    _S12SET = set(c for c in range(48) if (c // 2) % 2 == 0 and c % 2 == 0)
    if LABS:
        SSET = set(int(x) for x in LABS.split(','))
        assert SSET and SSET <= _S12SET, ('--s12 --labels=LIST: LIST must be a nonempty subset of S12', sorted(SSET - _S12SET))
        SLEAN = '[%s]' % ', '.join(str(c) for c in sorted(SSET))
        SLT = '(by decide)'
        print('s12 with the label subset', sorted(SSET), flush=True)
    else:
        SSET = _S12SET
        SLEAN, SLT = 'S12', 'S12_lt'
    LABS = 'S12'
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
ROT = '--rot' in ARGV0
if ROT:
    assert (('--gen' in ARGV0 and '--split' in ARGV0) or '--s1only' in ARGV0) and not SIDEF and '--n1tail' not in ARGV0 and \
        not ('--hugeH' in ARGV0 and '--coarsen' in ARGV0), \
        '--rot: --gen --split t85b-format polycR records only (hS1_PGR / hS1_PGHR -> gen2SH2); no --sidecar / --n1tail; --hugeH not with --coarsen'
R5HF = '--r5hf' in ARGV0
if R5HF:
    assert (('--gen' in ARGV0 and '--split' in ARGV0) or S1ONLY or S1EXPORT) and '--hugeH' not in ARGV0 and '--s12' not in ARGV0 and '--tm3' not in ARGV0 \
        and '--rot' not in ARGV0 and not SIDEF and '--even' not in ARGV0, '--r5hf: --gen --split plain t85b records (hS1_PG20)'
PACKED = '--packed' in ARGV0
if PACKED and hasattr(sys, 'set_int_max_str_digits'):
    sys.set_int_max_str_digits(0)
TM3 = '--tm3' in ARGV0
if TM3:
    assert '--gen' in ARGV0 and '--split' in ARGV0 and '--coarsen' not in ARGV0 and '--rot' not in ARGV0 and '--hugeH' not in ARGV0 \
        and not SIDEF and '--n1tail' not in ARGV0, '--tm3: --gen --split t85b records (hS1_PG3); no --coarsen / --rot / --hugeH / --sidecar'
    import p3_lib_v1 as P3L
EVEN = '--even' in ARGV0
if EVEN:
    assert LABS and LABS not in ('region', 'S12') and '--split' in ARGV0 and '--gen' not in ARGV0 and not SIDEF \
        and '--n1tail' not in ARGV0 and '--coarsen' not in ARGV0, '--even: PG / PGH path only (--split --labels=.., no --gen / --sidecar / --coarsen)'
    SSET = set(c for c in SSET if c % 2 == 0)
    print('even: mirror label set (evenOf S)', sorted(SSET), flush=True)
if SIDE and LABS is None:
    LABS = 'all'
    SSET = set(range(48))
    SLEAN, SLT = 'E1Leaf.LabelPart.allIdx', '(fun c hc => List.mem_range.mp hc)'

if SIDE:
    assert SIGMA == (int(S1J['record'].get('sigma', 0)) if S1J else 0), '--sidecar: one sidecar per (sigma, conj) variant; pass SIGMA 0 (--s1mod: the S1 sigma)'
    assert '--gen' in ARGV0 and '--split' in ARGV0, '--sidecar needs --gen --split'
    _rb = SIDE['root_box']
    d = {'pc': [int(_rb[0][0]), int(_rb[0][1])], 'h': [int(_rb[1][0]), int(_rb[1][1])], 'rR': [], 'rI': [], 'P': [],
         'chart': 'sidecar ' + str(SIDE.get('chart')), 'root': SIDE.get('root_label')}
else:
    d = None
    for l in open(RECF):
        i, _, l = l.partition('\t')
        if int(i) == LINE:
            d = json.loads(l)
            break
    for kk in ('pc', 'h', 'rR', 'rI', 'P'):
        if isinstance(d[kk], str):
            d[kk] = json.loads(d[kk].replace("'", '"'))
pc = [int(x) for x in d['pc']]
hrec = [int(x) for x in d['h']]
rR = [int(x) for x in d['rR']]
rI = [int(x) for x in d['rI']]
P = [[(int(a), int(b), int(c)) for (a, b, c) in poly] for poly in d['P']]
HUGE = d.get('chart') == 'huge'
SPLIT0 = '--split' in ARGV0
HUGEH = '--hugeH' in ARGV0
S12M = '--s12' in ARGV0
GEN = '--gen' in ARGV0 or S12M
N1T = '--n1tail' in ARGV0
if N1T:
    assert not HUGEH and not S12M and not SPLIT0, '--n1tail: plain / hugeT stage 1 via hS1_PG, no --split / --s12 / --hugeH'
    n1j = json.load(open(_DATA + '/n1tail_r5hk_v1.json'))
if GEN:
    assert not HUGEH or ROT, '--gen / --s12: plain or hugeT stage 1 (hS1_PG); hugeH has its own PGH kill (except --rot: hS1_PGHR)'
if HUGEH:
    assert HUGE, '--hugeH needs a huge record'
    print('hugeH: R5htH-style program on the raw huge components (no hugeT step)', flush=True)
if SIGMA and P:
    P = [[(a, b, -c) for (a, b, c) in P[j]] if j in (3, 4, 5, 9, 10, 11) else P[j] for j in range(12)]
CONJ = '--conj' in ARGV0
NOISE = '--noise' in ARGV0
TZ = '--tz' in ARGV0
if TZ:
    assert ('--gen' in ARGV0 or SCAN) and not (NOISE or S12M or ROT or SIDEF or '--hugeH' in ARGV0 or '--r5hf' in ARGV0 or '--bd' in ARGV0
                                         or '--bd2' in ARGV0 or '--srcset' in ARGV0 or '--s1only' in ARGV0), \
        '--tz: plain stage 1 (--gen or --scan; no --noise / --r5hf / --s12 / --hugeH / --rot / --sidecar / --bd / --srcset / --s1only)'
    tzj = json.load(open(_DATA + '/tztail_v1.json'))
    assert len(tzj['atoms']) >= 16, ('--tz: tztail_v1 atoms', len(tzj['atoms']))
TZS = set(range(16))
_TZL = [a_.split('=', 1)[1] for a_ in ARGV0 if a_.startswith('--tzlabels=')]
if _TZL:
    assert TZ, '--tzlabels needs --tz'
    TZS = set(int(x_) for x_ in _TZL[0].split(','))
    assert TZS and all(0 <= c_ < 16 for c_ in TZS), ('--tzlabels: labels in [0, 16)', sorted(TZS))
    assert all((c_ ^ 1) in TZS for c_ in TZS), ('--tzlabels: LIST must be closed under c xor 1 (flipA2 pairs), else LabRegion is vacuous', sorted(TZS))
SEAM = [a_ for a_ in ARGV0 if a_ == '--s1seam' or a_.startswith('--s1seam=')]
SEAMV = None
SEAMUB = {}
if SEAM:
    assert ('--gen' in ARGV0 or SCAN) and not (TZ or NOISE or S12M or ROT or SIDEF or '--hugeH' in ARGV0 or '--r5hf' in ARGV0
                                         or '--bd' in ARGV0 or '--bd2' in ARGV0 or '--s1only' in ARGV0 or '--srcset' in ARGV0), \
        '--s1seam: plain stage 1 (--gen or --scan; no --tz / --noise / --s12 / --r5hf / --hugeH / --rot / --sidecar / --bd / --s1only / --srcset)'
    SEAMV = _Fr(SEAM[0].split('=', 1)[1]) if '=' in SEAM[0] else None
NKEEP = [int(x_) for a_ in ARGV0 if a_.startswith('--noise-keep=') for x_ in a_.split('=', 1)[1].split(',') if x_ != '']
assert not NKEEP or (NOISE and (S1EXPORT or (S1ONLY and len(NKEEP) == 2)) and len(set(NKEEP)) == len(NKEEP) and all(2 <= k_ < 14 for k_ in NKEEP)), \
    '--noise-keep=K1,K2..: with --noise --s1export, or --noise --s1only (--r5hf, two kept dims: kL = 4 Lean via E1B0L.MinkHS1N4); distinct noise dims in 2..13 (7 / 13 = d23 Re / Im)'
if NOISE:
    assert not HUGE and not (HUGEH or ROT or SIDE or TM3 or N1T or '--coarsen' in ARGV0), '--noise: plain t85b records (no --hugeH / --rot / --sidecar / --tm3 / --n1tail / --coarsen)'
    assert S1EXPORT or SCAN or (S1ONLY and not (TAIL2 or ROT or PROGLN)) or (GEN and not S1ONLY and (not S12M or '--s12w' in ARGV0)), \
        '--noise Lean emission: --gen [--split --labels ..] [--tmin] or --s1only (hS1_PGN, atoms program); --s1export / --scan any program'
if CONJ:
    assert S1EXPORT or SCAN, '--conj (complex-conjugate root, Im polynomials negated): --s1export / --scan only (no Lean producer for conj)'
    P = [P[j] if j < 6 else [(a, b, -c) for (a, b, c) in P[j]] for j in range(12)]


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


def _tsN(mons, r, o, nd):
    c_, l_, Q_, e_ = tshift2(mons, r, o)
    lN = [0] * 14
    lN[0], lN[1] = l_[0], l_[1]
    lN[nd] = r
    QN = {p_: 0 for p_ in T.pairs(14)}
    for kk_, v_ in Q_.items():
        QN[kk_] = v_
    return (c_, lN, QN, e_ - r)


def _foldlitK(a, hb14, keep):
    c_, l_, Q_, e_ = a
    K_ = [0, 1] + list(keep)
    kk_ = len(K_)
    QK_ = {}
    for i_ in range(kk_):
        for j_ in range(i_, kk_):
            s_, u_ = K_[i_], K_[j_]
            QK_[(i_, j_)] = Q_.get((min(s_, u_), max(s_, u_)), 0)
    ks_ = set(K_)
    ex_ = sum(abs(l_[t_]) * hb14[t_] for t_ in range(len(l_)) if t_ not in ks_)
    qx_ = sum(abs(v_) * hb14[s_] * hb14[t_] for (s_, t_), v_ in Q_.items() if not (s_ in ks_ and t_ in ks_))
    eF = e_ + (-((-ex_) // SC)) + (-((-qx_) // (SC * SC)))
    return (c_, [l_[k_] for k_ in K_], QK_, eF + MARGIN)


def _foldlit(a, hb14):
    c_, l_, Q_, e_ = a
    ex_ = sum(abs(l_[t]) * hb14[t] for t in range(2, 14))
    qx_ = sum(abs(v_) * hb14[s_] * hb14[t_] for (s_, t_), v_ in Q_.items() if (s_ >= 2 or t_ >= 2))
    eF = e_ + (-((-ex_) // SC)) + (-((-qx_) // (SC * SC)))
    return (c_, [l_[0], l_[1]], {(0, 0): Q_[(0, 0)], (0, 1): Q_[(0, 1)], (1, 1): Q_[(1, 1)]}, eF + MARGIN)


def stage1_exact(o, hb, scales, stop=None):
    k = 14 if NOISE else 2
    X = T.Ctx(k, list(hb) + ([SC] * 12 if NOISE else []))
    env = {}
    for t in range(2):
        env[t] = ((pc[t] + o[t], [SC if s == t else 0 for s in range(k)], {p: 0 for p in T.pairs(k)}, 0), T.tconst(0, k))
    for j in range(6):
        if NOISE:
            env[2 + j] = (_tsN(P[j], rR[j], o, 2 + j), _tsN(P[6 + j], rI[j], o, 8 + j))
        else:
            env[2 + j] = (tshift2(P[j], rR[j], o), tshift2(P[6 + j], rI[j], o))
    if HUGE and not HUGEH:
        z3 = env[3]
        Rr, Ri = rcen(z3)
        iw, rho = crecip1(z3, Rr, Ri, X)
        if iw is None:
            if '--dbg' in ARGV0:
                print('    stage1 fail: hugeT 1/w, rho/SC %.3g, w centre %.3g%+.3gi' % (rho / SC, z3[0][0] / SC, z3[1][0] / SC), flush=True)
            return None
        env[4] = T.cmul(env[4], iw, X)
        env[7] = T.cmul(env[7], iw, X)
        env[3] = iw
    if ROT:
        a0, a1 = pc[0] + o[0], pc[1] + o[1]
        env[0] = ((a0 - a1, [SC, -SC], {p: 0 for p in T.pairs(k)}, 0), T.tconst(0, k))
        env[1] = ((a0 + a1, [SC, SC], {p: 0 for p in T.pairs(k)}, 0), T.tconst(0, k))
    for i in range(8, prog['N0']):
        env[i] = (T.tconst(0, k), T.tconst(0, k))
    if R5HF:
        def _tsub(a, b):
            return (a[0] - b[0], [a[1][t] - b[1][t] for t in range(k)], {p: a[2][p] - b[2][p] for p in T.pairs(k)}, a[3] + b[3])
        env[20] = (_tsub(env[5][0], env[6][0]), _tsub(env[5][1], env[6][1]))
    for i, sv in zip((21, 22, 23), scales):
        env[i] = (T.tconst(sv, k), T.tconst(0, k))
    for st in prog['steps']:
        s = st['slot']
        if st['kind'] == 'ce':
            env[s] = ceval(st['x'], env, X)
        else:
            z = env[st['x']]
            Rr, Ri = rcen(z)
            r, rho = crecip2(z, Rr, Ri, X)
            if r is None:
                if '--dbg' in ARGV0:
                    print('    stage1 fail at slot %s (%s), rho/SC %.3g' % (s, st.get('name'), rho / SC), flush=True)
                return None
            env[s] = r
        if stop and st['name'] == stop:
            return env, s
    return env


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


AUDIT = '--audit' in ARGV0
AUD = {}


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
            if AUDIT:
                _ca = math.hypot(a[0][0], a[1][0]) / SC
                _ea = (a[0][3] + a[1][3]) / SC
                _k = (st['kind'], s_)
                _o = AUD.get(_k)
                AUD[_k] = (max(_o[0], _ca) if _o else _ca, min(_o[1], _ca) if _o else _ca, max(_o[2], _ea / _ca if _ca else float('inf')) if _o else (_ea / _ca if _ca else float('inf')), (_o[3] + 1) if _o else 1)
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


UCHART = '--uchart' in ARGV0


def _s8(b, k):
    if not UCHART:
        l_ = [0] * k
        l_[2] = SC
        return ((getd(b[0], 2), l_, {p_: 0 for p_ in T.pairs(k)}, 0), T.tconst(0, k))
    u0 = _Fr(getd(b[0], 2), SC)
    hh = _Fr(getd(b[1], 2), SC)
    assert u0 > hh > 0 or hh == 0
    c_ = round(SC / u0)
    l_ = [0] * k
    l_[2] = round(-SC / u0 ** 2)
    Q_ = {p_: 0 for p_ in T.pairs(k)}
    Q_[(2, 2)] = round(SC / u0 ** 3)
    e_ = -((-(SC * hh ** 3 / (u0 ** 3 * (u0 - hh)))).__floor__()) + 4
    return ((c_, l_, Q_, e_), T.tconst(0, k))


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
    env[8] = _s8(b2, 3)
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



def tz_pass(lits, h1, b2):
    hb = [getd(b2[1], t) for t in range(3)]
    X = M.Ctx(3, hb)
    env = {s_: M.tcst(0, 0, 3) for s_ in range(94)}
    for s_ in OUTS:
        env[s_] = lit_ball(lits[s_], h1, 3)
    env[8] = _s8(b2, 3)
    env[9] = ((-HALF, [0, 0, 0], {p: 0 for p in T.pairs(3)}, 1), (OMGN, [0, 0, 0], {p: 0 for p in T.pairs(3)}, 1))
    env[10] = ((-HALF, [0, 0, 0], {p: 0 for p in T.pairs(3)}, 1), (-OMGN, [0, 0, 0], {p: 0 for p in T.pairs(3)}, 1))
    env, npz = run3P(tzj['steps'], env, X)
    oks_ = [(c not in TZS) or fmOKP(env, tzj['atoms'][c], hb) for c in range(16)]
    if '--dbg' in ARGV0 and not all(oks_):
        print('    TZ s [%.9f, %.9f]: poisoned %s, atoms failing %s' % ((getd(b2[0], 2) - hb[2]) / SC, (getd(b2[0], 2) + hb[2]) / SC,
              npz, [c for c in range(16) if not oks_[c]]), flush=True)
    return all(oks_)



def seam_steps(sig):
    return [{'slot': 94, 'kind': 'rcp', 'x': 54},
            {'slot': 95, 'kind': 'ce', 'x': ['sub', ['mul', ['add', ['add', ['add', ['var', 50], ['var', 51]], ['var', 52]], ['var', 54]],
                                                   ['var', 94]], ['cst', sig, 0]]}]


def _seam_env(lits, h1, b2, sig):
    hb = [getd(b2[1], t) for t in range(3)]
    X = M.Ctx(3, hb)
    env = {s_: M.tcst(0, 0, 3) for s_ in range(94)}
    for s_ in OUTS:
        env[s_] = lit_ball(lits[s_], h1, 3)
    env[8] = _s8(b2, 3)
    env[9] = ((-HALF, [0, 0, 0], {p: 0 for p in T.pairs(3)}, 1), (OMGN, [0, 0, 0], {p: 0 for p in T.pairs(3)}, 1))
    env[10] = ((-HALF, [0, 0, 0], {p: 0 for p in T.pairs(3)}, 1), (-OMGN, [0, 0, 0], {p: 0 for p in T.pairs(3)}, 1))
    env, npz = run3P(seam_steps(sig), env, X)
    return env, hb


def seam_ub(lits, h1, b2):
    env, hb = _seam_env(lits, h1, b2, 0)
    z = env.get(95)
    if z is None:
        return None
    return z[0][0] + M.tdev(z[0], hb)


def seam_ok(lits, h1, b2, sig):
    env, hb = _seam_env(lits, h1, b2, sig)
    return env.get(95) is not None and fmOKP(env, [[381]], hb)


BDF = '--bd' in ARGV0 or '--bd2' in ARGV0
BD2 = '--bd2' in ARGV0
BDL = set()
BDSTEPS = [{'slot': 94, 'kind': 'rcp', 'x': 50}, {'slot': 95, 'kind': 'ce', 'x': ['mul', ['var', 54], ['var', 94]]}]


def bd_ok(lits, h1, b2):
    hb = [getd(b2[1], t) for t in range(3)]
    X = M.Ctx(3, hb)
    env = {s_: M.tcst(0, 0, 3) for s_ in range(94)}
    for s_ in OUTS:
        env[s_] = lit_ball(lits[s_], h1, 3)
    env[8] = _s8(b2, 3)
    env[9] = ((-HALF, [0, 0, 0], {p: 0 for p in T.pairs(3)}, 1), (OMGN, [0, 0, 0], {p: 0 for p in T.pairs(3)}, 1))
    env[10] = ((-HALF, [0, 0, 0], {p: 0 for p in T.pairs(3)}, 1), (-OMGN, [0, 0, 0], {p: 0 for p in T.pairs(3)}, 1))
    env, npz = run3P(BDSTEPS, env, X)
    return fmOKP(env, [[382], [383], [381]] if BD2 else [[382], [383]], hb)


def n1_signs(lits, h1, b2):
    hb = [getd(b2[1], t) for t in range(3)]
    X = M.Ctx(3, hb)
    out = []
    for tl in n1j['tails']:
        env = {s_: M.tcst(0, 0, 3) for s_ in range(94)}
        for s_ in OUTS:
            env[s_] = lit_ball(lits[s_], h1, 3)
        env[8] = _s8(b2, 3)
        env[9] = ((-HALF, [0, 0, 0], {p: 0 for p in T.pairs(3)}, 1), (OMGN, [0, 0, 0], {p: 0 for p in T.pairs(3)}, 1))
        env[10] = ((-HALF, [0, 0, 0], {p: 0 for p in T.pairs(3)}, 1), (-OMGN, [0, 0, 0], {p: 0 for p in T.pairs(3)}, 1))
        env, npz = run3P(tl, env, X)
        if fmOKP(env, [[n1j['atom_pos']]], hb):
            out.append(True)
        elif fmOKP(env, [[n1j['atom_neg']]], hb):
            out.append(False)
        else:
            out.append(None)
    return out


def q_ok(lits, h1, b3, fs):
    hb = [getd(b3[1], t) for t in range(4)]
    X = M.Ctx(4, hb)
    env = {s_: M.tcst(0, 0, 4) for s_ in range(94)}
    for s_ in OUTS:
        env[s_] = lit_ball(lits[s_], h1, 4)
    env[8] = _s8(b3, 4)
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
    _QTJ = [a_.split('=', 1)[1] for a_ in ARGV0 if a_.startswith('--qtailjson=')]
    if '--qt4h4' in ARGV0:
        assert not _QTJ, '--qt4h4 with --qtailjson'
        _QTJ = [_DATA + '/qtail_r5_v4h4.json']
    else:
        assert not _QTJ or SCAN, '--qtailjson: --scan only (the Lean chain for other tails is not wired)'
    qth = json.load(open(_QTJ[0] if _QTJ else _DATA + '/qtail_r5_v4h2.json'))
    NA, N2, NB1, N3 = int(qth['splitA']), int(qth['n2']), int(qth['splitB1']), int(qth['n3'])
    STEPSA, STEPSB = qth['steps'][:NA], qth['steps'][NA:]
    STEPSB1 = STEPSB[:NB1]
    assert STEPSB[0]['slot'] == N2, (STEPSB[0]['slot'], N2)
    assert N2 + NB1 == N3 and STEPSB[NB1]['slot'] == N3, (N2, NB1, N3)
    if any(a_ // 4 >= N3 for c_ in range(48) for cl_ in qth['fsT0'][c_] for a_ in cl_):
        print('qtail: fsT0 atoms read slots beyond the B1 block (cleared / extended tail): fast path = full part B', flush=True)
        NB1 = len(STEPSB)
        N3 = N2 + NB1
        STEPSB1 = STEPSB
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
QPC = None
if SPLIT and ('--qt4h4p' in ARGV0 or '--qt4h6p' in ARGV0):
    assert '--qt4h4' in ARGV0 and not ('--qt4h4p' in ARGV0 and '--qt4h6p' in ARGV0), '--qt4h4p / --qt4h6p: with --qt4h4, not both'
    _k6 = '6' if '--qt4h6p' in ARGV0 else ''
    _pcj = json.load(open(_DATA + '/qtail_r5_v4h%sp.json' % ('6' if _k6 else '4')))
    assert int(_pcj['n2']) == N2 and len(_pcj['cases']) == 48, ('per-case tails', _pcj['n2'], N2, len(_pcj['cases']))
    QPC = {'S': [cs_['steps'] for cs_ in _pcj['cases']], 'T': [[cs_['fsTP' + _k6]] for cs_ in _pcj['cases']],
           'U': [[cs_['fsUP' + _k6]] for cs_ in _pcj['cases']]}
    _rd2 = set()
    for c_ in range(48):
        assert QPC['S'][c_][0]['slot'] == N2, c_
        for st_ in QPC['S'][c_]:
            if st_['kind'] == 'ce':
                _tvars(st_['x'], _rd2)
            else:
                _rd2.add(st_['x'])
        for f_ in (QPC['T'][c_][0], QPC['U'][c_][0]):
            for cl_ in f_:
                for a_ in cl_:
                    _rd2.add(a_ // 4)
    _mid0 = set(MID)
    _add2 = sorted(x for x in _rd2 if 94 <= x < N2 and x not in _mid0)
    MID = sorted(_mid0 | set(_add2))
    print('per-case tails (QT4h%sP): 48 x %d steps from %d, mid slots +%d (now %d)' % ('6' if _k6 else '4', len(QPC['S'][0]), N2,
          len(_add2), len(MID)), flush=True)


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
    env[8] = _s8(b2, 3)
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


def q_ok_split(lits, h1, mids, b3, fs, steps=None, bad=False):
    _have = set(m for m, _ in mids)
    if not _reads_of(STEPSB if steps is None else steps, fs) <= _have:
        return [c_ for c_ in range(len(fs)) if fs[c_] != [[]]] if bad else False
    hb = [getd(b3[1], t) for t in range(4)]
    X = M.Ctx(4, hb)
    env = {s_: M.tcst(0, 0, 4) for s_ in range(N2)}
    for s_ in OUTS:
        env[s_] = lit_ball(lits[s_], h1, 4)
    for m, L in mids:
        env[m] = (tm3_ext(L[0], 4), tm3_ext(L[1], 4))
    env[8] = _s8(b3, 4)
    env[9] = ((-HALF, [0, 0, 0, 0], {p: 0 for p in T.pairs(4)}, 1), (OMGN, [0, 0, 0, 0], {p: 0 for p in T.pairs(4)}, 1))
    env[10] = ((-HALF, [0, 0, 0, 0], {p: 0 for p in T.pairs(4)}, 1), (-OMGN, [0, 0, 0, 0], {p: 0 for p in T.pairs(4)}, 1))
    env[12] = ((getd(b3[0], 3), [0, 0, 0, SC], {p: 0 for p in T.pairs(4)}, 0), T.tconst(0, 4))
    env, npz = run3P(STEPSB if steps is None else steps, env, X)
    if bad:
        return [c_ for c_, f in enumerate(fs) if f != [[]] and not fmOKP(env, f, hb)]
    return all(fmOKP(env, f, hb) for f in fs)


def q_ok_pc(lits, h1, mids, b3, cs, w):
    if not cs:
        return True
    _have = set(m for m, _ in mids)
    if any(not _reads_of(QPC['S'][c_], QPC[w][c_]) <= _have for c_ in cs):
        return False
    hb = [getd(b3[1], t) for t in range(4)]
    X = M.Ctx(4, hb)
    env0 = {s_: M.tcst(0, 0, 4) for s_ in range(N2)}
    for s_ in OUTS:
        env0[s_] = lit_ball(lits[s_], h1, 4)
    for m, L in mids:
        env0[m] = (tm3_ext(L[0], 4), tm3_ext(L[1], 4))
    env0[8] = _s8(b3, 4)
    env0[9] = ((-HALF, [0, 0, 0, 0], {p: 0 for p in T.pairs(4)}, 1), (OMGN, [0, 0, 0, 0], {p: 0 for p in T.pairs(4)}, 1))
    env0[10] = ((-HALF, [0, 0, 0, 0], {p: 0 for p in T.pairs(4)}, 1), (-OMGN, [0, 0, 0, 0], {p: 0 for p in T.pairs(4)}, 1))
    env0[12] = ((getd(b3[0], 3), [0, 0, 0, SC], {p: 0 for p in T.pairs(4)}, 0), T.tconst(0, 4))
    for c_ in cs:
        env, npz = run3P(QPC['S'][c_], dict(env0), X)
        if not fmOKP(env, QPC[w][c_][0], hb):
            return False
    return True


if SIDE and not S1J:
    cs, sr = int(SIDE['sc']), int(SIDE['sh'])
    SLO, SHI = (cs - sr) / SC, (cs + sr) / SC
else:
    _loF, _hiF = _Fr(args[6]), _Fr(args[7])
    _lon = (_loF * SC).__floor__()
    _hin = -((-(_hiF * SC)).__floor__())
    cs = (_lon + _hin) // 2
    sr = _hin - cs + 1
    assert cs - sr <= _lon - 1 and cs + sr == _hin + 1
if UCHART:
    assert SCAN, '--uchart: scan-only experiment (no Lean consumer yet)'
    _ulo, _uhi = 1 / _Fr(args[7]), 1 / _Fr(args[6])
    _ulon = (_ulo * SC).__floor__()
    _uhin = -((-(_uhi * SC)).__floor__())
    cs = (_ulon + _uhin) // 2
    sr = _uhin - cs + 1
    print('uchart: box dim 2 = u = 1/s in [%.6f, %.6f]' % (float(_ulo), float(_uhi)), flush=True)
B0 = ([pc[0], pc[1], cs, 0], [hrec[0], hrec[1], sr, 0])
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
Tval = 1.25 * (1 + smin * smin) ** 2 / smin ** 3
_TOV = [float(a_.split('=', 1)[1]) for a_ in ARGV0 if a_.startswith('--T=')]
if _TOV:
    Tval = _TOV[0]
    print('T override', Tval, flush=True)
Tn = int(math.ceil(Tval * SC))
Un = -((-(SC * SC)) // Tn)
if TMAX:
    Tn = -((-(TMAXQ[0] * SC).numerator) // (TMAXQ[0] * SC).denominator)
    Un = -((-(SC * SC)) // Tn)
    print('tmax: window [T0, TH] = [%.6g, %.6g]: Tn = ceil(TH SC) (root bound T = %.4f), no u-tree' % (float(TMINQ[0]), float(TMAXQ[0]), Tval), flush=True)
if TMINQ and not TMAX and Tn <= T0N + (T0N >> 6):
    print('tmin: root bound T = %.4f <= T0 = %.4f: Tn raised to t0n (1 + 1/32) (t-cover [t0n, Tn], u-cover above)' % (Tval, T0N / SC), flush=True)
    Tn = T0N + max(T0N >> 5, 1)
    Un = -((-(SC * SC)) // Tn)
UN0 = 0
if TMAXU:
    _THN = -((-(TMAXQ[0] * SC).numerator) // (TMAXQ[0] * SC).denominator)
    if Tn >= _THN:
        print('twu: Tn = %d >= ceil(TH SC) = %d: TW form instead (t-cover [t0n, ceil(TH SC)], no u-tree)' % (Tn, _THN), flush=True)
        TMAX, TMAXU = True, False
        Tn = _THN
        Un = -((-(SC * SC)) // Tn)
    else:
        UN0 = (SC * TMAXQ[0].denominator) // TMAXQ[0].numerator
        assert 0 <= UN0 <= Un, ('twu: un0 / Un', UN0, Un)
        print('twu: window [T0, TH] = [%.6g, %.6g]: t-cover [t0n, Tn] / SC = [%.6g, %.6g], u-cover [un0, Un] / SC = [%.6g, %.6g] (1 / TH = %.6g)'
              % (float(TMINQ[0]), float(TMAXQ[0]), T0N / SC, Tn / SC, UN0 / SC, Un / SC, 1 / float(TMAXQ[0])), flush=True)
if SIDE:
    parts = SIDE.get('kg_scales_e', [0, 0, 0])
    scales = [SC, SC, SC]
else:
    _DEN = 'den_s' if HUGEH else 'den'
    if not any(st_.get('name') == _DEN for st_ in prog['steps']):
        parts = [0, 0, 0]
        print('scale pass skipped: no slot named %s in the program (KG scales 1)' % _DEN, flush=True)
    else:
        e0 = stage1_exact([0, 0], [hrec[0] // 8, hrec[1] // 8], [SC, SC, SC], stop=_DEN)
        if e0 is None:
            raise SystemExit('scale pass fails')
        z = e0[0][e0[1]]
        parts = g['split_e'](int(round(math.log2(math.hypot(z[0][0], z[1][0]) / SC))))
    scales = [2 ** (80 - e) for e in parts]
t1 = None
for lev in range(F1):
    pass


FAILW = '--failw' in ARGV0


def _failw(kind, fl, fs, lits_, hb_, mids_):
    if not FAILW:
        return
    st_ = max(1, -(-len(fl) // 600))
    for by in fl[::st_]:
        lo_ = (getd(by[0], 3) - getd(by[1], 3)) / SC
        hi_ = (getd(by[0], 3) + getd(by[1], 3)) / SC
        bad_ = q_ok_split(lits_, hb_, mids_, by, fs, bad=True)
        if kind == 'u':
            tr_ = (1 / hi_ if hi_ > 0 else float('inf'), 1 / lo_ if lo_ > 0 else float('inf'))
        else:
            tr_ = (lo_, hi_)
        print('FAILW %s sg=%d s=[%.7f,%.7f] %s=[%.6g,%.6g] t=[%.6g,%.6g] bad=%s' % (kind, SIGMA, (getd(by[0], 2) - getd(by[1], 2)) / SC,
              (getd(by[0], 2) + getd(by[1], 2)) / SC, kind, lo_, hi_, tr_[0], tr_[1], ','.join(map(str, bad_))), flush=True)


def _ubox(bx):
    if not TMAXU:
        return (setl(bx[0], 3, Un // 2), setl(bx[1], 3, Un - Un // 2))
    return (setl(bx[0], 3, (UN0 + Un) // 2), setl(bx[1], 3, Un - (UN0 + Un) // 2))


def _tbox(bx):
    if not TMIN:
        return (setl(bx[0], 3, Tn // 2), setl(bx[1], 3, Tn - Tn // 2))
    t0n = T0N
    return (setl(bx[0], 3, (t0n + Tn) // 2), setl(bx[1], 3, Tn - (t0n + Tn) // 2))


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
if SIDE:
    def _tr_side(x):
        if x is None:
            return None
        return (int(x[0]), _tr_side(x[1]), _tr_side(x[2]))
    t1 = _tr_side(SIDE.get('tree'))
L1 = leaves(t1, B0)
SLITS = []
if S1J:
    def _tms(a):
        return (int(a[0]), [int(a[1][0]), int(a[1][1])], {(0, 0): int(a[2][0]), (0, 1): int(a[2][1]), (1, 1): int(a[2][2])}, int(a[3]) + 64)
    L1 = []
    for _cf in S1J['coarse']:
        _bx = _cf['box']
        L1.append(([int(_bx[0][0]), int(_bx[0][1]), cs, 0], [int(_bx[1][0]), int(_bx[1][1]), sr, 0]))
        _od = {int(o_[0]): (_tms(o_[1]), _tms(o_[2])) for o_ in _cf['outs']}
        SLITS.append({s_: _od[s_] for s_ in OUTS})
    assert len(L1) == int(S1J['nC']), ('s1mod nC', len(L1), S1J['nC'])
    print('s1mod %s: %d coarse leaves (literals bumped +64), slab [%.5f, %.5f]' % (S1MOD, len(L1), SLO, SHI), flush=True)
if SIDE and not S1J:
    assert len(L1) == len(SIDE['leaves']), ('sidecar leaves', len(L1), len(SIDE['leaves']))
    for _i, _lf in enumerate(SIDE['leaves']):
        _b = _lf['box']
        assert [int(x) for x in _b[0]] == L1[_i][0][:3] and [int(x) for x in _b[1]] == L1[_i][1][:3], ('leaf box', _i)
        def _tmj(a):
            return (int(a[0]), [int(a[1]), int(a[2])], {(0, 0): int(a[3]), (0, 1): int(a[4]), (1, 1): int(a[5])}, int(a[6]))
        SLITS.append({s_: (_tmj(_lf['outs'][str(s_)][0]), _tmj(_lf['outs'][str(s_)][1])) for s_ in OUTS})
    print('sidecar %s: %d stage-1 leaves, s [%.5f, %.5f], Lean stage 1 %s' % (SIDEF[0].split('/')[-1], len(L1), SLO, SHI, S1MOD),
          flush=True)
print('record %s line %d root %s chart %s sigma %d slab [%.5f, %.5f] scales %s Tn/SC %.3f stage-1 leaves %d'
      % (RECF.split('/')[-1], LINE, d.get('root'), d.get('chart'), SIGMA, SLO, SHI, parts, Tn / SC, len(L1)), flush=True)

COARSEN = '--coarsen' in ARGV0 or '--coarsenprint' in ARGV0
if '--coarsen' in ARGV0:
    assert not SIDE and not N1T, '--coarsen: t85b records only'
    assert GEN or HUGEH or SCAN, '--coarsen Lean emission: --gen (hS1_PG) or --hugeH (MonoProd1.PG5HX.hS1_of_hS1X_PGH)'
GLITS = None


def _iabs(x):
    return -x if x < 0 else x


def _cdiv_up(x, dd):
    return -((-x) // dd)


def tshift2_py(a, o, h):
    c, l, Q, e = a
    c2 = c + (l[0] * o[0] + l[1] * o[1]) // SC + (Q[(0, 0)] * o[0] * o[0] + Q[(0, 1)] * o[0] * o[1] + Q[(1, 1)] * o[1] * o[1]) // (SC * SC)
    l2 = [l[0] + (2 * Q[(0, 0)] * o[0] + Q[(0, 1)] * o[1]) // SC, l[1] + (Q[(0, 1)] * o[0] + 2 * Q[(1, 1)] * o[1]) // SC]
    e2 = e + 2 + (_iabs(h[0]) // SC + 1) + (_iabs(h[1]) // SC + 1)
    return (c2, l2, {(0, 0): Q[(0, 0)], (0, 1): Q[(0, 1)], (1, 1): Q[(1, 1)]}, e2)


def tpdiff_py(a, b):
    return (a[0] - b[0], [a[1][0] - b[1][0], a[1][1] - b[1][1]], {p_: a[2][p_] - b[2][p_] for p_ in ((0, 0), (0, 1), (1, 1))}, 0)


def tmag2_py(a, h):
    c, l, Q, e = a
    lm = _iabs(l[0]) * h[0] + _iabs(l[1]) * h[1]
    qm = _iabs(Q[(0, 0)]) * h[0] * h[0] + (_iabs(Q[(0, 1)]) * h[0] + _iabs(Q[(1, 1)]) * h[1]) * h[1]
    return _iabs(c) + _cdiv_up(lm, SC) + _cdiv_up(qm, SC * SC) + e


def _tm2(a):
    c, l, Q, e = a
    return (c, [l[0] if len(l) > 0 else 0, l[1] if len(l) > 1 else 0],
            {(0, 0): Q.get((0, 0), 0), (0, 1): Q.get((0, 1), 0), (1, 1): Q.get((1, 1), 0)}, e)


if COARSEN:
    L1F, t1F = L1, t1
    LITSF = []
    for i_, b1_ in enumerate(L1F):
        o_ = [getd(b1_[0], 0) - pc[0], getd(b1_[0], 1) - pc[1]]
        hb_ = [getd(b1_[1], 0), getd(b1_[1], 1)]
        env_ = stage1_exact(o_, hb_, scales)
        if env_ is None:
            raise SystemExit('coarsen: fine stage-1 leaf %d fails' % i_)
        LITSF.append({s_: (_tm2((env_[s_][0][0], env_[s_][0][1], env_[s_][0][2], env_[s_][0][3] + MARGIN)),
                           _tm2((env_[s_][1][0], env_[s_][1][1], env_[s_][1][2], env_[s_][1][3] + MARGIN))) for s_ in OUTS})
    oG_ = [getd(B0[0], 0) - pc[0], getd(B0[0], 1) - pc[1]]
    hG_ = [getd(B0[1], 0), getd(B0[1], 1)]
    envG = stage1_exact(oG_, hG_, scales)
    if envG is None:
        raise SystemExit('coarsen: the whole-box stage-1 run fails (no coarse polynomial part)')
    GLITS = {}
    _rows = []
    for s_ in OUTS:
        prt = []
        for part in (0, 1):
            Gd = _tm2(envG[s_][part])
            G0 = (Gd[0], Gd[1], Gd[2], 0)
            need = 0
            for i_, b1_ in enumerate(L1F):
                Ls = tshift2_py(LITSF[i_][s_][part], [getd(B0[0], t) - getd(b1_[0], t) for t in range(2)], hG_)
                need = max(need, tmag2_py(tpdiff_py(Ls, G0), hG_) + Ls[3])
            prt.append((G0[0], G0[1], G0[2], need + MARGIN))
        GLITS[s_] = tuple(prt)
        cabs = abs(complex(GLITS[s_][0][0], GLITS[s_][1][0]))
        lin = (abs(GLITS[s_][0][1][0]) * hG_[0] + abs(GLITS[s_][0][1][1]) * hG_[1]) / SC + \
              (abs(GLITS[s_][1][1][0]) * hG_[0] + abs(GLITS[s_][1][1][1]) * hG_[1]) / SC
        eC = GLITS[s_][0][3] + GLITS[s_][1][3]
        eD = envG[s_][0][3] + envG[s_][1][3]
        eF = max(LITSF[i_][s_][0][3] + LITSF[i_][s_][1][3] for i_ in range(len(L1F)))
        _rows.append((s_, cabs, lin, eC, eD, eF))
    print('COARSEN %d fine leaves -> 1 coarse leaf; per slot |c|, linear width, remainder coarse-certified / direct whole-box / max fine'
          % len(L1F), flush=True)
    for (s_, cabs, lin, eC, eD, eF) in _rows:
        print('  slot %3d |c| %.3e  lin %.3e (%.2f%%)  rem coarse %.3e (%.3f%%)  direct %.3e (%.3f%%)  fine-max %.3e (%.3f%%)'
              % (s_, cabs / SC, lin / SC, lin / cabs * 100 if cabs else 0,
                 eC / SC, eC / cabs * 100 if cabs else 0, eD / SC, eD / cabs * 100 if cabs else 0, eF / SC,
                 eF / cabs * 100 if cabs else 0), flush=True)
    if '--coarsenprint' in ARGV0:
        sys.exit(0)
    L1 = [B0]
    t1 = None
if TAIL2:
    T2REST = set([8, 9, 10] + [k_ for k_, _ in T2CS])
    assert not (set(OUTS) & T2REST), ('--tail2: literal slots overlap the rest slots', sorted(set(OUTS) & T2REST))
    _rd2 = set()
    for st_ in T2STEPS:
        if st_['kind'] == 'ce':
            _tvars(st_['x'], _rd2)
        else:
            _rd2.add(int(st_['x']))
    _rd2 |= set(a_ // 4 for cl_ in T2FM for a_ in cl_)
    _bad2 = sorted(v_ for v_ in _rd2 if v_ < T2N1 and v_ not in T2REST and v_ not in OUTS)
    assert not _bad2, ('--tail2: the tail / formula reads slots below n1 that are neither literals nor rest slots (readsOK fails)', _bad2)
    _NM2 = {int(v_): k_ for k_, v_ in TAIL2.get('names', {}).items()}
    print('tail2 %s: n1 %d, %d steps, mreq2 %d, formula clauses %d, literal slots %s, rest constants %s'
          % (TAIL2F[0].split('/')[-1], T2N1, len(T2STEPS), MREQ2, len(T2FM), OUTS, T2CS), flush=True)

    def tail2_ok(lits, h1, b2):
        hb = [getd(b2[1], t) for t in range(3)]
        X = M.Ctx(3, hb)
        env = {s_: M.tcst(0, 0, 3) for s_ in range(T2N1)}
        for s_ in OUTS:
            env[s_] = lit_ball(lits[s_], h1, 3)
        env[8] = _s8(b2, 3)
        env[9] = ((-HALF, [0, 0, 0], {p: 0 for p in T.pairs(3)}, 1), (OMGN, [0, 0, 0], {p: 0 for p in T.pairs(3)}, 1))
        env[10] = ((-HALF, [0, 0, 0], {p: 0 for p in T.pairs(3)}, 1), (-OMGN, [0, 0, 0], {p: 0 for p in T.pairs(3)}, 1))
        for k_, v_ in T2CS:
            env[k_] = M.tcst(v_, 0, 3)
        env, npz = run3P(T2STEPS, env, X)
        bad = [T2N1 + j_ for j_ in range(MREQ2) if env.get(T2N1 + j_) is None]
        ok = (not bad) and fmOKP(env, T2FM, hb)
        if not ok and '--dbg' in ARGV0:
            if bad:
                print('    s-leaf c %d h %d: %d invalid tail slots, first %d (%s)' % (getd(b2[0], 2), getd(b2[1], 2), len(bad), bad[0],
                      _NM2.get(bad[0], '')), flush=True)
            else:
                fa = [a_ for a_ in T2FM[0] if env.get(a_ // 4) is None or not M.atomOK(env, a_, hb)]
                print('    s-leaf c %d h %d: formula atoms failing %d, e.g. %s' % (getd(b2[0], 2), getd(b2[1], 2), len(fa),
                      [(a_, _NM2.get(a_ // 4, '')) for a_ in fa[:4]]), flush=True)
        return ok
LITS, T2, BT, BU, T3, T4, RT = [], [], [], [], [], [], []
SGN = []
MIDS = {}
MIDL = []
FASTC = {}
WINC = {}
nfail = 0
stats = {'om_leaves': 0, 't_leaves': 0, 'u_leaves': 0}
for i, b1 in enumerate(L1):
    o = [getd(b1[0], 0) - pc[0], getd(b1[0], 1) - pc[1]]
    hb = [getd(b1[1], 0), getd(b1[1], 1)]
    env = 'side' if (SIDE or COARSEN) else (P3L.stage1_lits(d, SIGMA, prog, o, hb, scales, MARGIN, huge=HUGE,
                                                            sball=(getd(b1[0], 2), getd(b1[1], 2)), slots=OUTS)
                                            if TM3 else stage1_exact(o, hb, scales))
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
        SGN.append([])
        continue
    lits = env if TM3 else SLITS[i] if SIDE else GLITS if COARSEN else {s_: ((env[s_][0][0], env[s_][0][1], env[s_][0][2], env[s_][0][3] + MARGIN),
                                       (env[s_][1][0], env[s_][1][1], env[s_][1][2], env[s_][1][3] + MARGIN)) for s_ in OUTS}
    if NOISE and not (TM3 or SIDE or COARSEN):
        _hb14 = [hb[0], hb[1]] + [SC] * 12
        if NKEEP:
            lits = {s_: (_foldlitK(env[s_][0], _hb14, NKEEP), _foldlitK(env[s_][1], _hb14, NKEEP)) for s_ in OUTS}
        else:
            lits = {s_: (_foldlit(env[s_][0], _hb14), _foldlit(env[s_][1], _hb14)) for s_ in OUTS}
    LITS.append(lits)
    if S1ONLY and TAIL2:
        t2, f2 = adaptive(b1, lambda bx, lits=lits, hb=hb: tail2_ok(lits, hb, bx), [2], DMS)
        if f2:
            print('  stage-1 leaf %d: %d s-leaves fail the tail at depth %d (s in [%.5f, %.5f] .. [%.5f, %.5f])' % (
                i, len(f2), DMS, (getd(f2[0][0], 2) - getd(f2[0][1], 2)) / SC, (getd(f2[0][0], 2) + getd(f2[0][1], 2)) / SC,
                (getd(f2[-1][0], 2) - getd(f2[-1][1], 2)) / SC, (getd(f2[-1][0], 2) + getd(f2[-1][1], 2)) / SC), flush=True)
            nfail += len(f2)
        T2.append(t2)
        stats['om_leaves'] += len(leaves(t2, b1))
        print('  stage-1 leaf %d: tail2 s-leaves %d' % (i, len(leaves(t2, b1))), flush=True)
        continue
    if S1ONLY or S1EXPORT:
        continue
    if N1T:
        SGN2 = {}

        def n1_ok(bx, lits=lits, hb=hb, SGN2=SGN2):
            sg = n1_signs(lits, hb, bx)
            if all(x is not None for x in sg):
                SGN2[tuple(map(tuple, bx))] = sg
                return True
            print('    s-leaf c %d h %d: N1 variants without a sign %s' % (getd(bx[0], 2), getd(bx[1], 2),
                  [v for v in range(8) if sg[v] is None]), flush=True)
            return False
        t2, f2 = adaptive(b1, n1_ok, [2], DMS)
        if f2:
            print('  stage-1 leaf %d: %d s-leaves without N1 signs at depth %d' % (i, len(f2), DMS))
            nfail += len(f2)
        T2.append(t2)
        L2 = leaves(t2, b1)
        stats['om_leaves'] += len(L2)
        SGN.append([SGN2.get(tuple(map(tuple, b2)), [None] * 8) for b2 in L2])
        for lst_ in (BT, BU, T3, T4, RT, MIDL):
            lst_.append([])
        print('  stage-1 leaf %d: N1 s-leaves %d' % (i, len(L2)), flush=True)
        continue
    RES2 = {}

    def s_ok(bx):
        if SEAM:
            ub_ = seam_ub(lits, hb, bx)
            if ub_ is None:
                print('    seam: the rcp of bm5 is refused on this box (bm5 model not bounded away from 0)', flush=True)
                return False
            if SEAMV is not None and not seam_ok(lits, hb, bx, -((-(SEAMV * SC).numerator) // (SEAMV * SC).denominator)):
                print('    seam: Re(sigma) bound %.9f exceeds --s1seam=%s on this box' % (ub_ / SC, SEAM[0].split('=', 1)[1]), flush=True)
                return False
            SEAMUB[tuple(map(tuple, bx))] = ub_
            RES2[tuple(map(tuple, bx))] = ([True] * NC, None, None, None, None)
            return True
        if TZ:
            okz = tz_pass(lits, hb, bx)
            if okz:
                RES2[tuple(map(tuple, bx))] = ([True] * NC, None, None, None, None)
            elif '--dbg' in ARGV0:
                print('    s-leaf c %d h %d: TZ tail fails' % (getd(bx[0], 2), getd(bx[1], 2)), flush=True)
            return okz
        rt = k1_pass(lits, hb, bx)
        rt = [rt[c] or (c not in SSET) for c in range(NC)]
        if all(rt):
            RES2[tuple(map(tuple, bx))] = (rt, None, None, None, None)
            return True
        QMAX = [int(a_.split('=')[1]) for a_ in ARGV0 if a_.startswith('--qmax=')]
        if QMAX and NC - sum(rt) > QMAX[0] and getd(bx[1], 2) * (2 ** DMS) > getd(b1[1], 2) + 2 ** DMS:
            print('    s-leaf c %d h %d: K1 %d/48 -> split s (qmax) fail %s' % (getd(bx[0], 2), getd(bx[1], 2), sum(rt),
                  [c for c in range(NC) if not rt[c]]), flush=True)
            return False
        _K1D = [int(a_.split('=')[1]) for a_ in ARGV0 if a_.startswith('--k1first=')]
        _KD = _K1D[0] if _K1D else DMS
        if ('--k1first' in ARGV0 or _K1D) and getd(bx[1], 2) * (2 ** _KD) > getd(b1[1], 2) + 2 ** _KD:
            print('    s-leaf c %d h %d: K1 %d/48 -> split s (k1first) fail %s' % (getd(bx[0], 2), getd(bx[1], 2), sum(rt),
                  [c for c in range(NC) if not rt[c]]), flush=True)
            return False
        fT, fU = masks(rt)
        bT = _tbox(bx)
        bU = _ubox(bx)
        if SPLIT:
            mids = partA(lits, hb, bx)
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
            if QPC:
                _cQ = [c for c in range(NC) if not rt[c]]

                def qf(by, fs_, mids=mids, _cQ=_cQ):
                    ok_ = q_ok_pc(lits, hb, mids, by, _cQ, 'T' if fs_ is fT else 'U')
                    if fs_ is fT and ok_:
                        FASTC[tuple(map(tuple, by))] = False
                    return ok_
            tdims = [3]
        else:
            qf = lambda by, fs_: q_ok(lits, hb, by, fs_)
            tdims = [3, 3, 3, 2]
        _QB = [int(a_.split('=')[1]) for a_ in ARGV0 if a_.startswith('--qbudget=')]
        _QB = _QB[0] if _QB else None
        _QBD = [a_.split('=', 1)[1] for a_ in ARGV0 if a_.startswith('--qbudgetd=')]
        if _QBD and _QB:
            _qb0, _qbr = (float(x_) for x_ in _QBD[0].split(','))
            _qsd = max(0, round(math.log2(max(1, getd(b1[1], 2)) / max(1, getd(bx[1], 2)))))
            _QB = max(1, min(_QB, int(_qb0 * _qbr ** _qsd)))
        def _winok(by):
            if TWIN and getd(by[0], 3) - getd(by[1], 3) > TWA and getd(by[0], 3) + getd(by[1], 3) <= TWB:
                WINC[tuple(map(tuple, by))] = True
                return True
            return False
        t3, f3 = adaptive(bT, lambda by: _winok(by) or qf(by, fT), tdims, DMQ, _QB)
        if f3:
            _bh = BUDGET_HIT[0]
            print('    s-leaf c %d h %d: K1 %d/48, t-tree FAIL %d (e.g. t in [%.4g, %.4g])%s Q cases %s' % (
                getd(bx[0], 2), getd(bx[1], 2), sum(rt), len(f3), (getd(f3[0][0], 3) - getd(f3[0][1], 3)) / SC,
                (getd(f3[0][0], 3) + getd(f3[0][1], 3)) / SC, ' [qbudget exceeded: whole range counted as one failure]'
                if _bh else '', [c for c in range(NC) if not rt[c]]), flush=True)
            BUDGET_HIT[0] = 0
            if SPLIT:
                _failw('t', f3, fT, lits, hb, mids)
            return False
        t4, f4 = (None, []) if TMAX else adaptive(bU, lambda by: qf(by, fU), tdims, DMQ, _QB)
        if f4:
            print('    s-leaf c %d h %d: K1 %d/48, t-tree ok %d leaves, u-tree FAIL %d (u in [%.4g, %.4g] .. [%.4g, %.4g]; u ~ SC/t)' % (
                getd(bx[0], 2), getd(bx[1], 2), sum(rt), len(leaves(t3, bT)), len(f4),
                (getd(f4[0][0], 3) - getd(f4[0][1], 3)) / SC, (getd(f4[0][0], 3) + getd(f4[0][1], 3)) / SC,
                (getd(f4[-1][0], 3) - getd(f4[-1][1], 3)) / SC, (getd(f4[-1][0], 3) + getd(f4[-1][1], 3)) / SC), flush=True)
            if SPLIT:
                _failw('u', f4, fU, lits, hb, mids)
            return False
        print('    s-leaf c %d h %d: K1 %d/48, t-leaves %d, u-leaves %d' % (
            getd(bx[0], 2), getd(bx[1], 2), sum(rt), len(leaves(t3, bT)), len(leaves(t4, bU))), flush=True)
        RES2[tuple(map(tuple, bx))] = (rt, bT, bU, t3, t4)
        return True
    if BDF and bd_ok(lits, hb, b1):
        BDL.add(i)
        t2, f2 = None, []
        print('  stage-1 leaf %d: BlockDead (Im(bm5 / bm1) excludes 0 on the leaf): no K1 / Q trees' % i, flush=True)
    else:
        if '--failfast' in ARGV0:
            def _s_ok_ff(bx, _b1=b1):
                r_ = s_ok(bx)
                if not r_ and getd(bx[1], 2) * (2 ** DMS) <= getd(_b1[1], 2) + 2 ** DMS:
                    print('FAILFAST: stage-1 leaf %d, s-leaf c %d h %d fails at the max s-depth %d: verdict FAIL, exit 2'
                          % (i, getd(bx[0], 2), getd(bx[1], 2), DMS), flush=True)
                    sys.exit(2)
                return r_
            t2, f2 = adaptive(b1, _s_ok_ff, [2], DMS)
        else:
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
            bT = _tbox(b2)
            bU = _ubox(b2)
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
if S1EXPORT:
    _fl = [i_ for i_ in range(len(L1)) if LITS[i_] is None]
    if _fl and not FORCE:
        print('s1export: %d of %d stage-1 leaves FAIL (e.g. %s): no sidecar written (--force writes the passing ones)' % (len(_fl), len(L1), _fl[:8]), flush=True)
        sys.exit(2)

    def _tmx(a):
        c_, l_, Q_, e_ = a
        return [int(c_), int(l_[0]), int(l_[1]), int(Q_[(0, 0)]), int(Q_[(0, 1)]), int(Q_[(1, 1)]), int(e_)]

    def _trj(t_):
        return None if t_ is None else [t_[0], _trj(t_[1]), _trj(t_[2])]
    _rows = []
    _rel = {s_: [0.0, 0.0] for s_ in OUTS}
    for i_, b_ in enumerate(L1):
        if LITS[i_] is None:
            continue
        _h = [getd(b_[1], 0), getd(b_[1], 1)] + [SC] * len(NKEEP)
        if NKEEP:
            _kk = 2 + len(NKEEP)
            _rows.append({'box': [[getd(b_[0], 0), getd(b_[0], 1)] + [0] * len(NKEEP), list(_h)],
                          'lits': {str(s_): [[int(LITS[i_][s_][r_][0])] + [int(x_) for x_ in LITS[i_][s_][r_][1]]
                                             + [int(LITS[i_][s_][r_][2][(p_, q_)]) for p_ in range(_kk) for q_ in range(p_, _kk)]
                                             + [int(LITS[i_][s_][r_][3])] for r_ in (0, 1)] for s_ in OUTS}})
            for s_ in OUTS:
                _re, _im = LITS[i_][s_]
                _ca = math.hypot(_re[0], _im[0])
                _w = 0
                for _p in (_re, _im):
                    _w += (sum(abs(_p[1][k_]) * _h[k_] for k_ in range(_kk)) / SC
                           + sum(abs(_p[2][(p_, q_)]) * _h[p_] * _h[q_] for p_ in range(_kk) for q_ in range(p_, _kk)) / SC ** 2 + _p[3])
                _rel[s_][0] = max(_rel[s_][0], (_re[3] + _im[3]) / _ca if _ca else float('inf'))
                _rel[s_][1] = max(_rel[s_][1], _w / _ca if _ca else float('inf'))
            continue
        _rows.append({'box': [[getd(b_[0], 0), getd(b_[0], 1)], [_h[0], _h[1]]],
                      'lits': {str(s_): [_tmx(LITS[i_][s_][0]), _tmx(LITS[i_][s_][1])] for s_ in OUTS}})
        for s_ in OUTS:
            _re, _im = LITS[i_][s_]
            _ca = math.hypot(_re[0], _im[0])
            _w = 0
            for _p in (_re, _im):
                _w += (abs(_p[1][0]) * _h[0] + abs(_p[1][1]) * _h[1]) / SC + (abs(_p[2][(0, 0)]) * _h[0] ** 2 + abs(_p[2][(0, 1)]) * _h[0] * _h[1]
                                                                            + abs(_p[2][(1, 1)]) * _h[1] ** 2) / SC ** 2 + _p[3]
            _e = _re[3] + _im[3]
            _rel[s_][0] = max(_rel[s_][0], _e / _ca if _ca else float('inf'))
            _rel[s_][1] = max(_rel[s_][1], _w / _ca if _ca else float('inf'))
    _sc_out = {'format': 'b', 'kL': 2 + len(NKEEP), 'noise_keep': NKEEP, 'src': 'minkA gen_k1cross_v13 --s1export', 'record': RECF, 'line': LINE, 'sigma': SIGMA,
               'program': PROGJ, 'conj': int(CONJ), 'chart': d.get('chart'), 'root': d.get('root'), 'pc': pc, 'h': hrec, 'F1': F1, 'margin': MARGIN,
               'kg_scales_e': parts, 'kg_scales': scales, 'r5hf': R5HF, 'slots': OUTS, 'tree': _trj(t1),
               'sc': cs, 'sr': sr, 's_lo': SLO, 's_hi': SHI, 'nC': len(_rows), 'stage1': _rows}
    open(S1EXPORT, 'w').write(json.dumps(_sc_out) + '\n')
    print('s1export: wrote %s (%d stage-1 leaves, slots %s, F1 %d, KG scales e %s)' % (S1EXPORT, len(_rows), OUTS, F1, parts), flush=True)
    print('s1export: per slot max remainder / |c| and max total width / |c| over the leaves:', flush=True)
    for s_ in OUTS:
        print('  slot %3d  rem %.3e  width %.3e' % (s_, _rel[s_][0], _rel[s_][1]), flush=True)
    sys.exit(0)
NFAST = 0
if SPLIT and not (S1ONLY or S1EXPORT):
    for i_ in range(len(L1)):
        if LITS[i_] is None:
            continue
        for j_ in range(len(BT[i_])):
            for lb_ in leaves(T3[i_][j_], BT[i_][j_]):
                NFAST += 1 if FASTC.get(tuple(map(tuple, lb_)), False) else 0
NNOQ = sum(1 for rl in RT for rt in rl if rt and all(rt))
if AUDIT:
    for _k in sorted(AUD):
        _v = AUD[_k]
        print('AUDIT %s slot %d: |c| max %.3e min %.3e, e/|c| max %.3e, calls %d%s' % (_k[0], _k[1], _v[0], _v[1], _v[2], _v[3],
              ('  <-- rcp arg > 2^30' if _k[0] == 'rcp' and _v[0] > 2 ** 30 else '') + ('  <-- sqrt arg < 2^-20' if _k[0] == 'sqrt' and _v[1] < 2 ** -20 else '')), flush=True)
print('TOTAL stage-1 %d, omega s-leaves %d (no-Q %d), Q t-leaves %d (fast %d), u-leaves %d, failures %d'
      % (len(L1), stats['om_leaves'], NNOQ, stats['t_leaves'], NFAST, stats['u_leaves'], nfail))
if SCAN:
    sys.exit(2 if nfail else 0)
if nfail and not FORCE:
    sys.exit(2)
if HUGEH:
    assert SPLIT or S1ONLY, '--hugeH Lean emission targets JK2Red.K1H2.restBoxKillAll_K1crossLGP2SH2_PGH (needs --split)'
    assert '.' in ATQ, '--hugeH: pass the full instance name, e.g. JK2Red.R5htHV1.atqR5htHV1'


def li(x):
    return '(%d)' % x if x < 0 else str(x)


COMPACT = '--compact' in ARGV0
NCDEFS = '--computable' not in ARGV0


def _kit4_write(path, txt):
    import os as _os4
    if '--s1fast' in ARGV0:
        import re as _rfp
        _nall = len(_rfp.findall(r'theorem s1_\d+ : MinkALeaf\.Noise\.stage1P2N ', txt))
        txt, _nfp = _rfp.subn(r'(theorem s1_\d+ : MinkALeaf\.Noise\.stage1P2N [^\n]*\n[^\n]*= true) := by decide \+kernel\n',
                              r'\1 :=\n  FastEval1h1.S1P2N.stage1P2N_of_fast (by decide +kernel)\n', txt)
        assert _nfp == _nall, ('--s1fast noise: stage1P2N decides rewritten', _nfp, _nall)
        if _nfp:
            assert txt.startswith('import '), '--s1fast noise: module must start with an import line'
            txt = 'import FastEval1h1.S1P2N\n' + txt
            print('s1fast noise: %d stage-1 decides via FastEval1h1.S1P2N.stage1P2N_of_fast (import FastEval1h1.S1P2N)' % _nfp, flush=True)
    if _os4.path.exists(path) and open(path).read() != txt and '--overwrite' not in ARGV0:
        raise SystemExit('KIT RULE 4: %s exists with different content; re-emissions need a FRESH module name '
                         '(--overwrite only for a module that was never built)' % path)
    open(path, 'w').write(txt)


def _ncdefs(txt):
    import re as _rnc
    return _rnc.sub(r'(?m)^def ', 'noncomputable def ', txt) if NCDEFS else txt


def tm_text(a):
    c, l, Q, e = a
    if NKEEP:
        kk_ = len(l)
        return '(tmLc %d %s [%s] [%s] %s)' % (kk_, li(c), ', '.join(li(x_) for x_ in l),
                                             ', '.join(li(Q[(p_, q_)]) for p_ in range(kk_) for q_ in range(p_, kk_)), li(e))
    if COMPACT and NOISE:
        return '(tmLc 14 %s [%s, %s] [%s, %s, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, %s] %s)' % (li(c), li(l[0]), li(l[1]), li(Q[(0, 0)]), li(Q[(0, 1)]), li(Q[(1, 1)]), li(e))
    if COMPACT:
        return '(tmLc 2 %s [%s, %s] [%s, %s, %s] %s)' % (li(c), li(l[0]), li(l[1]), li(Q[(0, 0)]), li(Q[(0, 1)]), li(Q[(1, 1)]), li(e))
    return ('(⟨%s, fun t => if t = 0 then %s else if t = 1 then %s else 0, fun s t => if s = 0 ∧ t = 0 then %s else '
            'if s = 0 ∧ t = 1 then %s else if s = 1 ∧ t = 1 then %s else 0, %s⟩ : TM)'
            % (li(c), li(l[0]), li(l[1]), li(Q[(0, 0)]), li(Q[(0, 1)]), li(Q[(1, 1)]), li(e)))


def _zz(v):
    return 2 * v if v >= 0 else -2 * v - 1


PACKLEAF = '--packleaf' in ARGV0
HOIST = '--hoist' in ARGV0
GROUP = '--group' in ARGV0
FAST = '--fast' in ARGV0


def _packw(digs, w):
    B = 0
    for i_, v in enumerate(digs):
        assert _zz(v).bit_length() <= w
        B |= _zz(v) << (w * i_)
    return B


def _pack(digs):
    w = max([1] + [_zz(v).bit_length() for v in digs])
    B = 0
    for i_, v in enumerate(digs):
        B |= _zz(v) << (w * i_)
    return B, w


def _tm2digs(a):
    c, l, Q, e = a
    return [c, l[0], l[1], Q[(0, 0)], Q[(0, 1)], Q[(1, 1)], e]


def _tm3digs(a):
    c, l, Q, e = a
    return [c, l[0], l[1], l[2], Q[(0, 0)], Q[(0, 1)], Q[(0, 2)], Q[(1, 1)], Q[(1, 2)], Q[(2, 2)], e]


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
Lsrc = []
A = Lsrc.append
if S1ONLY:
    assert not (SIDE or COARSEN or TM3) and (ROT or not HUGEH) and not (ROT and (TAIL2 or PROGLN)) and not (R5HF and (ROT or TAIL2 or PROGLN)), \
        '--s1only: plain / hugeT t85b stage 1 (hS1_PG_raw), or --rot [--hugeH] (hS1_PGR / hS1_PGHR with <ATQ>; no --tail2 / --prog)'
    if nfail:
        sys.exit(2)
    _PRG = ('%s.ps' % ATQ) if (ROT or NOISE or R5HF) else (PROGLN or ('%s.ps' % ATQ))
    _SIG = 'true' if SIGMA else 'false'
    _HG = 'true' if HUGE else 'false'
    _B1 = '((leafBoxes t1 B0).getD %d ([], []))'
    _S = ['import MinkACoreK1Stage2GenV1'] + (['import MinkACoreK1RestCV1'] if TAIL2 else []) + (['import MinkAPackV1'] if PACKED else []) + (['import MinkALitV1'] if ('--compact' in ARGV0 and not NKEEP and not any(a_ == '--import=MinkALitV1' for a_ in ARGV0)) else []) + \
        (['import FastEval1.S2X3Eq'] if FAST else []) + \
        ['import %s' % m_ for m_ in [a_.split('=', 1)[1] for a_ in ARGV0 if a_.startswith('--import=')]] + ['',
        'set_option autoImplicit false', 'set_option maxRecDepth 100000', '',
        '/-! # %s (minkA, gen_k1cross_v13 --s1only): STAGE 1 ONLY on the t85b tight record %s line %d, lift sigma = %d, s-slab' % (NS, RECF.split('/')[-1], LINE, SIGMA),
        '[%.6f, %.6f], program `%s`, literal slots %s. `hS1` is `MinkA.CoreK1.R5.hS1_PG_raw` (register conjunct `PvRaw`: plain root,' % (SLO, SHI, _PRG, OUTS),
        'facts, `val = sem prog 24 rv`); stage 2 is the caller\'s (e.g. `MinkA.CoreK1.R5.stage2_of_hS1`). Standard axioms only. -/', '',
        'namespace %s' % NS, '', 'open HA1.GK HA1.GK.TM2 L8B.F1.Iv MinkALeaf MinkA.CoreK1.R5 RCF2.EC', '',
        'def dP : RG.Eng.PCert where',
        '  pc := fun t => if t = 0 then %s else %s' % (li(pc[0]), li(pc[1])),
        '  h := fun t => if t = 0 then %s else %s' % (li(hrec[0]), li(hrec[1])),
        '  P := fun a => ' + ite([poly_text(q_) for q_ in [[(int(a), int(b), int(c)) for (a, b, c) in poly] for poly in d['P']]], 'a', '[]'),
        '  rR := fun j => ' + ite([li(x) for x in rR], 'j'),
        '  rI := fun j => ' + ite([li(x) for x in rI], 'j'), '',
        'def sc : Int × Int × Int := (%d, %d, %d)' % tuple(scales),
        'def B0 : BoxL := %s' % box_text(B0),
        'def t1 : Tr := %s' % tr_text(t1), '', 'set_option maxHeartbeats 0 in']
    if PACKED and PACKLEAF and not NOISE:
        _rw = [sum([_tm2digs(LITS[i_][s_][0]) + _tm2digs(LITS[i_][s_][1]) for s_ in OUTS], []) for i_ in range(len(L1))]
        _PW = max(_pack(r_)[1] for r_ in _rw)
        _S += ['def PBoL : List Nat := [%s]' % ', '.join(str(_packw(r_, _PW)) for r_ in _rw), 'def PWo : Nat := %d' % _PW,
               'noncomputable def outsOf (i : Nat) : List (Nat × CTM) := MinkA.Pack.outsP2 (PBoL.getD i 0) PWo [%s] 0' % ', '.join(str(x) for x in OUTS)]
    elif PACKED and not NOISE:
        _dg = []
        for i_ in range(len(L1)):
            for s_ in OUTS:
                _dg += _tm2digs(LITS[i_][s_][0]) + _tm2digs(LITS[i_][s_][1])
        _PB, _PW = _pack(_dg)
        _S += ['def PBo : Nat := %d' % _PB, 'def PWo : Nat := %d' % _PW,
               'noncomputable def outsOf (i : Nat) : List (Nat × CTM) := MinkA.Pack.outsP2 PBo PWo [%s] (i * %d)' % (', '.join(str(x) for x in OUTS), len(OUTS) * 14)]
    else:
        _rows = ['  [' + ',\n   '.join('(%d, (%s,\n     %s))' % (s_, tm_text(LITS[i_][s_][0]), tm_text(LITS[i_][s_][1])) for s_ in OUTS) + ']'
                 for i_ in range(len(L1))]
        _S += ['noncomputable def outsL : List (List (Nat × CTM)) := [\n' + ',\n'.join(_rows) + ']',
               'noncomputable def outsOf (i : Nat) : List (Nat × CTM) := outsL.getD i []']
    _S += ['', 'theorem len1 : (leafBoxes t1 B0).length = %d := by rfl' % len(L1), '']
    for i_ in range(len(L1)):
        _S += ['set_option maxHeartbeats 0 in',
               'theorem s1_%d : Rcp2.stage1P2 %s (RCF2.EP.dS dP %s) 2 (oOf (kdOfP (RCF2.EP.dS dP %s)) %s) (hbOf %s) (rest1K1 sc %s) 24'
               % (i_, _HG, _SIG, _SIG, _B1 % i_, _B1 % i_, _B1 % i_),
               '    %s (outsOf %d) = true := by decide +kernel' % (_PRG, i_), '']
    _S += ['theorem hok1 : ∀ i < (leafBoxes t1 B0).length,',
           '    Rcp2.stage1P2 %s (RCF2.EP.dS dP %s) 2 (oOf (kdOfP (RCF2.EP.dS dP %s)) ((leafBoxes t1 B0).getD i ([], [])))' % (_HG, _SIG, _SIG),
           '      (hbOf ((leafBoxes t1 B0).getD i ([], []))) (rest1K1 sc ((leafBoxes t1 B0).getD i ([], []))) 24',
           '      %s (outsOf i) = true := by' % _PRG, '  intro i hi', '  rw [len1] at hi', '  interval_cases i',
           ] + ['  · exact s1_%d' % i_ for i_ in range(len(L1))] + ['',
           '/-- **stage 1 of this (record, lift, slab)** for the caller\'s stage 2 (`stage2_of_hS1 (PvRaw %s sc) ..`) -/' % _PRG,
           'theorem hS1 (c : RG.Eng.Cert) (hc : c.huge = %s) (hT : RG.Eng.TightOK c dP) (hnd : RG.Eng.ndOK c = true)' % _HG,
           '    (hpos : ∀ r2 r3 : ℝ, c.prect.memR r2 r3 → 0 < r2 ∧ 0 < r3) (Rg : Set RG.GPt)',
           '    (hRg : ∀ p ∈ Rg, ∃ r : ℝ, 0 < r ∧ p.2.2.2.2 = (r : ℂ)) :',
           '    ∀ p ∈ RCF2.EP.cellGPP c dP %s B0 chartK1 Rg, GBCore.EndFactsGP p →' % _SIG,
           '      ∃ i < (leafBoxes t1 B0).length, ∃ (val : Nat → ℂ) (x : Nat → ℝ),',
           '        InBoxL 3 ((leafBoxes t1 B0).getD i ([], [])) x ∧ 0 < x 2 ∧ p.2.2.2.2 = (((x 2) ^ 2 : ℝ) : ℂ) ∧',
           '        (∀ sL ∈ outsOf i, cmemT 2 sL.2',
           '          (fun d => x d - ((((leafBoxes t1 B0).getD i ([], [])).1.getD d 0 : Int) : ℝ) / ((SC : Int) : ℝ)) (val sL.1)) ∧',
           '        PvRaw %s sc val p :=' % _PRG,
           '  hS1_PG_raw %s c dP %s hT sc hnd hpos t1 B0 outsOf Rg hRg (by rw [hc]; exact hok1)' % (_PRG, _SIG), '',
           'theorem hnoR : ∀ i < (leafBoxes t1 B0).length, ∀ sL ∈ outsOf i, sL.1 ≠ 8 ∧ sL.1 ≠ 9 ∧ sL.1 ≠ 10 ∧ sL.1 ≠ 12 := by',
           '  intro i hi', '  rw [len1] at hi', '  interval_cases i <;> decide', '',
           ]
    if TAIL2:
        _B2 = '((leafBoxes (t2Of %d) %s).getD %d ([], []))'
        _MR = MREQ2
        _S += ['', '/-! ## stage 2 (gen_k1cross_v13 --tail2): tail `%s` (n1 = %d, %d steps, first %d valid), formulas `[%s]`,' % (T2LEAN, T2N1, len(T2STEPS), _MR, T2FS),
               'rest slots 8 (s), 9 / 10 (omega), constants %s; per stage-1 leaf an s-tree (dim 2). -/' % T2CS, '',
               'def CS : List (Nat × Int) := [%s]' % ', '.join('(%d, %s)' % (k_, li(v_)) for k_, v_ in T2CS),
               'def TAIL : List Step3 := %s.map Step3.base' % T2LEAN,
               'def FS : List (List (List Nat)) := [%s]' % T2FS,
               'set_option maxHeartbeats 0 in',
               'def t2L : List Tr := [%s]' % ', '.join(tr_text(t_) for t_ in T2),
               'def t2Of (i : Nat) : Tr := t2L.getD i Tr.lf', '',
               'theorem hnoR2 : ∀ i < (leafBoxes t1 B0).length, ∀ sL ∈ outsOf i, isRC CS sL.1 = false := by',
               '  intro i hi', '  rw [len1] at hi', '  interval_cases i <;> decide', '']
        for i_ in range(len(L1)):
            _L2 = leaves(T2[i_], L1[i_])
            _S += ['theorem len2_%d : (leafBoxes (t2Of %d) %s).length = %d := by rfl' % (i_, i_, _B1 % i_, len(_L2))]
            for j_ in range(len(_L2)):
                _b2 = _B2 % (i_, _B1 % i_, j_)
                _S += ['theorem s01_%d_%d : sameK 2 %s %s = true := by decide +kernel' % (i_, j_, _B1 % i_, _b2),
                       'set_option maxHeartbeats 0 in',
                       'theorem s2_%d_%d : stage2P 3 (hbOf %s) (outsOf %d) (isRC CS) (env2C CS %s) %d TAIL FS %d = true := %s'
                       % (i_, j_, _b2, i_, _b2, T2N1, _MR, '' if FAST else 'by'),
                       '  FastEval1.S2F3.stage2P_of_fast (by decide +kernel)' if FAST else '  decide +kernel']
        _B2T = '((leafBoxes (t2Of i) ((leafBoxes t1 B0).getD i ([], []))).getD j ([], []))'
        _S += ['', 'theorem hok2 : ∀ i < (leafBoxes t1 B0).length, ∀ j < (leafBoxes (t2Of i) ((leafBoxes t1 B0).getD i ([], []))).length,',
               '    stage2P 3 (hbOf %s) (outsOf i) (isRC CS) (env2C CS %s) %d TAIL FS %d = true ∧' % (_B2T, _B2T, T2N1, _MR),
               '    sameK 2 ((leafBoxes t1 B0).getD i ([], [])) %s = true := by' % _B2T,
               '  intro i hi', '  rw [len1] at hi', '  interval_cases i']
        for i_ in range(len(L1)):
            _L2 = leaves(T2[i_], L1[i_])
            _S += ['  · intro j hj', '    rw [len2_%d] at hj' % i_, '    interval_cases j']
            _S += ['    · exact ⟨s2_%d_%d, s01_%d_%d⟩' % (i_, j_, i_, j_) for j_ in range(len(_L2))]
        _S += ['', '/-- **stage 1 + stage 2 of this (record, lift, slab)**: every point of the cell set with the end facts has the',
               'register conjunct `PvRaw`, `s > 0` with `rK = s^2`, every formula of `FS` at the tail values (rest slots `restvC CS s`,',
               'the others from `val`) and the facts of the first %d tail steps. -/' % _MR,
               'theorem hub2 (c : RG.Eng.Cert) (hc : c.huge = %s) (hT : RG.Eng.TightOK c dP) (hnd : RG.Eng.ndOK c = true)' % _HG,
               '    (hpos : ∀ r2 r3 : ℝ, c.prect.memR r2 r3 → 0 < r2 ∧ 0 < r3) (Rg : Set RG.GPt)',
               '    (hRg : ∀ p ∈ Rg, ∃ r : ℝ, 0 < r ∧ p.2.2.2.2 = (r : ℂ)) :',
               '    ∀ p ∈ RCF2.EP.cellGPP c dP %s B0 chartK1 Rg, GBCore.EndFactsGP p →' % _SIG,
               '      ∃ (val : Nat → ℂ) (s : ℝ), PvRaw %s sc val p ∧ 0 < s ∧ p.2.2.2.2 = ((s ^ 2 : ℝ) : ℂ) ∧' % _PRG,
               '        (∀ f ∈ FS, fmSem (sem3 TAIL %d (fun j => if isRC CS j = true then restvC CS s j else val j)) f) ∧' % T2N1,
               '        facts3 (TAIL.take %d) %d (fun j => if isRC CS j = true then restvC CS s j else val j) :=' % (_MR, T2N1),
               '  stage2_of_hS1 (PvRaw %s sc) (RCF2.EP.cellGPP c dP %s B0 chartK1 Rg) (leafBoxes t1 B0).length' % (_PRG, _SIG),
               '    (fun i => (leafBoxes t1 B0).getD i ([], [])) outsOf t2Of (isRC CS) (env2C CS) (restvC CS) %d TAIL FS %d' % (T2N1, _MR),
               '    (hS1 c hc hT hnd hpos Rg hRg) hnoR2 (hrestmemC CS) hok2', '']
    _S += ['end %s' % NS, '', '#print axioms %s.%s' % (NS, 'hub2' if TAIL2 else 'hS1')]
    _t1 = '\n'.join(_S) + '\n'
    if ROT:
        _t1 = _t1.replace('import MinkACoreK1Stage2GenV1\n', 'import MinkACoreK1Stage2GenV1\nimport MPBR.StageR\n', 1)
        _nst = _t1.count('Rcp2.stage1P2 %s ' % _HG)
        assert _nst == len(L1) + 1, ('--s1only --rot: stage1P2 occurrences', _nst, len(L1))
        _t1 = _t1.replace('Rcp2.stage1P2 %s ' % _HG, 'MPBR.StageR.stage1P2R %s ' % ('false' if HUGEH else _HG))
        for _o, _n in (('(hT : RG.Eng.TightOK c dP)', '(hT : MPBR.TightR.TightOKR c dP)'),
                       ('(hpos : ∀ r2 r3 : ℝ, c.prect.memR r2 r3 → 0 < r2 ∧ 0 < r3)',
                        '(hpos : ∀ r2 r3 : ℝ, c.prect.memR (RGC1H4.EngR.sOf r2 r3) (RGC1H4.EngR.dOf r2 r3) → 0 < r2 ∧ 0 < r3)'),
                       ('RCF2.EP.cellGPP c dP', 'MPBR.StageR.cellGPPR c dP'),
                       ('PvRaw %s sc val p :=' % _PRG,
                        ('val 86 = RCF2.KGp p ∧ val 91 = RCF2.Ap p ∧ val 92 = RCF2.Bp p ∧ val 54 = p.1.bm5 ∧\n        RCF2.a2p p ^ 2 = val 2 ^ 2 :='
                         if HUGEH else
                         'val 86 = RCF2.KGp p ∧ val 91 = RCF2.Ap p ∧ val 92 = RCF2.Bp p ∧ val 54 = p.1.bm5 ∧\n        val 50 = p.1.bm1 ∧ val 51 = p.1.bm2 ∧ '
                         'val 52 = p.1.bm3 ∧ val 93 = RCF2.Ebkp p ∧ RCF2.a2p p ^ 2 = val 2 ^ 2 :=')),
                       ('hS1_PG_raw %s c dP %s hT sc hnd hpos t1 B0 outsOf Rg hRg (by rw [hc]; exact hok1)' % (_PRG, _SIG),
                        ('MPBR.StageR.hS1_PGHR %s c hc dP %s hT sc hnd hpos t1 B0 outsOf Rg hRg hok1' % (ATQ, _SIG)) if HUGEH else
                        ('MPBR.StageR.hS1_PGR %s c dP %s hT sc hnd hpos t1 B0 outsOf Rg hRg (by rw [hc]; exact hok1)' % (ATQ, _SIG))),
                       ('`hS1` is `MinkA.CoreK1.R5.hS1_PG_raw` (register conjunct `PvRaw`: plain root,',
                        '`hS1` is `%s` on the ROTATED record (registers as stated; plain root,' % ('MPBR.StageR.hS1_PGHR' if HUGEH else 'MPBR.StageR.hS1_PGR'))):
            if _t1.count(_o) != 1:
                raise SystemExit('--s1only --rot rewrite: %r found %d times' % (_o, _t1.count(_o)))
            _t1 = _t1.replace(_o, _n)
        print('s1only --rot%s: hS1 via %s (stage1P2R %s, atoms %s)' % (' --hugeH' if HUGEH else '', 'hS1_PGHR' if HUGEH else 'hS1_PGR',
              'false' if HUGEH else _HG, ATQ), flush=True)
    if R5HF:
        import re as _re9
        _t1, _nr9 = _re9.subn(r'\(rest1K1 sc (\(\(leafBoxes t1 B0\)\.getD (?:\d+|i) \(\[\], \[\]\)\))\)',
                              lambda m_: '(%s (RCF2.EP.dS dP %s) (oOf (kdOfP (RCF2.EP.dS dP %s)) %s) sc %s)'
                              % ('rest1K1H20N' if NOISE else 'rest1K1H20', _SIG, _SIG, m_.group(1), m_.group(1)), _t1)
        assert _nr9 == len(L1) + 1, ('--s1only --r5hf rest rewrite', _nr9, len(L1))
        if not NOISE:
            _t1 = _t1.replace('import MinkACoreK1Stage2GenV1\n', 'import MinkACoreK1Stage2GenV1\nimport MinkACoreK1HS1PG20V1\n', 1)
            for _o, _n in (('PvRaw %s sc val p :=' % _PRG,
                            'val 86 = RCF2.KGp p ∧ val 91 = RCF2.Ap p ∧ val 92 = RCF2.Bp p ∧ val 54 = p.1.bm5 ∧\n        val 50 = p.1.bm1 ∧ val 51 = p.1.bm2 ∧ '
                            'val 52 = p.1.bm3 ∧ val 93 = RCF2.Ebkp p ∧ RCF2.a2p p ^ 2 = val 2 ^ 2 :='),
                           ('hS1_PG_raw %s c dP %s hT sc hnd hpos t1 B0 outsOf Rg hRg (by rw [hc]; exact hok1)' % (_PRG, _SIG),
                            'MinkA.CoreK1.R5.hS1_PG20 %s c hc dP %s hT sc hnd hpos t1 B0 outsOf Rg hRg (by rw [hc]; exact hok1)' % (ATQ, _SIG))):
                if _t1.count(_o) != 1:
                    raise SystemExit('--s1only --r5hf rewrite: %r found %d times' % (_o, _t1.count(_o)))
                _t1 = _t1.replace(_o, _n)
            print('s1only --r5hf: hS1 via hS1_PG20 (rest1K1H20, atoms %s)' % ATQ, flush=True)
    if NOISE:
        _t1 = _t1.replace('import MinkACoreK1Stage2GenV1\n', 'import MinkACoreK1Stage2GenV1\nimport %s\n' % ('MinkACoreK1HS1PG20NV1' if R5HF else 'MinkACoreK1HS1PGNV1'), 1)
        _o = 'Rcp2.stage1P2 false (RCF2.EP.dS dP %s) 2 ' % _SIG
        assert _t1.count(_o) == len(L1) + 1, ('--s1only --noise: stage1P2 occurrences', _t1.count(_o), len(L1))
        _t1 = _t1.replace(_o, 'MinkALeaf.Noise.stage1P2N (RCF2.EP.dS dP %s) ' % _SIG)
        for _o, _n in (('PvRaw %s sc val p :=' % _PRG,
                        'val 86 = RCF2.KGp p ∧ val 91 = RCF2.Ap p ∧ val 92 = RCF2.Bp p ∧ val 54 = p.1.bm5 ∧\n        val 50 = p.1.bm1 ∧ val 51 = p.1.bm2 ∧ '
                        'val 52 = p.1.bm3 ∧ val 93 = RCF2.Ebkp p ∧ RCF2.a2p p ^ 2 = val 2 ^ 2 :='),
                       ('hS1_PG_raw %s c dP %s hT sc hnd hpos t1 B0 outsOf Rg hRg (by rw [hc]; exact hok1)' % (_PRG, _SIG),
                        'MinkA.CoreK1.R5.%s %s c hc dP %s hT sc hnd hpos t1 B0 outsOf Rg hRg hok1' % ('hS1_PG20N' if R5HF else 'hS1_PGN', ATQ, _SIG)),
                       ('`hS1` is `MinkA.CoreK1.R5.hS1_PG_raw` (register conjunct `PvRaw`: plain root,',
                        '`hS1` is `MinkA.CoreK1.R5.hS1_PGN` (NOISE-tracked stage 1, kx 14 folded to 2-dim literals; registers as stated; plain root,')):
            if _t1.count(_o) != 1:
                raise SystemExit('--s1only --noise rewrite: %r found %d times' % (_o, _t1.count(_o)))
            _t1 = _t1.replace(_o, _n)
        print('s1only --noise: hS1 via %s (stage1P2N, atoms %s)' % ('hS1_PG20N' if R5HF else 'hS1_PGN', ATQ), flush=True)
        if NKEEP:
            assert R5HF and len(NKEEP) == 2, '--noise-keep with --s1only: --r5hf and two kept dims (E1B0L.MinkHS1N4.hS1_PG20N4)'
            _o = 'MinkALeaf.Noise.stage1P2N (RCF2.EP.dS dP %s) ' % _SIG
            assert _t1.count(_o) == len(L1) + 1, ('--noise-keep --s1only: stage1P2N occurrences', _t1.count(_o), len(L1))
            _t1 = _t1.replace(_o, 'E1B0L.MinkN4.stage1P4N (RCF2.EP.dS dP %s) ' % _SIG)
            for _o, _n in (('MinkA.CoreK1.R5.hS1_PG20N %s c hc dP %s hT sc hnd hpos t1 B0 outsOf Rg hRg hok1' % (ATQ, _SIG),
                            'E1B0L.MinkHS1N4.hS1_PG20N4 %s c hc dP %s hT sc hnd hpos t1 B0 outsOf Rg hRg hok1' % (ATQ, _SIG)),
                           ('        InBoxL 3 ((leafBoxes t1 B0).getD i ([], [])) x ∧ 0 < x 2 ∧ p.2.2.2.2 = (((x 2) ^ 2 : ℝ) : ℂ) ∧\n',
                            '        InBoxL 5 (E1B0L.MinkHS1N4.box5 ((leafBoxes t1 B0).getD i ([], []))) x ∧ 0 < x 4 ∧ p.2.2.2.2 = (((x 4) ^ 2 : ℝ) : ℂ) ∧\n'),
                           ('        (∀ sL ∈ outsOf i, cmemT 2 sL.2\n'
                            '          (fun d => x d - ((((leafBoxes t1 B0).getD i ([], [])).1.getD d 0 : Int) : ℝ) / ((SC : Int) : ℝ)) (val sL.1)) ∧\n',
                            '        (∀ sL ∈ outsOf i, cmemT 4 sL.2\n'
                            '          (fun e => x e - (((E1B0L.MinkHS1N4.box5 ((leafBoxes t1 B0).getD i ([], []))).1.getD e 0 : Int) : ℝ) / ((SC : Int) : ℝ)) (val sL.1)) ∧\n')):
                assert _t1.count(_o) == 1, ('--noise-keep --s1only rewrite', _o[:60], _t1.count(_o))
                _t1 = _t1.replace(_o, _n)
            _t1 = _t1.replace('import MinkACoreK1Stage2GenV1\n', 'import MinkACoreK1Stage2GenV1\nimport E1B0L.MinkHS1N4V1\nimport MinkALitV1\n', 1)
            print('s1only --noise --noise-keep=%s: kL = 4 stage 1 via E1B0L.MinkN4.stage1P4N, hS1 via E1B0L.MinkHS1N4.hS1_PG20N4 (box5)'
                  % ','.join(map(str, NKEEP)), flush=True)
            if '--s1fast' in ARGV0:
                import re as _rfs
                _t1, _nfs = _rfs.subn(r'(theorem s1_\d+ : E1B0L\.MinkN4\.stage1P4N [^\n]*\n[^\n]*= true) := by decide \+kernel\n',
                                      r'\1 :=\n  FastEval1h1.S1P4N.stage1P4N_of_fast (by decide +kernel)\n', _t1)
                assert _nfs == len(L1), ('--s1fast: stage-1 decides rewritten', _nfs, len(L1))
                assert _t1.count('import E1B0L.MinkHS1N4V1\n') == 1, '--s1fast: import anchor'
                _t1 = _t1.replace('import E1B0L.MinkHS1N4V1\n', 'import E1B0L.MinkHS1N4V1\nimport FastEval1h1.S1P4N\n', 1)
                print('s1fast: %d stage-1 decides via FastEval1h1.S1P4N.stage1P4N_of_fast (import FastEval1h1.S1P4N)' % _nfs, flush=True)
            if '--s1eb' in ARGV0:
                assert 11 not in OUTS and 27 not in OUTS, ('--s1eb: the outs must avoid slots 11 / 27 (h11 / h27 of hS1_EBGPS_PG20N4M)', OUTS)
                assert ATQ == 'JK2KG.R5hfMatch.atqR5hfV1', ('--s1eb: hS1_EBGPS_PG20N4M is stated for JK2KG.R5hfMatch.atqR5hfV1', ATQ)
                assert _t1.count('theorem len1 : ') == 1 and _t1.count('theorem hok1 : ') == 1, '--s1eb: len1 / hok1 expected once'
                _k = _t1.rindex('\nend ')
                _ns = _t1[_k + 5:].split('\n', 1)[0].strip()
                _eb = ['theorem hn11 : ∀ i < (leafBoxes t1 B0).length, ∀ sL ∈ outsOf i, sL.1 ≠ 11 := by',
                       '  intro i hi', '  rw [len1] at hi', '  interval_cases i <;> decide', '',
                       'theorem hn27 : ∀ i < (leafBoxes t1 B0).length, ∀ sL ∈ outsOf i, sL.1 ≠ 27 := by',
                       '  intro i hi', '  rw [len1] at hi', '  interval_cases i <;> decide', '',
                       '/-- **stage 1 in the EB form**: the hS1 of E1D.EBConsV13.restBoxKillAll_EBGTPS3K at kL = 4 with Pl = RCF3H1H1.PinS1R.PlRM,',
                       'via E1B0L.MinkEBGPSN4.hS1_EBGPS_PG20N4M (e1b0covL1); the outs avoid slots 11 / 27 (hn11 / hn27) -/',
                       'theorem hS1EB (c : RG.Eng.Cert) (hc : c.huge = false) (hT : RG.Eng.TightOK c dP) (hnd : RG.Eng.ndOK c = true)',
                       '    (hpos : ∀ r2 r3 : ℝ, c.prect.memR r2 r3 → 0 < r2 ∧ 0 < r3) (Rg : Set RG.GPt)',
                       '    (hRg : ∀ p ∈ Rg, ∃ r : ℝ, 0 < r ∧ p.2.2.2.2 = (r : ℂ)) (W : Nat → Int) (hW : ∀ j, W j = 0) :',
                       '    ∀ p ∈ RCF2.EP.cellGPP c dP %s B0 chartK1 Rg ∩ {p | GBRestQ.MonoGP3n p} ∩ {p | RCF3H1H1.MonoLaw.MonoLawGP p},' % _SIG,
                       '      GBCore.EndFactsGP p → ∃ i < (leafBoxes t1 B0).length, ∃ (val : Nat → ℂ) (x : Nat → ℝ) (t : ℝ),',
                       '      InBoxL (4 + 1) (E1B0L.MinkHS1N4.box5 ((leafBoxes t1 B0).getD i ([], []))) x ∧ 0 < x 4 ∧ p.2.2.2.2 = (((x 4) ^ 2 : ℝ) : ℂ) ∧',
                       '      (∀ sL ∈ outsOf i, cmemT 4 sL.2',
                       '        (fun e => x e - (((E1B0L.MinkHS1N4.box5 ((leafBoxes t1 B0).getD i ([], []))).1.getD e 0 : Int) : ℝ) / ((SC : Int) : ℝ))',
                       '        (val sL.1)) ∧',
                       '      0 < t ∧ val 11 = (t : ℂ) ∧ RCF2.a2p p ^ 2 = ((t : ℂ) ^ (W 2) * val 2) ^ 2 ∧',
                       '      RCF3H1H1.PinS1R.PlRM p (x 4) t (fun j => (t : ℂ) ^ (W j) * val j) :=',
                       '  E1B0L.MinkEBGPSN4.hS1_EBGPS_PG20N4M c hc dP %s hT sc hnd hpos t1 B0 outsOf Rg hRg hok1 hn11 hn27 W hW' % _SIG, '']
                if '--s1ebeq' in ARGV0:
                    _j = [k_ for k_, l_ in enumerate(_eb) if l_.startswith('theorem hS1EB (')]
                    assert len(_j) == 1, '--s1ebeq: hS1EB theorem line'
                    _eq = [l_.replace('theorem hS1EB (', 'theorem hS1EBEQ (')
                              .replace('RCF3H1H1.PinS1R.PlRM p (x 4) t', 'E1B0L.MinkEBGPSN4.PlRMEQ p (x 4) t')
                              .replace('  E1B0L.MinkEBGPSN4.hS1_EBGPS_PG20N4M c hc', '  E1B0L.MinkEBGPSMEQC.hS1_EBGPS_PG20N4MEQC c hc')
                           for l_ in _eb[_j[0]:]]
                    assert sum('PlRMEQ p (x 4) t' in l_ for l_ in _eq) == 1 and sum('hS1_EBGPS_PG20N4MEQC c hc' in l_ for l_ in _eq) == 1, \
                        '--s1ebeq: rewrite of the hS1EB copy'
                    _eb = _eb + ['/-- **stage 1 in the TLe form**: Pl = E1B0L.MinkEBGPSN4.PlRMEQ (PlCEQc, MonoGP3n, laws), via',
                                 'E1B0L.MinkEBGPSMEQC.hS1_EBGPS_PG20N4MEQC (e1b0covL1); hLabKT_TLe takes hPlC := fun _ _ _ _ h => h.1 -/'] + _eq
                _t1 = _t1[:_k + 1] + '\n'.join(_eb) + _t1[_k:]
                _t1 = _t1.rstrip('\n') + '\n#print axioms %s.hS1EB\n' % _ns
                if '--s1ebeq' in ARGV0:
                    _t1 = _t1 + '#print axioms %s.hS1EBEQ\n' % _ns
                    _t1 = _t1.replace('import E1B0L.MinkHS1N4V1\n', 'import E1B0L.MinkHS1N4V1\nimport E1B0L.MinkEBGPSMEQCV1\n', 1)
                assert _t1.count('import E1B0L.MinkHS1N4V1\n') == 1, '--s1eb: import line'
                _t1 = _t1.replace('import E1B0L.MinkHS1N4V1\n', 'import E1B0L.MinkHS1N4V1\nimport E1B0L.MinkEBGPSN4V1\n', 1)
                print('s1eb: hS1EB via E1B0L.MinkEBGPSN4.hS1_EBGPS_PG20N4M (outs avoid 11 / 27), namespace %s' % _ns, flush=True)
    if '--srcset' in ARGV0:
        assert not (ROT or NOISE or R5HF or HUGEH or COARSEN), '--s1only --srcset: plain programs only (hS1_PG_rawG)'
        _hh = ('theorem hS1 (c : RG.Eng.Cert) (hc : c.huge = %s) (hT : RG.Eng.TightOK c dP) (hnd : RG.Eng.ndOK c = true)\n'
               '    (hpos : ∀ r2 r3 : ℝ, c.prect.memR r2 r3 → 0 < r2 ∧ 0 < r3) (Rg : Set RG.GPt)\n'
               '    (hRg : ∀ p ∈ Rg, ∃ r : ℝ, 0 < r ∧ p.2.2.2.2 = (r : ℂ)) :\n'
               '    ∀ p ∈ RCF2.EP.cellGPP c dP %s B0 chartK1 Rg, GBCore.EndFactsGP p →\n' % (_HG, _SIG))
        _hs = ('    (hS : ∀ p ∈ S, ∃ (r2 r3 : ℝ) (z : Nat → ℂ), (RCF2.EP.dS dP %s).inTight (dP.qOf r2 r3) (MinkA.CoreT1.zSOf %s z) ∧\n'
               '      RG.Eng.PlainRowsZ r2 r3 (GBCore.liftZ %s %s z) ∧ p.1 = GBCore.bkOfZ r2 r3 (GBCore.liftZ %s %s z) ∧\n'
               '      InBoxL 4 B0 (vec4 r2 r3 (chartK1 p)) ∧ ∃ r : ℝ, 0 < r ∧ p.2.2.2.2 = (r : ℂ)) :\n'
               '    ∀ p ∈ S, GBCore.EndFactsGP p →\n' % (_SIG, _SIG, _HG, _SIG, _HG, _SIG))
        assert _t1.count(_hh) == 1, ('--s1only --srcset: hS1 header', _t1.count(_hh))
        _t1 = _t1.replace(_hh, 'theorem hS1 (S : Set RG.GPt)\n' + _hs)
        _o = 'hS1_PG_raw %s c dP %s hT sc hnd hpos t1 B0 outsOf Rg hRg (by rw [hc]; exact hok1)' % (_PRG, _SIG)
        assert _t1.count(_o) == 1, ('--s1only --srcset: hS1_PG_raw term', _t1.count(_o))
        _t1 = _t1.replace(_o, 'MinkA.CoreK1.R5.hS1_PG_rawG %s dP %s %s sc t1 B0 outsOf S hS hok1' % (_PRG, _SIG, _HG))
        if TAIL2:
            _hh2 = _hh.replace('theorem hS1 ', 'theorem hub2 ')
            assert _t1.count(_hh2) == 1, ('--s1only --srcset: hub2 header', _t1.count(_hh2))
            _t1 = _t1.replace(_hh2, 'theorem hub2 (S : Set RG.GPt)\n' + _hs)
            _o2 = 'stage2_of_hS1 (PvRaw %s sc) (RCF2.EP.cellGPP c dP %s B0 chartK1 Rg) ' % (_PRG, _SIG)
            assert _t1.count(_o2) == 1 and _t1.count('(hS1 c hc hT hnd hpos Rg hRg)') == 1, '--s1only --srcset: hub2 body'
            _t1 = _t1.replace(_o2, 'stage2_of_hS1 (PvRaw %s sc) S ' % _PRG).replace('(hS1 c hc hT hnd hpos Rg hRg)', '(hS1 S hS)')
        assert _t1.count('import MinkACoreK1Stage2GenV1\n') == 1, '--s1only --srcset: import line'
        _t1 = _t1.replace('import MinkACoreK1Stage2GenV1\n', 'import MinkACoreK1Stage2GenV1\nimport MinkACoreK1HS1SrcV1\n', 1)
        assert 'Rg' not in _t1.split('theorem hS1 (S', 1)[1], '--s1only --srcset: leftover Rg'
        print('s1only --srcset: hS1%s over a point source S (MinkA.CoreK1.R5.hS1_PG_rawG)' % (' / hub2' if TAIL2 else ''), flush=True)
    _kit4_write(OUT, _t1)
    print('s1only: wrote %s (%d stage-1 leaves, slots %s, program %s)' % (OUT, len(L1), OUTS, _PRG), flush=True)
    sys.exit(0)

if N1T:
    CG = '(RCF2.EP.cellGPP c dP %s B0 chartK1 Rg)' % SIG
    A('import MinkACoreK1AtomsQV1')
    if COMPACT:
        A('import MinkALitV1')
    A('import MinkACoreK1LGV1')
    A('import MinkACoreK1LGPV1')
    A('import MinkACoreK1AtomsR5hkV1')
    A('import MinkACoreK1HS1PGV1')
    A('import H1bFQ2K.N1LeafV1')
    A('')
    A('set_option autoImplicit false')
    A('set_option maxRecDepth 100000')
    if '--profile' in ARGV0:
        A('set_option profiler true')
        A('set_option profiler.threshold 100')
    A('')
    A('/-! # %s (minkA, generated by py/gen_k1cross_v10.py --n1tail): N1 corner leaves (`H1bFQ2K.N1.restBoxKillAll_N1_gen`) for the'
      % NS)
    A('t85b tight record %s line %d (root %s, chart %s), lift sigma = %d, s-slab [%.6f, %.6f], program `%s`, KG scales %s.'
      % (RECF.split('/')[-1], LINE, d.get('root'), d.get('chart'), SIGMA, SLO, SHI, PLEAN, parts))
    A('Stage-1 leaves %d, s-leaves %d; per s-leaf 8 N1 variants (H1bFQ2K.N1.tailN1 v), the sign of Im Y from the mirror;'
      % (len(L1), stats['om_leaves']))
    A('literal margin %d. Standard axioms only. -/' % MARGIN)
    A('')
    A('namespace %s' % NS)
    A('')
    A('open HA1.GK HA1.GK.TM2 L8B.F1.Iv MinkALeaf MinkA.CoreK1.R5 RCF2.EC')
    A('')
    A('/-- the tight record (original lift; the leaves use `RCF2.EP.dS dP sigma`) -/')
    P0 = [[(int(a), int(b), int(c)) for (a, b, c) in poly] for poly in d['P']]
    A('def dP : RG.Eng.PCert where')
    A('  pc := fun t => if t = 0 then %s else %s' % (li(pc[0]), li(pc[1])))
    A('  h := fun t => if t = 0 then %s else %s' % (li(hrec[0]), li(hrec[1])))
    A('  P := fun a => ' + ite([poly_text(p) for p in P0], 'a', '[]'))
    A('  rR := fun j => ' + ite([li(x) for x in rR], 'j'))
    A('  rI := fun j => ' + ite([li(x) for x in rI], 'j'))
    A('')
    A('def sc : Int × Int × Int := (%d, %d, %d)' % tuple(scales))
    A('def B0 : BoxL := %s' % box_text(B0))
    A('def t1 : Tr := %s' % tr_text(t1))
    A('')
    A('-- stage-1 literals per stage-1 leaf')
    A('set_option maxHeartbeats 0 in')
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
    A('-- per (stage-1 leaf, s-leaf, N1 variant): true = Im Y > 0 (atom 426), false = Im Y < 0 (atom 427)')
    A('set_option maxHeartbeats 0 in')
    A('def sgnL : List (List (List Bool)) := [%s]' % ', '.join(
        '[' + ', '.join('[' + ', '.join('true' if x else 'false' for x in sg) + ']' for sg in sl) + ']' for sl in SGN))
    A('def sgnOf (i j v : Nat) : Bool := ((sgnL.getD i []).getD j []).getD v false')
    A('')
    B1 = '((leafBoxes t1 B0).getD %d ([], []))'
    AT = ATQ
    A('theorem len1 : (leafBoxes t1 B0).length = %d := by rfl' % len(L1))
    for i in range(len(L1)):
        A('set_option maxHeartbeats 0 in')
        A('theorem s1_%d : Rcp2.stage1P2 %s (RCF2.EP.dS dP %s) 2 (oOf (kdOfP (RCF2.EP.dS dP %s)) %s) (hbOf %s) (rest1K1 sc %s) 24'
          % (i, HG, SIG, SIG, B1 % i, B1 % i, B1 % i))
        A('    %s.ps (outsOf %d) = true := by decide +kernel' % (AT, i))
    A('')
    A('theorem hok1 : ∀ i < (leafBoxes t1 B0).length,')
    A('    Rcp2.stage1P2 %s (RCF2.EP.dS dP %s) 2 (oOf (kdOfP (RCF2.EP.dS dP %s)) ((leafBoxes t1 B0).getD i ([], [])))' % (HG, SIG, SIG))
    A('      (hbOf ((leafBoxes t1 B0).getD i ([], []))) (rest1K1 sc ((leafBoxes t1 B0).getD i ([], []))) 24')
    A('      %s.ps (outsOf i) = true := by' % AT)
    A('  intro i hi')
    A('  rw [len1] at hi')
    A('  interval_cases i')
    for i in range(len(L1)):
        A('  · exact s1_%d' % i)
    A('')
    A('theorem nrS : ∀ i < (leafBoxes t1 B0).length, (outsOf i).all (fun sL => decide (sL.1 ≠ 8) && decide (sL.1 ≠ 9) &&')
    A('    decide (sL.1 ≠ 10) && decide (sL.1 ≠ 12)) = true := by')
    A('  intro i hi')
    A('  rw [len1] at hi')
    A('  interval_cases i <;> decide')
    A('')
    for i in range(len(L1)):
        L2 = leaves(T2[i], L1[i])
        A('theorem len2_%d : (leafBoxes (t2Of %d) %s).length = %d := by rfl' % (i, i, B1 % i, len(L2)))
        for j in range(len(L2)):
            B2 = '((leafBoxes (t2Of %d) %s).getD %d ([], []))' % (i, B1 % i, j)
            A('theorem s01_%d_%d : sameK 2 %s %s = true := by decide +kernel' % (i, j, B1 % i, B2))
            for v in range(8):
                A('set_option maxHeartbeats 0 in')
                A('theorem n1_%d_%d_%d : stage2PK 2 (2 + 1) (hbOf %s) (outsOf %d) isRK1 (env2K1K 2 %s) 94 (H1bFQ2K.N1.tailN1 %d)'
                  % (i, j, v, B2, i, B2, v))
                A('    (H1bFQ2K.N1.fsN1 (sgnOf %d %d %d)) 0 = true := by decide +kernel' % (i, j, v))
            A('theorem n1a_%d_%d : ∀ v < 8, stage2PK 2 (2 + 1) (hbOf %s) (outsOf %d) isRK1 (env2K1K 2 %s) 94 (H1bFQ2K.N1.tailN1 v)'
              % (i, j, B2, i, B2))
            A('    (H1bFQ2K.N1.fsN1 (sgnOf %d %d v)) 0 = true := by' % (i, j))
            A('  intro v hv')
            A('  interval_cases v')
            A('  exacts [%s]' % ', '.join('n1_%d_%d_%d' % (i, j, v) for v in range(8)))
    A('')
    B2T = '((leafBoxes (t2Of i) ((leafBoxes t1 B0).getD i ([], []))).getD j ([], []))'
    A('theorem hok2 : ∀ i < (leafBoxes t1 B0).length, ∀ j < (leafBoxes (t2Of i) ((leafBoxes t1 B0).getD i ([], []))).length,')
    A('    sameK 2 ((leafBoxes t1 B0).getD i ([], [])) %s = true ∧' % B2T)
    A('    ∀ v < 8, stage2PK 2 (2 + 1) (hbOf %s) (outsOf i) isRK1 (env2K1K 2 %s) 94 (H1bFQ2K.N1.tailN1 v)' % (B2T, B2T))
    A('      (H1bFQ2K.N1.fsN1 (sgnOf i j v)) 0 = true := by')
    A('  intro i hi')
    A('  rw [len1] at hi')
    A('  interval_cases i')
    for i in range(len(L1)):
        L2 = leaves(T2[i], L1[i])
        A('  · intro j hj')
        A('    rw [len2_%d] at hj' % i)
        A('    interval_cases j')
        for j in range(len(L2)):
            A('    · exact ⟨s01_%d_%d, n1a_%d_%d⟩' % (i, j, i, j))
    A('')
    A('/-- **the N1 kill of this (record, lift, slab)**: the production certificate, its facts, and the zeta window / Mono facts -/')
    A('theorem kill (c : RG.Eng.Cert) (hc : c.huge = %s) (hT : RG.Eng.TightOK c dP) (hnd : RG.Eng.ndOK c = true)' % HG)
    A('    (hpos : ∀ r2 r3 : ℝ, c.prect.memR r2 r3 → 0 < r2 ∧ 0 < r3) (Rg : Set RG.GPt)')
    A('    (hRg : ∀ p ∈ Rg, ∃ r : ℝ, 0 < r ∧ p.2.2.2.2 = (r : ℂ))')
    A('    (hZ : ∀ p ∈ %s, ‖RCF2.zetap p - 1‖ < 1 / 2) (hM : ∀ p ∈ %s, GBRestQ.MonoGPn p) :' % (CG, CG))
    A('    RG.RestBoxKillAll %s :=' % CG)
    A('  H1bFQ2K.N1.restBoxKillAll_N1_gen 2 %s (leafBoxes t1 B0).length (fun i => (leafBoxes t1 B0).getD i ([], [])) outsOf t2Of' % CG)
    A('    sgnOf hZ hM (hS1_PG %s c dP %s hT sc hnd hpos t1 B0 outsOf Rg hRg (by rw [hc]; exact hok1))' % (AT, SIG))
    A('    (hnoR_PG t1 B0 outsOf nrS) hok2')
    A('')
    A('end %s' % NS)
    A('')
    A('#print axioms %s.kill' % NS)
    _kit4_write(OUT, _ncdefs('\n'.join(Lsrc) + '\n'))
    print('wrote', OUT, 'lines', len(Lsrc))
    sys.exit(0)
A('import MinkACoreK1AtomsQV1')
if COMPACT:
    A('import MinkALitV1')
A('import MinkACoreK1LGV1')
A('import MinkACoreK1LGPV1')
A('import MinkACoreK1LGP2SH2V1' if SPLIT else ('import MinkACoreK1LGP2SV1' if LABS else 'import MinkACoreK1LGP2V1'))
A('import MinkACoreK1AtomsR5hkV1')
if GEN:
    A('import MinkACoreK1HS1PGS12V1' if S12M else 'import MinkACoreK1HS1PGV1')
    A('import MinkACoreK1Gen2SH2S12V1' if S12M else 'import MinkACoreK1Gen2SH2V1')
if HUGEH:
    A('import JK2RedK1HugeSH2V1')
    A('import JK2RedR5htHV1')
    if PLEAN != 'JK2RedR5htHV1' and PLEAN.replace('.', '').replace('_', '').isalnum():
        A('import %s' % PLEAN)
A('')
A('set_option autoImplicit false')
A('set_option maxRecDepth 100000')
if '--profile' in ARGV0:
    A('set_option profiler true')
    A('set_option profiler.threshold 100')
A('')
A('/-! # %s (minkA, generated by py/gen_k1cross_v9.py): per-label K1-NPQ2 / Q core leaves (`restBoxKillAll_K1crossLGP2_PG`, stage2P) for the'
  % NS)
A('t85b tight record %s line %d (root %s, chart %s), lift sigma = %d, s-slab [%.6f, %.6f], program `%s`, KG scales %s.'
  % (RECF.split('/')[-1], LINE, d.get('root'), d.get('chart'), SIGMA, SLO, SHI, PLEAN, parts))
A('Stage-1 leaves %d, s-leaves %d, Q-route (s-leaf, case) pairs %d, Q t-leaves %d, u-leaves %d; literal margin %d.'
  % (len(L1), stats['om_leaves'], sum(1 for rl in RT for rt in rl for c in range(NC) if not rt[c]), stats['t_leaves'],
     stats['u_leaves'], MARGIN))
A('Route bit c of an s-leaf: true = K1-NP formula c (e1leaf1 k1npTail), false = QT4 root condition. Standard axioms only. -/')
A('')
A('namespace %s' % NS)
A('')
A('open HA1.GK HA1.GK.TM2 L8B.F1.Iv MinkALeaf MinkA.CoreK1.R5 RCF2.EC')
A('')
A('/-- the tight record (original lift; the leaves use `RCF2.EP.dS dP sigma`) -/')
P0 = [[(int(a), int(b), int(c)) for (a, b, c) in poly] for poly in d['P']]
A('def dP : RG.Eng.PCert where')
A('  pc := fun t => if t = 0 then %s else %s' % (li(pc[0]), li(pc[1])))
A('  h := fun t => if t = 0 then %s else %s' % (li(hrec[0]), li(hrec[1])))
A('  P := fun a => ' + ite([poly_text(p) for p in P0], 'a', '[]'))
A('  rR := fun j => ' + ite([li(x) for x in rR], 'j'))
A('  rI := fun j => ' + ite([li(x) for x in rI], 'j'))
A('')
A('def sc : Int × Int × Int := (%d, %d, %d)' % tuple(scales))
A('def Tn : Int := %d' % Tn)
A('def Un : Int := %d' % Un)
A('def B0 : BoxL := %s' % box_text(B0))
A('def t1 : Tr := %s' % tr_text(t1))
A('')
A('-- stage-1 literals per stage-1 leaf')
A('set_option maxHeartbeats 0 in')
if PACKED and PACKTM2 and not (COARSEN or SIDE or NOISE):
    A('set_option maxHeartbeats 0 in')
    A('def POLC : List (List Nat) := [%s]' % ', '.join(_pt2row(2, [(s_, (_pt2tm(LITS[i][s_][0], 2), _pt2tm(LITS[i][s_][1], 2))) for s_ in OUTS])
                                                       for i in range(len(L1))))
    A('-- packed stage-1 literals per leaf (FastEval1.PackTM2 decOutsC 2, --packtm2)')
    A('def outsL : List (List (Nat × CTM)) := []  -- unused in packed mode')
    A('def outsOf (i : Nat) : List (Nat × CTM) := FastEval1.PackTM2.decOutsC 2 (POLC.getD i [])')
elif PACKED and PACKLEAF and not (COARSEN or SIDE or NOISE):
    _rw = [sum([_tm2digs(LITS[i][s_][0]) + _tm2digs(LITS[i][s_][1]) for s_ in OUTS], []) for i in range(len(L1))]
    _PW = max(_pack(r_)[1] for r_ in _rw)
    A('set_option maxHeartbeats 0 in')
    A('def PBoL : List Nat := [%s]' % ', '.join(str(_packw(r_, _PW)) for r_ in _rw))
    A('def PWo : Nat := %d' % _PW)
    A('-- packed stage-1 literals per leaf (MinkAPackV1.outsP2, --packleaf: one Nat per stage-1 leaf)')
    A('def outsL : List (List (Nat × CTM)) := []  -- unused in packed mode')
    A('def outsOf (i : Nat) : List (Nat × CTM) := MinkA.Pack.outsP2 (PBoL.getD i 0) PWo [%s] 0' % ', '.join(str(x) for x in OUTS))
elif PACKED and not (COARSEN or SIDE or NOISE):
    _dg = []
    for i in range(len(L1)):
        for s_ in OUTS:
            _dg += _tm2digs(LITS[i][s_][0]) + _tm2digs(LITS[i][s_][1])
    _PB, _PW = _pack(_dg)
    A('set_option maxHeartbeats 0 in')
    A('def PBo : Nat := %d' % _PB)
    A('def PWo : Nat := %d' % _PW)
    A('-- packed stage-1 literals (MinkAPackV1.outsP2), row i at digit offset i * %d' % (len(OUTS) * 14))
    A('def outsL : List (List (Nat × CTM)) := []  -- unused in packed mode')
    A('def outsOf (i : Nat) : List (Nat × CTM) := MinkA.Pack.outsP2 PBo PWo [%s] (i * %d)' % (', '.join(str(x) for x in OUTS), len(OUTS) * 14))
A('def outsL : List (List (Nat × CTM)) := [') if not (PACKED and not (COARSEN or SIDE or NOISE)) else None
rows = []
for i in (range(len(L1)) if not (PACKED and not (COARSEN or SIDE or NOISE)) else []):
    lits = LITS[i]
    rows.append('  [' + ',\n   '.join('(%d, (%s,\n     %s))' % (s_, tm_text(lits[s_][0]), tm_text(lits[s_][1])) for s_ in OUTS) + ']')
if not (PACKED and not (COARSEN or SIDE or NOISE)):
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
    A('set_option maxHeartbeats 0 in')
    A('/-- QT4h2 part-A mid literals per (stage-1 leaf, s-leaf) -/')
    if PACKED and PACKTM2:
        A('def PMLC : List (List (List Nat)) := [%s]' % ', '.join('[' + ', '.join(_pt2row(3, [(m, (_pt2tm(L[0], 3), _pt2tm(L[1], 3))) for m, L in md])
                                                                          for md in mdl) + ']' for mdl in MIDL))
        A('def midOf (i j : Nat) : List (Nat × CTM) := FastEval1.PackTM2.decOutsC 3 ((PMLC.getD i []).getD j [])')
    elif PACKED and PACKLEAF:
        _rwm = [[sum([_tm3digs(L[0]) + _tm3digs(L[1]) for m, L in md], []) for md in mdl] for mdl in MIDL]
        _PWm = max([1] + [_pack(r_)[1] for rr_ in _rwm for r_ in rr_])
        A('def PBmL : List (List Nat) := [%s]' % ', '.join('[' + ', '.join(str(_packw(r_, _PWm)) for r_ in rr_) + ']' for rr_ in _rwm))
        A('def PWm : Nat := %d' % _PWm)
        A('set_option maxHeartbeats 0 in')
        A('def midS : List (List (List Nat)) := [%s]' % ', '.join('[' + ', '.join('[' + ', '.join(str(m) for m, L in md) + ']' for md in mdl) + ']' for mdl in MIDL))
        A('def midOf (i j : Nat) : List (Nat × CTM) := MinkA.Pack.outsP3 ((PBmL.getD i []).getD j 0) PWm ((midS.getD i []).getD j []) 0')
    elif PACKED:
        _dg, _sr, _or = [], [], []
        for mdl in MIDL:
            _srow, _orow = [], []
            for md in mdl:
                _orow.append(len(_dg))
                _srow.append([m for m, L in md])
                for m, L in md:
                    _dg += _tm3digs(L[0]) + _tm3digs(L[1])
            _sr.append(_srow)
            _or.append(_orow)
        _PB, _PW = _pack(_dg)
        A('def PBm : Nat := %d' % _PB)
        A('def PWm : Nat := %d' % _PW)
        A('set_option maxHeartbeats 0 in')
        A('def midS : List (List (List Nat)) := [%s]' % ', '.join('[' + ', '.join('[' + ', '.join(str(m) for m in sl) + ']' for sl in srow) + ']' for srow in _sr))
        A('def midO : List (List Nat) := [%s]' % ', '.join('[' + ', '.join(str(o) for o in orow) + ']' for orow in _or))
        A('def midOf (i j : Nat) : List (Nat × CTM) := MinkA.Pack.outsP3 PBm PWm ((midS.getD i []).getD j []) ((midO.getD i []).getD j 0)')
    (A if not PACKED else (lambda _x: None))('def midL : List (List (List (Nat × CTM))) := [%s]' % ',\n  '.join(
        '[' + ', '.join('[' + ', '.join('(%d, (%s, %s))' % (m, tm3_text(L[0]), tm3_text(L[1])) for m, L in md) + ']'
                        for md in mdl) + ']' for mdl in MIDL))
    if not PACKED:
        A('def midOf (i j : Nat) : List (Nat × CTM) := (midL.getD i []).getD j []')
A('')
B1 = '((leafBoxes t1 B0).getD %d ([], []))'
AT = ATQ
B2T = '((leafBoxes (t2Of i) ((leafBoxes t1 B0).getD i ([], []))).getD j ([], []))'


def b2e(i, j):
    return '((leafBoxes (t2Of %d) %s).getD %d ([], []))' % (i, B1 % i, j)


A('theorem len1 : (leafBoxes t1 B0).length = %d := by rfl' % len(L1))
for i in range(len(L1)):
    A('set_option maxHeartbeats 0 in')
    A('theorem s1_%d : Rcp2.stage1P2 %s (RCF2.EP.dS dP %s) 2 (oOf (kdOfP (RCF2.EP.dS dP %s)) %s) (hbOf %s) (rest1K1 sc %s) 24'
      % (i, ('false' if HUGEH else HG), SIG, SIG, B1 % i, B1 % i, B1 % i))
    if GEN:
        A('    %s.ps (outsOf %d) = true := by decide +kernel' % (AT, i))
    else:
        A('    %s.ps (outsOf %d) = true ∧ no12 (outsOf %d) = true := by decide +kernel' % (AT, i, i))
A('')
A('theorem hok1 : ∀ i < (leafBoxes t1 B0).length,')
A('    Rcp2.stage1P2 %s (RCF2.EP.dS dP %s) 2 (oOf (kdOfP (RCF2.EP.dS dP %s)) ((leafBoxes t1 B0).getD i ([], [])))' % (('false' if HUGEH else HG), SIG, SIG))
A('      (hbOf ((leafBoxes t1 B0).getD i ([], []))) (rest1K1 sc ((leafBoxes t1 B0).getD i ([], []))) 24')
if GEN:
    A('      %s.ps (outsOf i) = true := by' % AT)
else:
    A('      %s.ps (outsOf i) = true ∧ no12 (outsOf i) = true := by' % AT)
A('  intro i hi')
A('  rw [len1] at hi')
A('  interval_cases i')
for i in range(len(L1)):
    A('  · exact s1_%d' % i)
A('')
if GEN:
    A('theorem nrS : ∀ i < (leafBoxes t1 B0).length, (outsOf i).all (fun sL => decide (sL.1 ≠ 8) && decide (sL.1 ≠ 9) &&')
    A('    decide (sL.1 ≠ 10) && decide (sL.1 ≠ 12)) = true := by')
    A('  intro i hi')
    A('  rw [len1] at hi')
    A('  interval_cases i <;> decide')
    A('')
if SEAM:
    assert len(SEAMUB) == len(L1) and all(T2[i_] is None for i_ in range(len(L1))), \
        ('--s1seam: one stage-2 box per stage-1 leaf (run with DMAX_S 0)', len(SEAMUB), len(L1))
    _sigmin = max(SEAMUB.values()) + 1
    SIGN = (-((-(SEAMV * SC).numerator) // (SEAMV * SC).denominator)) if SEAMV is not None else _sigmin
    assert SIGN >= _sigmin, ('--s1seam=V below the certified bound', SIGN, _sigmin)
    print('SEAM sigma_hi = %d / SC = %.12f (max leaf bound %.12f, %d stage-1 leaves)' % (SIGN, SIGN / SC, (_sigmin - 1) / SC, len(L1)), flush=True)
    _ib = [k_ for k_, l_ in enumerate(Lsrc) if l_.startswith('def B0 : BoxL :=')]
    assert len(_ib) == 1, ('--s1seam: def B0 line', len(_ib))
    Lsrc[_ib[0] + 1:_ib[0] + 1] = ['def sCen : Int := %d' % cs, 'def sRad : Int := %d' % sr,
                                   '/-- B0 from the record (dims 0 / 1 = dP.pc / dP.h) and the s-slab (sCen, sRad; dim 3 = 0 +- 0), for glue rewrites -/',
                                   'theorem B0_eq : B0 = ([dP.pc 0, dP.pc 1, sCen, 0], [dP.h 0, dP.h 1, sRad, 0]) := by decide +kernel']
    A('open MinkA.CoreK1')
    A('')
    A('/-- sigma_hi = sigN / SC -/')
    A('def sigN : Int := %d' % SIGN)
    A('')
    A('theorem hnoR3 : ∀ i < (leafBoxes t1 B0).length, ∀ sL ∈ outsOf i, sL.1 ≠ 8 ∧ sL.1 ≠ 9 ∧ sL.1 ≠ 10 := by')
    A('  intro i hi')
    A('  rw [len1] at hi')
    A('  interval_cases i <;> decide')
    A('')
    for i in range(len(L1)):
        A('set_option maxHeartbeats 0 in')
        A('theorem sm_%d : stage2PK 2 3 (hbOf %s) (outsOf %d) isRK1 (env2K1K 2 %s) 94 (MinkA.CoreK1.Seam.seamTail sigN) MinkA.CoreK1.Seam.seamFs 0 = true := by'
          % (i, B1 % i, i, B1 % i))
        A('  decide +kernel')
    A('')
    A('set_option maxHeartbeats 0 in')
    A('theorem hokS : ∀ i < (leafBoxes t1 B0).length, stage2PK 2 (2 + 1) (hbOf ((leafBoxes t1 B0).getD i ([], []))) (outsOf i) isRK1')
    A('    (env2K1K 2 ((leafBoxes t1 B0).getD i ([], []))) 94 (MinkA.CoreK1.Seam.seamTail sigN) MinkA.CoreK1.Seam.seamFs 0 = true := by')
    A('  intro i hi')
    A('  rw [len1] at hi')
    A('  interval_cases i')
    for i in range(len(L1)):
        A('  · exact sm_%d' % i)
    A('')
    A('/-- **the C-tail seam bound on this (record, sigma, slab)**: Re((bm1 + bm2 + bm3 + bm5) / bm5) <= sigN / SC on every source point -/')
    A('theorem seam (S : Set RG.GPt)')
    A('    (hS : ∀ p ∈ S, ∃ (r2 r3 : ℝ) (z : Nat → ℂ), (RCF2.EP.dS dP %s).inTight (dP.qOf r2 r3) (MinkA.CoreT1.zSOf %s z) ∧' % (SIG, SIG))
    A('      RG.Eng.PlainRowsZ r2 r3 (GBCore.liftZ false %s z) ∧ p.1 = GBCore.bkOfZ r2 r3 (GBCore.liftZ false %s z) ∧' % (SIG, SIG))
    A('      InBoxL 4 B0 (vec4 r2 r3 (chartK1 p)) ∧ ∃ r : ℝ, 0 < r ∧ p.2.2.2.2 = (r : ℂ)) :')
    A('    ∀ p ∈ S, GBCore.EndFactsGP p → ((p.1.bm1 + p.1.bm2 + p.1.bm3 + p.1.bm5) / p.1.bm5).re ≤ ((sigN : Int) : ℝ) / ((SC : Int) : ℝ) :=')
    A('  MinkA.CoreK1.Seam.seam_le_of_stage2 2 S (leafBoxes t1 B0).length (fun i => (leafBoxes t1 B0).getD i ([], [])) outsOf')
    A('    (MinkA.CoreK1.R5.hS1_PGG %s dP %s false sc t1 B0 outsOf S hS hok1) hnoR3 sigN hokS' % (AT, SIG))
    A('')
    A('end %s' % NS)
    A('')
    A('#print axioms %s.seam' % NS)
    Lsrc[1:1] = ['import MinkACoreK1SeamV1', 'import MinkACoreK1HS1SrcGV1']
    _XIMPS = [a_.split('=', 1)[1] for a_ in ARGV0 if a_.startswith('--import=')]
    if _XIMPS:
        Lsrc[1:1] = ['import %s' % m_ for m_ in _XIMPS]
    _txtS = '\n'.join(Lsrc) + '\n'
    _kit4_write(OUT, _ncdefs(_txtS))
    print('seam: wrote', OUT, 'lines', len(Lsrc), 'sigN', SIGN, flush=True)
    raise SystemExit(0)
if TZ:
    A('open MinkA.CoreK1')
    A('')
    A('theorem hnoR3 : ∀ i < (leafBoxes t1 B0).length, ∀ sL ∈ outsOf i, sL.1 ≠ 8 ∧ sL.1 ≠ 9 ∧ sL.1 ≠ 10 := by')
    A('  intro i hi')
    A('  rw [len1] at hi')
    A('  interval_cases i <;> decide')
    A('')
    for i in range(len(L1)):
        L2 = leaves(T2[i], L1[i])
        A('theorem len2_%d : (leafBoxes (t2Of %d) %s).length = %d := by rfl' % (i, i, B1 % i, len(L2)))
        for j in range(len(L2)):
            A('set_option maxHeartbeats 0 in')
            A('theorem tz_%d_%d : stage2PK 2 3 (hbOf %s) (outsOf %d) isRK1 (env2K1K 2 %s) 94 E1Leaf.TZ.tzTail E1Leaf.TZ.tzAtoms 0 = true := by'
              % (i, j, b2e(i, j), i, b2e(i, j)))
            A('  decide +kernel')
            A('theorem sk_%d_%d : sameK 2 %s %s = true := by decide' % (i, j, B1 % i, b2e(i, j)))
    A('')
    A('set_option maxHeartbeats 0 in')
    A('theorem hokT : ∀ i < (leafBoxes t1 B0).length, ∀ j < (leafBoxes (t2Of i) ((leafBoxes t1 B0).getD i ([], []))).length,')
    A('    stage2PK 2 (2 + 1) (hbOf %s) (outsOf i) isRK1 (env2K1K 2 %s) 94 E1Leaf.TZ.tzTail E1Leaf.TZ.tzAtoms 0 = true ∧' % (B2T, B2T))
    A('    sameK 2 ((leafBoxes t1 B0).getD i ([], [])) %s = true := by' % B2T)
    A('  intro i hi')
    A('  rw [len1] at hi')
    A('  interval_cases i')
    for i in range(len(L1)):
        L2 = leaves(T2[i], L1[i])
        A('  · intro j hj')
        A('    rw [len2_%d] at hj' % i)
        A('    interval_cases j')
        for j in range(len(L2)):
            A('    · exact ⟨tz_%d_%d, sk_%d_%d⟩' % (i, j, i, j))
    A('')
    A('/-- **the zeta-near-1 part of this (record, lift, slab)**: e1leaf1 TZ tail (16 zeta = 1 formulas) on every s-leaf -/')
    A('theorem killNear (c : RG.Eng.Cert) (hc : c.huge = %s) (hT : RG.Eng.TightOK c dP) (hnd : RG.Eng.ndOK c = true)' % HG)
    if HUGE:
        print('tz: huge record (hugeT stage 1): killNear / killTZ with hc : c.huge = true', flush=True)
    A('    (hpos : ∀ r2 r3 : ℝ, c.prect.memR r2 r3 → 0 < r2 ∧ 0 < r3) (Rg : Set RG.GPt)')
    A('    (hRg : ∀ p ∈ Rg, ∃ r : ℝ, 0 < r ∧ p.2.2.2.2 = (r : ℂ)) :')
    A('    RG.RestBoxKillAll {p | p ∈ RCF2.EP.cellGPP c dP %s B0 chartK1 Rg ∧ RCSTRIP.zetaNear1 p} :=' % SIG)
    A('  E1Leaf.TZ.restBoxKillAll_near_tz 2 (RCF2.EP.cellGPP c dP %s B0 chartK1 Rg) (leafBoxes t1 B0).length' % SIG)
    A('    (fun i => (leafBoxes t1 B0).getD i ([], [])) outsOf t2Of')
    A('    (hS1_PG %s c dP %s hT sc hnd hpos t1 B0 outsOf Rg hRg (by rw [hc]; exact hok1)) hnoR3 hokT' % (AT, SIG))
    A('')
    A('end %s' % NS)
    A('')
    A('#print axioms %s.killNear' % NS)
    Lsrc[1:1] = ['import E1Leaf.TZConsV1']
    _XIMPZ = [a_.split('=', 1)[1] for a_ in ARGV0 if a_.startswith('--import=')]
    if _XIMPZ:
        Lsrc[1:1] = ['import %s' % m_ for m_ in _XIMPZ]
    if TZS != set(range(16)):
        _tzl = '[%s]' % ', '.join(str(c_) for c_ in sorted(TZS))
        _o1 = '    RG.RestBoxKillAll {p | p ∈ RCF2.EP.cellGPP c dP %s B0 chartK1 Rg ∧ RCSTRIP.zetaNear1 p} :=' % SIG
        _o2 = '  E1Leaf.TZ.restBoxKillAll_near_tz 2 (RCF2.EP.cellGPP c dP %s B0 chartK1 Rg) (leafBoxes t1 B0).length' % SIG
        assert Lsrc.count(_o1) == 1 and Lsrc.count(_o2) == 1, '--tzlabels: killNear lines'
        Lsrc = [l_.replace('E1Leaf.TZ.tzAtoms 0 = true', '(E1Leaf.TZ.tzAtomsS %s) 0 = true' % _tzl) for l_ in Lsrc]
        Lsrc = [('    RG.RestBoxKillAll (E1Leaf.LabelPart.LabRegion (RCF2.EP.cellGPP c dP %s B0 chartK1 Rg) %s) :=' % (SIG, _tzl)) if l_ == _o1 else
                ('  E1Leaf.TZ.restBoxKillAll_near_tz_lab 2 (RCF2.EP.cellGPP c dP %s B0 chartK1 Rg) %s (by decide) (leafBoxes t1 B0).length' % (SIG, _tzl))
                if l_ == _o2 else l_ for l_ in Lsrc]
        Lsrc = [l_.replace('theorem killNear ', 'theorem killTZ ').replace('#print axioms %s.killNear' % NS, '#print axioms %s.killTZ' % NS)
                .replace('/-- **the zeta-near-1 part of this (record, lift, slab)**: e1leaf1 TZ tail (16 zeta = 1 formulas) on every s-leaf -/',
                         '/-- **the TZ part of this (record, lift, slab) on the labels %s** (e1leaf1 TZ tail, label-masked; LabRegion) -/' % _tzl)
                for l_ in Lsrc]
        Lsrc[1:1] = ['import E1Leaf.TZLabV1']
        print('tz: label-masked kill killTZ on LabRegion %s (E1Leaf.TZ.restBoxKillAll_near_tz_lab)' % _tzl, flush=True)
    _txtZ = '\n'.join(Lsrc) + '\n'
    _kit4_write(OUT, _ncdefs(_txtZ))
    print('tz: wrote', OUT, 'lines', len(Lsrc), '(killNear via E1Leaf.TZ.restBoxKillAll_near_tz)', flush=True)
    raise SystemExit(0)
for i in range(len(L1)):
    L2 = leaves(T2[i], L1[i])
    A('theorem len2_%d : (leafBoxes (t2Of %d) %s).length = %d := by rfl' % (i, i, B1 % i, len(L2)))
    if SPLIT:
        A('theorem lt94_%d : (outsOf %d).all (fun sL => decide (sL.1 < 94)) = true := by decide' % (i, i))
    for j in range(len(L2)):
        A('set_option maxHeartbeats 0 in')
        if i in BDL:
            A('theorem bd_%d_%d : stage2P 3 (hbOf %s) (outsOf %d) isRK1 (env2K1 %s) 94 bdTail bdFs 0 = true := by' % (i, j, b2e(i, j), i, b2e(i, j)))
            A('  decide +kernel')
            A('theorem s01_%d_%d : same01 %s %s = true := by decide' % (i, j, B1 % i, b2e(i, j)))
            continue
        A('theorem om_%d_%d : stage2P 3 (hbOf %s) (outsOf %d) isRK1 (env2K1 %s) 94 E1Leaf.K1NPQ2.k1npq2Tail'
          % (i, j, b2e(i, j), i, b2e(i, j)))
        A('    %s 0 = true := %s' % ((('(fsK1R2S (routeOf %d %d) S24)' if LABS else '(fsK1R2 (routeOf %d %d))') % (i, j)), '' if FAST else 'by'))
        A('  FastEval1.S2F3.stage2P_of_fast (by decide +kernel)' if FAST else '  decide +kernel')
        A('theorem s01_%d_%d : same01 %s %s = true := by decide' % (i, j, B1 % i, b2e(i, j)))
        if SPLIT and all(RT[i][j]):
            A('theorem nq_%d_%d : (noQ (routeOf %d %d) S24) = true := by decide' % (i, j, i, j))
            continue
        if SPLIT:
            A('set_option maxHeartbeats 0 in')
            A('theorem pA_%d_%d : stage2A (hbOf %s) (outsOf %d) isRK1 (env2K1 %s) 94 E1Leaf.QT4h2.qTail4h2A (midOf %d %d) = true := %s'
              % (i, j, b2e(i, j), i, b2e(i, j), i, j, '' if FAST else 'by'))
            A('  FastEval1.S2F3.stage2A_of_fast (by decide +kernel)' if FAST else '  decide +kernel')
        A('theorem cT_%d_%d : coverT %s (bTOf %d %d) 0 Tn = true := by decide' % (i, j, b2e(i, j), i, j))
        if not TMAX:
            A('theorem cU_%d_%d : coverT %s (bUOf %d %d) 0 Un = true := by decide' % (i, j, b2e(i, j), i, j))
        for tag, TT_, BB_, fs in ((('qT', T3, BT, 'fsTR'),) if TMAX else (('qT', T3, BT, 'fsTR'), ('qU', T4, BU, 'fsUR'))):
            tre = TT_[i][j]
            bx = BB_[i][j]
            nl = len(leaves(tre, bx))
            tOf = 't3Of' if tag == 'qT' else 't4Of'
            bOf = 'bTOf' if tag == 'qT' else 'bUOf'
            A('theorem len%s_%d_%d : (leafBoxes (%s %d %d) (%s %d %d)).length = %d := by rfl' % (tag, i, j, tOf, i, j, bOf, i, j, nl))
            if HOIST and SPLIT and not TWIN and not GROUP:
                _lbs = leaves(tre, bx)
                if tag == 'qT':
                    _need = set('hSqT1' if FASTC.get(tuple(map(tuple, lb_)), False) else 'hSqT' for lb_ in _lbs)
                    _vars = [v_ for v_ in (('hSqT1', 'E1Leaf.QT4h2.qTail4h2B1', 'fsT0RSH2'), ('hSqT', 'E1Leaf.QT4h2.qTail4h2B', 'fsTRSH2')) if v_[0] in _need]
                else:
                    _vars = [('hSqU', 'E1Leaf.QT4h2.qTail4h2B', 'fsURSH2')] if _lbs else []
                for (n_, t_, f_) in _vars:
                    A('set_option maxHeartbeats 0 in')
                    A('theorem %s_%d_%d : (readsOK (allowed3 (outsOf %d) (midOf %d %d) isRQ4) 565 %s 565 &&' % (n_, i, j, i, i, j, t_))
                    A('    fmReadsOK (allowed3 (outsOf %d) (midOf %d %d) isRQ4) 565 (565 + %s.length) (%s (routeOf %d %d) S24)) = true := by decide +kernel'
                      % (i, i, j, t_, f_, i, j))
            for kk in (range(nl) if not (GROUP and SPLIT and not TWIN) else []):
                lb = '((leafBoxes (%s %d %d) (%s %d %d)).getD %d ([], []))' % (tOf, i, j, bOf, i, j, kk)
                A('set_option maxHeartbeats 0 in')
                if SPLIT and tag == 'qT':
                    fast_ = FASTC.get(tuple(map(tuple, leaves(tre, bx)[kk])), False)
                    A('theorem %s_%d_%d_%d : (stage2Bq (hbOf %s) (outsOf %d) (midOf %d %d) isRQ4 (env2Q4 %s) 565 E1Leaf.QT4h2.qTail4h2B1'
                      % (tag, i, j, kk, lb, i, i, j, lb))
                    A('    (fsT0RSH2 (routeOf %d %d) S24) = true ∨ stage2Bq (hbOf %s) (outsOf %d) (midOf %d %d) isRQ4 (env2Q4 %s) 565'
                      % (i, j, lb, i, i, j, lb))
                    if TWIN:
                        win_ = WINC.get(tuple(map(tuple, leaves(tre, bx)[kk])), False)
                        A('    E1Leaf.QT4h2.qTail4h2B (fsTRSH2 (routeOf %d %d) S24) = true ∨ winOK twa twb %s = true) ∧ sameK 3 %s %s = true :='
                          % (i, j, lb, b2e(i, j), lb))
                        A('  ⟨%s, by decide⟩' % ('Or.inr (Or.inr (by decide))' if win_ else 'Or.inl (by decide +kernel)' if fast_
                                                  else 'Or.inr (Or.inl (by decide +kernel))'))
                    else:
                        A('    E1Leaf.QT4h2.qTail4h2B (fsTRSH2 (routeOf %d %d) S24) = true) ∧ sameK 3 %s %s = true :=' % (i, j, b2e(i, j), lb))
                        if HOIST:
                            A('  ⟨%s (UinfFast1.QTSplit.stage2Bq_of_split %s_%d_%d (by decide +kernel)), by decide⟩'
                              % ('Or.inl' if fast_ else 'Or.inr', 'hSqT1' if fast_ else 'hSqT', i, j))
                        else:
                            A('  ⟨%s (by decide +kernel), by decide⟩' % ('Or.inl' if fast_ else 'Or.inr'))
                    continue
                elif SPLIT:
                    A('theorem %s_%d_%d_%d : stage2Bq (hbOf %s) (outsOf %d) (midOf %d %d) isRQ4 (env2Q4 %s) 565 E1Leaf.QT4h2.qTail4h2B'
                      % (tag, i, j, kk, lb, i, i, j, lb))
                    A('    (%sSH2 (routeOf %d %d) S24) = true ∧ sameK 3 %s %s = true :=' % (fs, i, j, b2e(i, j), lb))
                    if HOIST and not TWIN:
                        A('  ⟨UinfFast1.QTSplit.stage2Bq_of_split hSqU_%d_%d (by decide +kernel), by decide⟩' % (i, j))
                        continue
                else:
                    A('theorem %s_%d_%d_%d : stage2P 4 (hbOf %s) (outsOf %d) isRQ4 (env2Q4 %s) 94 E1Leaf.QT4.qTail4'
                      % (tag, i, j, kk, lb, i, lb))
                    A('    (%s (routeOf %d %d)) 0 = true ∧ same01 %s %s = true :=' % (fs, i, j, B1 % i, lb))
                A('  ⟨by decide +kernel, by decide⟩')
            if GROUP and SPLIT and not TWIN:
                A('set_option maxHeartbeats 0 in')
            A('theorem %sall_%d_%d : ∀ k < (leafBoxes (%s %d %d) (%s %d %d)).length,' % (tag, i, j, tOf, i, j, bOf, i, j))
            if SPLIT and tag == 'qT':
                A('    (stage2Bq (hbOf ((leafBoxes (%s %d %d) (%s %d %d)).getD k ([], []))) (outsOf %d) (midOf %d %d) isRQ4'
                  % (tOf, i, j, bOf, i, j, i, i, j))
                A('      (env2Q4 ((leafBoxes (%s %d %d) (%s %d %d)).getD k ([], []))) 565 E1Leaf.QT4h2.qTail4h2B1 (fsT0RSH2 (routeOf %d %d) S24) = true ∨'
                  % (tOf, i, j, bOf, i, j, i, j))
                A('     stage2Bq (hbOf ((leafBoxes (%s %d %d) (%s %d %d)).getD k ([], []))) (outsOf %d) (midOf %d %d) isRQ4'
                  % (tOf, i, j, bOf, i, j, i, i, j))
                A('      (env2Q4 ((leafBoxes (%s %d %d) (%s %d %d)).getD k ([], []))) 565 E1Leaf.QT4h2.qTail4h2B (fsTRSH2 (routeOf %d %d) S24) = true%s) ∧'
                  % (tOf, i, j, bOf, i, j, i, j, (' ∨ winOK twa twb ((leafBoxes (%s %d %d) (%s %d %d)).getD k ([], [])) = true' % (tOf, i, j, bOf, i, j)) if TWIN else ''))
                A('      sameK 3 %s ((leafBoxes (%s %d %d) (%s %d %d)).getD k ([], [])) = true := by' % (b2e(i, j), tOf, i, j, bOf, i, j))
            elif SPLIT:
                A('    stage2Bq (hbOf ((leafBoxes (%s %d %d) (%s %d %d)).getD k ([], []))) (outsOf %d) (midOf %d %d) isRQ4'
                  % (tOf, i, j, bOf, i, j, i, i, j))
                A('      (env2Q4 ((leafBoxes (%s %d %d) (%s %d %d)).getD k ([], []))) 565 E1Leaf.QT4h2.qTail4h2B (%sSH2 (routeOf %d %d) S24) = true ∧'
                  % (tOf, i, j, bOf, i, j, fs, i, j))
                A('      sameK 3 %s ((leafBoxes (%s %d %d) (%s %d %d)).getD k ([], [])) = true := by' % (b2e(i, j), tOf, i, j, bOf, i, j))
            else:
                A('    stage2P 4 (hbOf ((leafBoxes (%s %d %d) (%s %d %d)).getD k ([], []))) (outsOf %d) isRQ4'
                  % (tOf, i, j, bOf, i, j, i))
                A('      (env2Q4 ((leafBoxes (%s %d %d) (%s %d %d)).getD k ([], []))) 94 E1Leaf.QT4.qTail4 (%s (routeOf %d %d)) 0 = true ∧'
                  % (tOf, i, j, bOf, i, j, fs, i, j))
                A('      same01 %s ((leafBoxes (%s %d %d) (%s %d %d)).getD k ([], [])) = true := by' % (B1 % i, tOf, i, j, bOf, i, j))
            if GROUP and SPLIT and not TWIN:
                A('  decide +kernel')
            else:
                A('  intro k hk')
                A('  rw [len%s_%d_%d] at hk' % (tag, i, j))
                A('  interval_cases k')
                for kk in range(nl):
                    A('  · exact %s_%d_%d_%d' % (tag, i, j, kk))
A('')
A('theorem hok2 : ∀ i < (leafBoxes t1 B0).length, ∀ j < (leafBoxes (t2Of i) ((leafBoxes t1 B0).getD i ([], []))).length,')
A('    stage2P 3')
A('      (hbOf ((leafBoxes (t2Of i) ((leafBoxes t1 B0).getD i ([], []))).getD j ([], []))) (outsOf i) isRK1')
A('      (env2K1 ((leafBoxes (t2Of i) ((leafBoxes t1 B0).getD i ([], []))).getD j ([], []))) 94 E1Leaf.K1NPQ2.k1npq2Tail')
A('      %s 0 = true ∧' % ('(fsK1R2S (routeOf i j) S24)' if LABS else '(fsK1R2 (routeOf i j))'))
A('    same01 ((leafBoxes t1 B0).getD i ([], [])) ((leafBoxes (t2Of i) ((leafBoxes t1 B0).getD i ([], []))).getD j ([], [])) = true ∧')
if SPLIT:
    A('    ((noQ (routeOf i j) S24) = true ∨ (')
    A('    stage2A (hbOf %s) (outsOf i) isRK1 (env2K1 %s) 94 E1Leaf.QT4h2.qTail4h2A (midOf i j) = true ∧' % (B2T, B2T))
    A('    (outsOf i).all (fun sL => decide (sL.1 < 94)) = true ∧')
A('    coverT ((leafBoxes (t2Of i) ((leafBoxes t1 B0).getD i ([], []))).getD j ([], [])) (bTOf i j) 0 Tn = true ∧')
if not TMAX:
    A('    coverT ((leafBoxes (t2Of i) ((leafBoxes t1 B0).getD i ([], []))).getD j ([], [])) (bUOf i j) 0 Un = true ∧')
if SPLIT:
    A('    (∀ k < (leafBoxes (t3Of i j) (bTOf i j)).length,')
    A('      (stage2Bq (hbOf ((leafBoxes (t3Of i j) (bTOf i j)).getD k ([], [])))')
    A('        (outsOf i) (midOf i j) isRQ4 (env2Q4 ((leafBoxes (t3Of i j) (bTOf i j)).getD k ([], []))) 565 E1Leaf.QT4h2.qTail4h2B1')
    A('        (fsT0RSH2 (routeOf i j) S24) = true ∨')
    A('       stage2Bq (hbOf ((leafBoxes (t3Of i j) (bTOf i j)).getD k ([], [])))')
    A('        (outsOf i) (midOf i j) isRQ4 (env2Q4 ((leafBoxes (t3Of i j) (bTOf i j)).getD k ([], []))) 565 E1Leaf.QT4h2.qTail4h2B')
    A('        (fsTRSH2 (routeOf i j) S24) = true%s) ∧ sameK 3 %s ((leafBoxes (t3Of i j) (bTOf i j)).getD k ([], [])) = true)%s'
      % (' ∨ winOK twa twb ((leafBoxes (t3Of i j) (bTOf i j)).getD k ([], [])) = true' if TWIN else '', B2T, ')) := by' if TMAX else ' ∧'))
    if not TMAX:
        A('    (∀ k < (leafBoxes (t4Of i j) (bUOf i j)).length,')
        A('      stage2Bq (hbOf ((leafBoxes (t4Of i j) (bUOf i j)).getD k ([], [])))')
        A('        (outsOf i) (midOf i j) isRQ4 (env2Q4 ((leafBoxes (t4Of i j) (bUOf i j)).getD k ([], []))) 565 E1Leaf.QT4h2.qTail4h2B')
        A('        (fsURSH2 (routeOf i j) S24) = true ∧ sameK 3 %s ((leafBoxes (t4Of i j) (bUOf i j)).getD k ([], [])) = true))) := by' % B2T)
else:
    A('    (∀ k < (leafBoxes (t3Of i j) (bTOf i j)).length,')
    A('      stage2P 4 (hbOf ((leafBoxes (t3Of i j) (bTOf i j)).getD k ([], [])))')
    A('        (outsOf i) isRQ4 (env2Q4 ((leafBoxes (t3Of i j) (bTOf i j)).getD k ([], []))) 94 E1Leaf.QT4.qTail4')
    A('        (fsTR (routeOf i j)) 0 = true ∧ same01 ((leafBoxes t1 B0).getD i ([], [])) ((leafBoxes (t3Of i j) (bTOf i j)).getD k ([], [])) = true) ∧')
    A('    (∀ k < (leafBoxes (t4Of i j) (bUOf i j)).length,')
    A('      stage2P 4 (hbOf ((leafBoxes (t4Of i j) (bUOf i j)).getD k ([], [])))')
    A('        (outsOf i) isRQ4 (env2Q4 ((leafBoxes (t4Of i j) (bUOf i j)).getD k ([], []))) 94 E1Leaf.QT4.qTail4')
    A('        (fsUR (routeOf i j)) 0 = true ∧ same01 ((leafBoxes t1 B0).getD i ([], [])) ((leafBoxes (t4Of i j) (bUOf i j)).getD k ([], [])) = true) := by')
A('  intro i hi')
A('  rw [len1] at hi')
A('  interval_cases i')
for i in range(len(L1)):
    L2 = leaves(T2[i], L1[i])
    A('  · intro j hj')
    A('    rw [len2_%d] at hj' % i)
    A('    interval_cases j')
    for j in range(len(L2)):
        if i in BDL:
            A('    · exact Or.inl ⟨bd_%d_%d, s01_%d_%d⟩' % (i, j, i, j))
        elif SPLIT and all(RT[i][j]):
            A('    · exact ⟨om_%d_%d, s01_%d_%d, Or.inl nq_%d_%d⟩' % (i, j, i, j, i, j))
        elif SPLIT:
            if TMAX:
                A('    · exact ⟨om_%d_%d, s01_%d_%d, Or.inr ⟨pA_%d_%d, lt94_%d, cT_%d_%d, qTall_%d_%d⟩⟩' % (i, j, i, j, i, j, i, i, j, i, j))
            else:
                A('    · exact ⟨om_%d_%d, s01_%d_%d, Or.inr ⟨pA_%d_%d, lt94_%d, cT_%d_%d, cU_%d_%d, qTall_%d_%d, qUall_%d_%d⟩⟩'
                  % (i, j, i, j, i, j, i, i, j, i, j, i, j, i, j))
        else:
            A('    · exact ⟨om_%d_%d, s01_%d_%d, cT_%d_%d, cU_%d_%d, qTall_%d_%d, qUall_%d_%d⟩' % (i, j, i, j, i, j, i, j, i, j, i, j))
A('')
A('/-- **the kill of this (record, lift, slab)**: give the production certificate and its facts -/')
A('theorem kill (c : RG.Eng.Cert) (hc : c.huge = %s) (hT : RG.Eng.TightOK c dP) (hnd : RG.Eng.ndOK c = true)' % HG)
A('    (hpos : ∀ r2 r3 : ℝ, c.prect.memR r2 r3 → 0 < r2 ∧ 0 < r3) (Rg : Set RG.GPt)')
A('    (hRg : ∀ p ∈ Rg, ∃ r : ℝ, 0 < r ∧ p.2.2.2.2 = (r : ℂ)) :')
A('    RG.RestBoxKillAll (RCF2.EP.cellGPP c dP %s B0 chartK1 Rg) :=' % SIG)
if SPLIT:
    if GEN:
        Lsrc.pop()
        Lsrc.pop()
        Lsrc.pop()
        CG = '(RCF2.EP.cellGPP c dP %s B0 chartK1 Rg)' % SIG
        A('    (hpos : ∀ r2 r3 : ℝ, c.prect.memR r2 r3 → 0 < r2 ∧ 0 < r3) (Rg : Set RG.GPt) (hRg : ∀ p ∈ Rg, ∃ r : ℝ, 0 < r ∧ p.2.2.2.2 = (r : ℂ))')
        if S12M:
            A('    (hS12 : ∀ p ∈ %s, GBCore.EndFactsGP p → ∀ (r2 r3 : ℝ) (z : Nat → ℂ),' % CG)
            A('      p.1 = GBCore.bkOfZ r2 r3 (GBCore.liftZ c.huge %s z) → RCF2.a2p p = GBCore.liftZ c.huge %s z 0)' % (SIG, SIG))
        if REGION:
            A('    (hReg : ∀ p ∈ %s, p ∈ E1Leaf.QT4.LabelRegion %d %s %s)' % (CG, _zi, _tf(_sa), _tf(_sr)))
            A('    (heps : ∀ p ∈ %s, GBCore.EndFactsGP p → ∀ rho eps : ℂ, RCF2.BaseRel p rho eps → (eps = -1 ↔ %s = true))' % (CG, _tf(_e)))
            HLABG = '(hLab_of_region %d %s %s %s %s hReg heps)' % (_zi, _tf(_sa), _tf(_sr), _tf(_e), CG)
        else:
            A('    (hLab : ∀ p ∈ %s, GBCore.EndFactsGP p → ∀ (s : ℝ) (a2v : ℂ), 0 < s → p.2.2.2.2 = ((s ^ 2 : ℝ) : ℂ) →' % CG)
            A('      %s → ∀ rho eps : ℂ, RCF2.BaseRel p rho eps →' % ('a2v = RCF2.a2p p' if S12M else 'RCF2.a2p p ^ 2 = a2v ^ 2'))
            A('        E1Leaf.QT4.labelIdx s a2v (RCF2.zetap p) (RCF2.alphap p) rho eps (RCF2.a2p p) ∈ SLAB)')
            HLABG = 'hLab'
        A('    : RG.RestBoxKillAll %s :=' % CG)
        A('  %s %s SLAB %s Tn Un (by unfold Tn; norm_num) (by unfold SC Un Tn; norm_num)'
          % ('restBoxKillAll_K1crossLGP_gen2SH2S12' if S12M else 'restBoxKillAll_K1crossLGP_gen2SH2', CG, SLT))
        A('    (leafBoxes t1 B0).length (fun i => (leafBoxes t1 B0).getD i ([], [])) outsOf t2Of routeOf midOf bTOf bUOf t3Of t4Of')
        A('    (%s %s c dP %s hT sc hnd hpos t1 B0 outsOf Rg hRg (by rw [hc]; exact hok1)%s)'
          % ('hS1_PG_S12' if S12M else 'hS1_PG', AT, SIG, ' hS12' if S12M else ''))
        A('    (hnoR_PG t1 B0 outsOf nrS) %s hok2' % HLABG)
    elif HUGEH:
        A('  JK2Red.K1H2.restBoxKillAll_K1crossLGP2SH2_PGH SLAB %s %s c hc dP %s hT sc hnd hpos Tn Un (by unfold Tn; norm_num) (by unfold SC Un Tn; norm_num)' % (SLT, AT, SIG))
        A('    t1 B0 outsOf t2Of routeOf midOf bTOf bUOf t3Of t4Of Rg hRg hok1 hok2')
    else:
        A('  restBoxKillAll_K1crossLGP2SH2_PG SLAB %s %s c dP %s hT sc hnd hpos Tn Un (by unfold Tn; norm_num) (by unfold SC Un Tn; norm_num)' % (SLT, AT, SIG))
        A('    t1 B0 outsOf t2Of routeOf midOf bTOf bUOf t3Of t4Of Rg hRg (by rw [hc]; exact hok1) hok2')
else:
    A('  restBoxKillAll_K1crossLGP2_PG %s c dP %s hT sc hnd hpos Tn Un (by unfold Tn; norm_num) (by unfold SC Un Tn; norm_num)' % (AT, SIG))
    A('    t1 B0 outsOf t2Of routeOf bTOf bUOf t3Of t4Of Rg hRg (by rw [hc]; exact hok1) hok2')
A('')
A('end %s' % NS)
A('')
A('#print axioms %s.kill' % NS)
if PACKED:
    Lsrc[1:1] = ['import MinkAPackV1']
if FAST:
    Lsrc[1:1] = ['import FastEval1.S2X3Eq']
if HOIST and not GROUP:
    Lsrc[1:1] = ['import UinfFast1.QTSplit']
_XIMP = [a_.split('=', 1)[1] for a_ in ARGV0 if a_.startswith('--import=')]
if _XIMP:
    Lsrc[1:1] = ['import %s' % m_ for m_ in _XIMP]
_txt = '\n'.join(Lsrc) + '\n'
if NOISE:
    _o1n = 'Rcp2.stage1P2 false (RCF2.EP.dS dP %s) 2 ' % SIG
    assert _txt.count(_o1n) == len(L1) + 1, ('--noise rewrite: stage1P2 occurrences', _txt.count(_o1n), len(L1))
    _txt = _txt.replace(_o1n, 'MinkALeaf.Noise.stage1P2N (RCF2.EP.dS dP %s) ' % SIG)
    _o2n = None if S12M else '(hS1_PG %s c dP %s hT sc hnd hpos t1 B0 outsOf Rg hRg (by rw [hc]; exact hok1))' % (AT, SIG)
    assert not (S12M and R5HF), '--noise --s12: plain programs only (hS1_PGN_S12W; no --r5hf)'
    assert _o2n is None or _txt.count(_o2n) == 1, ('--noise rewrite: hS1_PG term', _txt.count(_o2n))
    if R5HF:
        import re as _re8n
        _txt, _r1n = _re8n.subn(r'\(rest1K1 sc (\(\(leafBoxes t1 B0\)\.getD (?:\d+|i) \(\[\], \[\]\)\))\)',
                                lambda m_: '(rest1K1H20N (RCF2.EP.dS dP %s) (oOf (kdOfP (RCF2.EP.dS dP %s)) %s) sc %s)' % (SIG, SIG, m_.group(1), m_.group(1)), _txt)
        assert _r1n >= 2, ('--noise --r5hf rest rewrite', _r1n)
        _txt = _txt.replace(_o2n, '(hS1_PG20N %s c hc dP %s hT sc hnd hpos t1 B0 outsOf Rg hRg hok1)' % (AT, SIG))
        _txt = _txt.replace('import MinkACoreK1HS1PGV1\n', 'import MinkACoreK1HS1PGV1\nimport MinkACoreK1HS1PG20NV1\n', 1)
        print('noise + r5hf: %d rest1K1H20N rewrites, kill via hS1_PG20N (RAtomsQ20 %s)' % (_r1n, AT), flush=True)
    else:
        if _o2n:
            _txt = _txt.replace(_o2n, '(hS1_PGN %s c hc dP %s hT sc hnd hpos t1 B0 outsOf Rg hRg hok1)' % (AT, SIG))
        _txt = _txt.replace('import MinkACoreK1HS1PGV1\n', 'import MinkACoreK1HS1PGV1\nimport MinkACoreK1HS1PGNV1\n', 1)
    print('noise: %d stage-1 decides via MinkALeaf.Noise.stage1P2N (kx 14), kill via hS1_PGN' % len(L1), flush=True)
if R5HF and not NOISE:
    import re as _re8
    assert not HUGE, '--r5hf: plain records only (hS1_PG20 takes c.huge = false)'
    _txt, _r1 = _re8.subn(r'\(rest1K1 sc (\(\(leafBoxes t1 B0\)\.getD (?:\d+|i) \(\[\], \[\]\)\))\)',
                          lambda m_: '(rest1K1H20 (RCF2.EP.dS dP %s) (oOf (kdOfP (RCF2.EP.dS dP %s)) %s) sc %s)' % (SIG, SIG, m_.group(1), m_.group(1)), _txt)
    _r2 = _txt.count('(hS1_PG %s c dP ' % AT)
    assert _r1 >= 2 and _r2 == 1, ('--r5hf rewrite', _r1, _r2)
    _txt = _txt.replace('(hS1_PG %s c dP ' % AT, '(hS1_PG20 %s c hc dP ' % AT)
    _txt = _txt.replace('import MinkACoreK1HS1PGV1\n', 'import MinkACoreK1HS1PGV1\nimport MinkACoreK1HS1PG20V1\n', 1)
    print('r5hf: %d rest1K1H20 rewrites, kill via hS1_PG20 (RAtomsQ20 %s)' % (_r1, AT), flush=True)
if LABS:
    import re as _re
    _txt = _re.sub(r'\((fsTR|fsUR) \(routeOf ([^)]*)\)\)', r'(\1S (routeOf \2) S24)', _txt)
    _txt = _txt.replace(' S24)', ' SLAB)')
    _txt = _txt.replace('restBoxKillAll_K1crossLGP2_PG ', 'restBoxKillAll_K1crossLGP2S_PG SLAB %s ' % SLT)
    _txt = _txt.replace('t4Of Rg hRg (by rw [hc]; exact hok1) hok2', 't4Of Rg hRg hLab (by rw [hc]; exact hok1) hok2')
    _txt = _txt.replace('t4Of Rg hRg hok1 hok2', 't4Of Rg hRg hLab hok1 hok2')
    _txt = _txt.replace("    (hRg : ∀ p ∈ Rg, ∃ r : ℝ, 0 < r ∧ p.2.2.2.2 = (r : ℂ)) :\n",
                        "    (hRg : ∀ p ∈ Rg, ∃ r : ℝ, 0 < r ∧ p.2.2.2.2 = (r : ℂ))\n"
                        "    (hLab : ∀ p ∈ Rg, GBCore.EndFactsGP p → ∀ (s : ℝ) (a2v : ℂ), 0 < s → p.2.2.2.2 = ((s ^ 2 : ℝ) : ℂ) →\n"
                        "      RCF2.a2p p ^ 2 = a2v ^ 2 → ∀ rho eps : ℂ, RCF2.BaseRel p rho eps →\n"
                        "        E1Leaf.QT4.labelIdx s a2v (RCF2.zetap p) (RCF2.alphap p) rho eps (RCF2.a2p p) ∈ SLAB) :\n")
    _txt = _txt.replace('per-label K1-NPQ2 / Q core leaves (`restBoxKillAll_K1crossLGP2_PG`', 'per-label K1-NPQ2 / Q core leaves on the label set SLAB (`restBoxKillAll_K1crossLGP2S_PG`')
    if GEN or (COARSEN and HUGEH):
        import re as _re2
        _txt = _re2.sub(r'\benv2K1\b', 'env2K1K 2', _txt)
        _txt = _re2.sub(r'\benv2Q4\b', 'env2Q4K 2', _txt)
        _txt = _re2.sub(r'\bcoverT\b', 'coverTK 2', _txt)
        _txt = _re2.sub(r'\bsame01\b', 'sameK 2', _txt)
    if REGION and not GEN:
        _txt = _txt.replace('t4Of Rg hRg hLab (by rw [hc]; exact hok1) hok2',
                            't4Of Rg hRg (hLab_of_region %d %s %s %s Rg hReg heps) (by rw [hc]; exact hok1) hok2'
                            % (_zi, _tf(_sa), _tf(_sr), _tf(_e)))
        _txt = _txt.replace('t4Of Rg hRg hLab hok1 hok2',
                            't4Of Rg hRg (hLab_of_region %d %s %s %s Rg hReg heps) hok1 hok2' % (_zi, _tf(_sa), _tf(_sr), _tf(_e)))
        _old = ("    (hLab : ∀ p ∈ Rg, GBCore.EndFactsGP p → ∀ (s : ℝ) (a2v : ℂ), 0 < s → p.2.2.2.2 = ((s ^ 2 : ℝ) : ℂ) →\n"
                "      RCF2.a2p p ^ 2 = a2v ^ 2 → ∀ rho eps : ℂ, RCF2.BaseRel p rho eps →\n"
                "        E1Leaf.QT4.labelIdx s a2v (RCF2.zetap p) (RCF2.alphap p) rho eps (RCF2.a2p p) ∈ SLAB) :\n")
        assert _txt.count(_old) == 1
        _txt = _txt.replace(_old, "    (hReg : ∀ p ∈ Rg, p ∈ E1Leaf.QT4.LabelRegion %d %s %s)\n"
                            "    (heps : ∀ p ∈ Rg, GBCore.EndFactsGP p → ∀ rho eps : ℂ, RCF2.BaseRel p rho eps → (eps = -1 ↔ %s = true)) :\n"
                            % (_zi, _tf(_sa), _tf(_sr), _tf(_e)))
    _txt = _txt.replace('SLAB', SLEAN)
if COARSEN:
    _lines = _txt.split('\n')

    def _cidx(pred, start=0, stop=None):
        for k_ in range(start, len(_lines) if stop is None else stop):
            if pred(_lines[k_]):
                return k_
        raise SystemExit('coarsen post-process: marker not found')
    _lines[1:1] = ['import MinkACoreK1CoarsenGV1'] + (['import MinkACoreK1Gen2SH2V1', 'import MonoProd1.PG5HXV1'] if HUGEH else []) \
        + (['import MinkACoreK1Gen2SH2S12T0V1'] if S12M else [])
    k_ = _cidx(lambda s_: s_ == 'def t1 : Tr := Tr.lf')
    _lines[k_] = 'def t1 : Tr := %s' % tr_text(t1F)
    a_ = _cidx(lambda s_: s_.startswith('-- stage-1 literals per stage-1 leaf'))
    b_ = _cidx(lambda s_: s_.startswith('def outsOf (i : Nat) : List (Nat × CTM) := outsL.getD i []'), a_)
    _rows = []
    for i_ in range(len(L1F)):
        _lt = LITSF[i_]
        _rows.append('  [' + ',\n   '.join('(%d, (%s,\n     %s))' % (s_, tm_text(_lt[s_][0]), tm_text(_lt[s_][1])) for s_ in OUTS) + ']')
    _gtxt = '[' + ',\n  '.join('(%d, (%s,\n     %s))' % (s_, tm_text(GLITS[s_][0]), tm_text(GLITS[s_][1])) for s_ in OUTS) + ']'
    _lines[a_:b_ + 1] = ['-- fine stage-1 literals per fine leaf (F1 tree t1)', 'set_option maxHeartbeats 0 in',
                         'def outsL : List (List (Nat × CTM)) := [\n' + ',\n'.join(_rows) + ']',
                         'def outsOf (i : Nat) : List (Nat × CTM) := outsL.getD i []',
                         '-- the coarse literals on B0: whole-box stage-1 polynomial part, remainder certified by coarseOK',
                         'set_option maxHeartbeats 0 in', 'def outsG : List (Nat × CTM) := ' + _gtxt,
                         'def outsOfC (i : Nat) : List (Nat × CTM) := outsG']
    a_ = _cidx(lambda s_: s_.startswith('theorem len1 :'))
    b_ = _cidx(lambda s_: s_.startswith('theorem len2_0 :'), a_)
    _B1 = '((leafBoxes t1 B0).getD %d ([], []))'
    _fb = ['theorem len1 : (leafBoxes t1 B0).length = %d := by rfl' % len(L1F)]
    for i_ in range(len(L1F)):
        _fb += ['set_option maxHeartbeats 0 in',
                'theorem s1_%d : Rcp2.stage1P2 %s (RCF2.EP.dS dP %s) 2 (oOf (kdOfP (RCF2.EP.dS dP %s)) %s) (hbOf %s) (rest1K1 sc %s) 24'
                % (i_, ('false' if HUGEH else HG), SIG, SIG, _B1 % i_, _B1 % i_, _B1 % i_),
                '    %s.ps (outsOf %d) = true := by decide +kernel' % (ATQ, i_)]
    _fb += ['', 'theorem hok1 : ∀ i < (leafBoxes t1 B0).length,',
            '    Rcp2.stage1P2 %s (RCF2.EP.dS dP %s) 2 (oOf (kdOfP (RCF2.EP.dS dP %s)) ((leafBoxes t1 B0).getD i ([], [])))' % (('false' if HUGEH else HG), SIG, SIG),
            '      (hbOf ((leafBoxes t1 B0).getD i ([], []))) (rest1K1 sc ((leafBoxes t1 B0).getD i ([], []))) 24',
            '      %s.ps (outsOf i) = true := by' % ATQ, '  intro i hi', '  rw [len1] at hi', '  interval_cases i']
    _fb += ['  · exact s1_%d' % i_ for i_ in range(len(L1F))]
    _fb += ['', 'theorem nrS : ∀ i < (leafBoxes t1 B0).length, (outsOf i).all (fun sL => decide (sL.1 ≠ 8) && decide (sL.1 ≠ 9) &&',
            '    decide (sL.1 ≠ 10) && decide (sL.1 ≠ 12)) = true := by', '  intro i hi', '  rw [len1] at hi', '  interval_cases i <;> decide',
            '', 'theorem nrG : outsG.all (fun sL => decide (sL.1 ≠ 8) && decide (sL.1 ≠ 9) && decide (sL.1 ≠ 10) && decide (sL.1 ≠ 12))',
            '    = true := by decide', 'set_option maxHeartbeats 0 in',
            'theorem hchk : ∀ i < (leafBoxes t1 B0).length, coarseOK ((leafBoxes t1 B0).getD i ([], [])) (outsOf i) B0 outsG = true :=',
            '  coarseOK_all (leafBoxes t1 B0).length (fun i => (leafBoxes t1 B0).getD i ([], [])) outsOf B0 outsG (by decide +kernel)', '']
    if HUGEH:
        _fb += ['theorem no37 : ∀ i < (leafBoxes t1 B0).length, ∀ sL ∈ outsOf i, sL.1 < 3 ∨ 7 < sL.1 := by',
                '  intro i hi', '  rw [len1] at hi', '  interval_cases i <;> decide', '']
    _lines[a_:b_] = _fb
    a_ = _cidx(lambda s_: s_.startswith('theorem len2_0 :'))
    b_ = _cidx(lambda s_: s_.startswith('/-- **the kill of this'), a_)
    for k_ in range(a_, b_):
        t_ = _lines[k_]
        t_ = t_.replace('((leafBoxes t1 B0).getD i ([], []))', 'B0').replace('((leafBoxes t1 B0).getD 0 ([], []))', 'B0')
        t_ = t_.replace('(leafBoxes t1 B0).length', '1').replace('(outsOf ', '(outsOfC ')
        _lines[k_] = t_
    _lines[a_:b_] = [t_ for t_ in _lines[a_:b_] if t_.strip() != 'rw [len1] at hi']
    a_ = _cidx(lambda s_: s_.startswith('/-- **the kill of this'))
    b_ = _cidx(lambda s_: s_ == 'end %s' % NS, a_)
    _CG = '(RCF2.EP.cellGPP c dP %s B0 chartK1 Rg)' % SIG
    for k_ in range(a_, b_):
        t_ = _lines[k_]
        if '(leafBoxes t1 B0).length (fun i => (leafBoxes t1 B0).getD i ([], [])) outsOf t2Of' in t_:
            t_ = t_.replace('(leafBoxes t1 B0).length (fun i => (leafBoxes t1 B0).getD i ([], [])) outsOf t2Of',
                            '1 (fun _ => B0) outsOfC t2Of')
        elif t_.startswith('    (hS1_PG ') or t_.startswith('    (hS1_PG_S12 ') or t_.startswith('    (hS1_PG20 '):
            t_ = ('    (hS1_coarsenG %s %s (leafBoxes t1 B0).length (fun i => (leafBoxes t1 B0).getD i ([], [])) outsOf\n'
                  '      %s B0 outsG hchk)' % ('PvS12' if S12M else 'PvGen', _CG, t_.strip()))
        t_ = t_.replace('(hnoR_PG t1 B0 outsOf nrS)', '(hnoR_coarse outsG nrG)')
        _lines[k_] = t_
    if HUGEH:
        a_ = _cidx(lambda s_: s_.startswith('/-- **the kill of this'))
        b_ = _cidx(lambda s_: s_ == 'end %s' % NS, a_)
        _lines[a_:b_] = [
            '/-- **the coarsened kill of this huge (record, lift, slab)**: fine stage 1 MonoProd1.PG5HX.hS1_of_hS1X_PGH, coarse stage 2 gen2SH2 -/',
            'theorem kill (c : RG.Eng.Cert) (hc : c.huge = true) (hT : RG.Eng.TightOK c dP) (hnd : RG.Eng.ndOK c = true)',
            '    (hpos : ∀ r2 r3 : ℝ, c.prect.memR r2 r3 → 0 < r2 ∧ 0 < r3) (Rg : Set RG.GPt) (hRg : ∀ p ∈ Rg, ∃ r : ℝ, 0 < r ∧ p.2.2.2.2 = (r : ℂ))',
            '    (hLab : ∀ p ∈ %s, GBCore.EndFactsGP p → ∀ (s : ℝ) (a2v : ℂ), 0 < s → p.2.2.2.2 = ((s ^ 2 : ℝ) : ℂ) →' % _CG,
            '      RCF2.a2p p ^ 2 = a2v ^ 2 → ∀ rho eps : ℂ, RCF2.BaseRel p rho eps →',
            '        E1Leaf.QT4.labelIdx s a2v (RCF2.zetap p) (RCF2.alphap p) rho eps (RCF2.a2p p) ∈ %s) :' % SLEAN,
            '    RG.RestBoxKillAll %s :=' % _CG,
            '  restBoxKillAll_K1crossLGP_gen2SH2 %s %s %s Tn Un (by unfold Tn; norm_num) (by unfold SC Un Tn; norm_num)' % (_CG, SLEAN, SLT),
            '    1 (fun _ => B0) outsOfC t2Of routeOf midOf bTOf bUOf t3Of t4Of',
            '    (hS1_coarsenG PvGen %s (leafBoxes t1 B0).length (fun i => (leafBoxes t1 B0).getD i ([], [])) outsOf' % _CG,
            '      (MonoProd1.PG5HX.hS1_of_hS1X_PGH %s c hc dP %s hT sc hnd hpos t1 B0 outsOf Rg hRg hok1 no37) B0 outsG hchk)' % (ATQ, SIG),
            '    (hnoR_coarse outsG nrG) hLab hok2', '']
    _txt = '\n'.join(_lines)
if COARSEN and (GEN or HUGEH):
    import re as _re7
    _a0 = _txt.index('    (hS1_coarsenG ')
    _a1 = _txt.index(' B0 outsG hchk)', _a0) + len(' B0 outsG hchk)')
    _term = _txt[_a0 + 4:_a1]
    _PV = 'PvS12' if S12M else 'PvGen'
    _kd = _txt.index('theorem kill ')
    _hl = _txt.index('    (hLab : ', _kd)
    _bind = _txt[_kd + len('theorem kill '):_hl].rstrip()
    _names, _dep = [], 0
    for _ix, _ch in enumerate(_bind):
        if _ch == '(':
            if _dep == 0:
                _names.append(_re7.match(r'\w+', _bind[_ix + 1:]).group(0))
            _dep += 1
        elif _ch == ')':
            _dep -= 1
    _CGt = '(RCF2.EP.cellGPP c dP %s B0 chartK1 Rg)' % SIG
    _st = ('/-- the coarse stage-1 hypothesis of this leaf (exported, e.g. for per-cell ball lemmas via MinkALeaf.memT_dev) -/\n'
           'theorem hS1C ' + _bind + ' :\n'
           '    ∀ p ∈ %s, GBCore.EndFactsGP p → ∃ i < 1, ∃ (val : Nat → ℂ) (x : Nat → ℝ),\n'
           '      InBoxL (2 + 1) B0 x ∧ 0 < x 2 ∧ p.2.2.2.2 = (((x 2) ^ 2 : ℝ) : ℂ) ∧\n'
           '      (∀ sL ∈ outsG, cmemT 2 sL.2 (fun d => x d - ((B0.1.getD d 0 : Int) : ℝ) / ((SC : Int) : ℝ)) (val sL.1)) ∧ %s val p :=\n'
           '  %s\n\n' % (_CGt, _PV, _term.replace('\n      ', '\n    ')))
    _txt = _txt[:_a0 + 4] + '(hS1C ' + ' '.join(_names) + ')' + _txt[_a1:]
    _kdoc = _txt.rindex('/-- **the', 0, _txt.index('theorem kill '))
    _txt = _txt[:_kdoc] + _st + _txt[_kdoc:]
    print('coarsen: exported hS1C (%s), kill uses (hS1C %s)' % (_PV, ' '.join(_names)), flush=True)
if S1J:
    assert GEN and SPLIT, '--s1mod needs --gen --split'
    _lines = _txt.split('\n')

    def _jdx(pred, start=0):
        for k_ in range(start, len(_lines)):
            if pred(_lines[k_]):
                return k_
        raise SystemExit('s1mod post-process: marker not found')
    _NC = len(L1)
    _lines[1:1] = ['import %s' % S1IMP, 'import MonoProd1.SlabRV1', 'import MinkACoreK1CoarsenGV1'] + (['import E1Leaf.LabelPartV1'] if LABS == 'all' else [])
    a_ = _jdx(lambda s_: s_.startswith('/-- the tight record'))
    b_ = _jdx(lambda s_: s_.startswith('def outsOf (i : Nat) : List (Nat × CTM) := outsL.getD i []'), a_)
    S1FINE = '--s1fine' in ARGV0
    S1ATQ = ([a_.split('=', 1)[1] for a_ in ARGV0 if a_.startswith('--s1atq=')] or ['JK2Red.R5htF3HV1.atqH'])[0]
    _AOF = ('(fun k => (leafBoxes %s.t1 %s.B0).getD k ([], []))' % (S1MOD, S1MOD)) if S1FINE else ('%s.bGOf' % S1MOD)
    _OAF = ('%s.outsOf' % S1MOD) if S1FINE else ('%s.outsGOf' % S1MOD)
    _lines[a_:b_ + 1] = ['def Tn : Int := %d' % Tn, 'def Un : Int := %d' % Un, 'def t1 : Tr := %s.%s' % (S1MOD, 't1' if S1FINE else 'tC'),
                         'def B0 : BoxL := %s' % box_text(B0),
                         'def outsOf (i : Nat) : List (Nat × CTM) := MonoProd1.SlabR.bumpOuts 64 (%s i)' % _OAF]
    if S1FINE:
        _lines[1:1] = ['import MonoProd1.PG5HXV1', 'import %s' % S1ATQ.rsplit('.', 1)[0].replace('.', '')]
    a_ = _jdx(lambda s_: s_.startswith('theorem len1 :'))
    b_ = _jdx(lambda s_: s_.startswith('theorem len2_0 :'), a_)
    _lines[a_:b_] = ['theorem h0 : boxSubN 4 B0 %s.B0 = true := by decide' % S1MOD, '', 'set_option maxHeartbeats 0 in',
                     'theorem hok : ∀ k < %d, MonoProd1.SlabR.slabOK (%s k) (%s k) ((leafBoxes t1 B0).getD k ([], [])) (outsOf k) B0 = true :='
                     % (_NC, _AOF, _OAF),
                     '  MonoProd1.SlabR.slabOK_all %d %s %s (fun k => (leafBoxes t1 B0).getD k ([], [])) outsOf B0 (by decide +kernel)'
                     % (_NC, _AOF, _OAF), '',
                     ] + (['theorem lenS : (leafBoxes %s.t1 %s.B0).length = %d := by rfl' % (S1MOD, S1MOD, _NC), ''] if S1FINE else []) + [
                     'theorem hnoRS : ∀ i < %d, ∀ sL ∈ outsOf i, sL.1 ≠ 8 ∧ sL.1 ≠ 9 ∧ sL.1 ≠ 10 ∧ sL.1 ≠ 12 := by decide' % _NC, '']
    _txt = '\n'.join(_lines).replace('(leafBoxes t1 B0).length', '%d' % _NC)
    _lines = [l_ for l_ in _txt.split('\n') if l_.strip() != 'rw [len1] at hi']
    a_ = _jdx(lambda s_: s_.startswith('/-- **the kill of this'))
    b_ = _jdx(lambda s_: s_ == 'end %s' % NS, a_)
    _CG = '(RCF2.EP.cellGPP c %s.dP %s B0 chartK1 Rg)' % (S1MOD, SIG)
    _lines[a_:b_] = [
        '/-- **the kill of this slab of the shared-stage-1 record** (stage 1 `%s.hS1G`, slab plug-in `MonoProd1.SlabR.hS1_slabM`) -/' % S1MOD,
        'theorem kill (c : RG.Eng.Cert) (hhuge : c.huge = true) (hT : RG.Eng.TightOK c %s.dP) (hnd : RG.Eng.ndOK c = true)' % S1MOD,
        '    (hpos : ∀ r2 r3 : ℝ, c.prect.memR r2 r3 → 0 < r2 ∧ 0 < r3) (Rg : Set RG.GPt) (hRg : ∀ p ∈ Rg, ∃ r : ℝ, 0 < r ∧ p.2.2.2.2 = (r : ℂ))',
        '    (hLab : ∀ p ∈ %s, GBCore.EndFactsGP p → ∀ (s : ℝ) (a2v : ℂ), 0 < s → p.2.2.2.2 = ((s ^ 2 : ℝ) : ℂ) →' % _CG,
        '      RCF2.a2p p ^ 2 = a2v ^ 2 → ∀ rho eps : ℂ, RCF2.BaseRel p rho eps →',
        '        E1Leaf.QT4.labelIdx s a2v (RCF2.zetap p) (RCF2.alphap p) rho eps (RCF2.a2p p) ∈ %s)' % SLEAN,
        '    : RG.RestBoxKillAll %s :=' % _CG,
        '  restBoxKillAll_K1crossLGP_gen2SH2 %s %s %s Tn Un (by unfold Tn; norm_num) (by unfold SC Un Tn; norm_num)' % (_CG, SLEAN, SLT),
        '    %d (fun i => (leafBoxes t1 B0).getD i ([], [])) outsOf t2Of routeOf midOf bTOf bUOf t3Of t4Of' % _NC,
        '    (MonoProd1.SlabR.hS1_slabM PvGen c %s.dP %s Rg %s.B0 B0 %d %s %s (fun i => (leafBoxes t1 B0).getD i ([], [])) outsOf h0'
        % (S1MOD, SIG, S1MOD, _NC, _AOF, _OAF),
        (('      (fun p hp hef => by have h := MonoProd1.PG5HX.hS1_of_hS1X_PGH %s c hhuge %s.dP %s hT %s.sc hnd hpos %s.t1 %s.B0 %s.outsOf Rg hRg %s.hok1 %s.hno37 p hp hef; rw [lenS] at h; exact h) hok)'
          % (S1ATQ, S1MOD, SIG, S1MOD, S1MOD, S1MOD, S1MOD, S1MOD, S1MOD)) if S1FINE else ('      (%s.hS1G c hhuge hT hnd hpos Rg hRg) hok)' % S1MOD)),
        '    hnoRS hLab hok2', '']
    _txt = '\n'.join(_lines)
    print('s1mod: slab kill via MonoProd1.SlabR.hS1_slabM PvGen (%s.hS1G) -> gen2SH2, nC %d' % (S1MOD, _NC), flush=True)
if SIDE and not S1J:
    _lines = _txt.split('\n')

    def _idx(pred, start=0):
        for k_ in range(start, len(_lines)):
            if pred(_lines[k_]):
                return k_
        raise SystemExit('sidecar post-process: marker not found')
    _lines[1:1] = ['import %s' % S1MOD, 'import E1Leaf.LabelPartV1']
    a_ = _idx(lambda s_: s_.startswith('/-- the tight record'))
    b_ = _idx(lambda s_: s_.startswith('def outsOf (i : Nat) : List (Nat × CTM) := outsL.getD i []'), a_)
    _lines[a_:b_ + 1] = ['def Tn : Int := %d' % Tn, 'def Un : Int := %d' % Un, 'def t1 : Tr := %s.T' % S1MOD,
                         ('def B0 : BoxL := %s.B0' % S1MOD) if SIDE.get('generic') else 'def B0 : BoxL := HS1Ck.rootBoxCk %s.rec %s.sc %s.sh' % (S1MOD, S1MOD, S1MOD),
                         'def outsOf (i : Nat) : List (Nat × CTM) := %s.outsOf i' % S1MOD]
    a_ = _idx(lambda s_: s_.startswith('theorem len1 :'))
    b_ = _idx(lambda s_: s_.startswith('theorem nrS :'), a_)
    _lines[a_ + 1:b_] = ['']
    a_ = _idx(lambda s_: s_.startswith('/-- **the kill of this'))
    b_ = _idx(lambda s_: s_ == 'end %s' % NS, a_)
    _BS = ('%s.Bset' % S1MOD) if SIDE.get('generic') else '(HS1Ck.BsetCk [%s.rec] %s.sc %s.sh)' % (S1MOD, S1MOD, S1MOD)
    _HL = ('(fun p _ _ s a2v _ _ _ rho eps _ => E1Leaf.LabelPart.labelIdx_mem_allIdx s a2v _ _ rho eps _)'
           if LABS == 'all' else 'hLab')
    _lines[a_:b_] = ['/-- **the kill of this CertOKCk stage-1 record** (stage 1 `%s.hS1`) -/' % S1MOD,
                     ('theorem kill : RG.RestBoxKillAll %s :=' % _BS) if LABS == 'all' else
                     ('theorem kill (hLab : ∀ p ∈ %s, GBCore.EndFactsGP p → ∀ (s : ℝ) (a2v : ℂ), 0 < s → p.2.2.2.2 = ((s ^ 2 : ℝ) : ℂ) →\n'
                      '      RCF2.a2p p ^ 2 = a2v ^ 2 → ∀ rho eps : ℂ, RCF2.BaseRel p rho eps →\n'
                      '        E1Leaf.QT4.labelIdx s a2v (RCF2.zetap p) (RCF2.alphap p) rho eps (RCF2.a2p p) ∈ %s) :\n'
                      '    RG.RestBoxKillAll %s :=' % (_BS, SLEAN, _BS)),
                     '  restBoxKillAll_K1crossLGP_gen2SH2 %s %s %s Tn Un (by unfold Tn; norm_num) (by unfold SC Un Tn; norm_num)'
                     % (_BS, SLEAN, SLT),
                     '    (leafBoxes t1 B0).length (fun i => (leafBoxes t1 B0).getD i ([], [])) outsOf t2Of routeOf midOf bTOf bUOf t3Of t4Of',
                     '    %s.hS1 (hnoR_PG t1 B0 outsOf nrS) %s hok2' % (S1MOD, _HL), '']
    _txt = '\n'.join(_lines)
if TM3:
    for _o, _n, _min in (('Rcp2.stage1P2 ', 'TM3S1.P3.stage1P3 ', 2), ('(hS1_PG ', '(hS1_PG3 ', 1)):
        if _txt.count(_o) < _min:
            raise SystemExit('--tm3 rewrite: %r found %d times' % (_o, _txt.count(_o)))
        _txt = _txt.replace(_o, _n)
    _ls = _txt.split('\n')
    _ls[1:1] = ['import MinkACoreK1HS1PG3V1']
    _txt = '\n'.join(_ls)
    print('tm3: stage1P3 decides + hS1_PG3 emitted (build with LPF=minkA tools/lp_pg3_v1.txt)', flush=True)
if ROT and HUGEH:
    _o0 = '(hS1_PG %s c dP %s hT sc hnd hpos t1 B0 outsOf Rg hRg (by rw [hc]; exact hok1))' % (AT, SIG)
    if _txt.count(_o0) != 1:
        raise SystemExit('--rot --hugeH rewrite: %r found %d times' % (_o0, _txt.count(_o0)))
    _txt = _txt.replace(_o0, '(JK2Red.PGHXR.hS1_of_hS1X_PGHR %s c hc dP %s hT sc hnd hpos t1 B0 outsOf Rg hRg hok1 no37)' % (AT, SIG))
    _kd0 = _txt.index('/-- **the kill of this')
    _txt = (_txt[:_kd0] + 'theorem no37 : ∀ i < (leafBoxes t1 B0).length, ∀ sL ∈ outsOf i, sL.1 < 3 ∨ 7 < sL.1 := by\n'
            '  intro i hi\n  rw [len1] at hi\n  interval_cases i <;> decide\n\n' + _txt[_kd0:])
    _txt = _txt.replace('import JK2RedK1HugeSH2V1\n', 'import JK2RedK1HugeSH2V1\nimport JK2RedPGHXRV1\n', 1)
    print('rot+hugeH: kill via JK2Red.PGHXR.hS1_of_hS1X_PGHR (RAtomsQH %s, stage1P2R false, no37)' % AT, flush=True)
if ROT:
    for _o, _n, _min in (('Rcp2.stage1P2 ', 'MPBR.StageR.stage1P2R ', 2), ('(hT : RG.Eng.TightOK c dP)', '(hT : MPBR.TightR.TightOKR c dP)', 1),
                         ('(hpos : ∀ r2 r3 : ℝ, c.prect.memR r2 r3 → 0 < r2 ∧ 0 < r3)',
                          '(hpos : ∀ r2 r3 : ℝ, c.prect.memR (RGC1H4.EngR.sOf r2 r3) (RGC1H4.EngR.dOf r2 r3) → 0 < r2 ∧ 0 < r3)', 1),
                         ('RCF2.EP.cellGPP c dP', 'MPBR.StageR.cellGPPR c dP', 1), ('(hS1_PG ', '(MPBR.StageR.hS1_PGR ', 0 if (HUGEH or S12M) else 1)):
        if _txt.count(_o) < _min:
            raise SystemExit('--rot rewrite: %r found %d times' % (_o, _txt.count(_o)))
        _txt = _txt.replace(_o, _n)
    _ls = _txt.split('\n')
    _ls[1:1] = ['import MPBR.StageR']
    _txt = '\n'.join(_ls)
    print('rot: stage1P2R / hS1_PGR / cellGPPR / TightOKR emitted (build on minkH1 lp_mpb_m_v1.txt)', flush=True)
if EVEN:
    import re as _re6
    _HMM = {'atqR5hkV1': ('hM_atqR5hkV1', 'MinkACoreK1HS1XPG2V1'), 'atqR5htHV1': ('hM_atqR5htHV1', 'MinkACoreK1HMHugeV1'),
            'atqR5htFHV1': ('hM_atqR5htFHV1', 'MinkACoreK1HMHugeV1'), 'atqR5htFHV2': ('hM_atqR5htFHV2', 'MinkACoreK1HMHugeV1')}
    _hm = _HMM.get(ATQ.split('.')[-1])
    if _hm is None:
        raise SystemExit('--even: no hM lemma known for atoms %s (add it to _HMM)' % ATQ)
    _ev = '(E1Leaf.LabelLaw.evenOf %s)' % SLEAN
    _txt, _n1 = _re6.subn(r'\((fsK1R2S|fsT0RSH2|fsTRSH2|fsURSH2) \(routeOf ([^()]*)\) ' + _re6.escape(SLEAN) + r'\)',
                          lambda m_: '(%s (routeOf %s) %s)' % (m_.group(1), m_.group(2), _ev), _txt)
    _txt, _n2 = _re6.subn(r'noQ \(routeOf ([^()]*)\) ' + _re6.escape(SLEAN) + r'(?=[\s)])',
                          lambda m_: 'noQ (routeOf %s) %s' % (m_.group(1), _ev), _txt)
    _ob = ('(Rg : Set RG.GPt)\n    (hRg : ∀ p ∈ Rg, ∃ r : ℝ, 0 < r ∧ p.2.2.2.2 = (r : ℂ))\n'
           '    (hLab : ∀ p ∈ Rg, GBCore.EndFactsGP p → ∀ (s : ℝ) (a2v : ℂ), 0 < s → p.2.2.2.2 = ((s ^ 2 : ℝ) : ℂ) →\n'
           '      RCF2.a2p p ^ 2 = a2v ^ 2 → ∀ rho eps : ℂ, RCF2.BaseRel p rho eps →\n'
           '        E1Leaf.QT4.labelIdx s a2v (RCF2.zetap p) (RCF2.alphap p) rho eps (RCF2.a2p p) ∈ %s) :\n' % SLEAN)
    _nb = ('(Rg0 : Set RG.GPt)\n    (hRg0 : ∀ p ∈ Rg0, ∃ r : ℝ, 0 < r ∧ p.2.2.2.2 = (r : ℂ))\n'
           '    (hMono : ∀ p ∈ Rg0, GBCore.EndFactsGP p → ∀ rho eps eps3 : ℂ, RCF2.BaseRel3 p rho eps eps3 → eps = 1 ∧ eps3 = 1) :\n')
    _oc = '    RG.RestBoxKillAll (RCF2.EP.cellGPP c dP %s B0 chartK1 Rg) :=' % SIG
    _ncl = '    RG.RestBoxKillAll (RCF2.EP.cellGPP c dP %s B0 chartK1 (E1Leaf.LabelPart.LabRegion Rg0 %s)) :=' % (SIG, SLEAN)
    if HUGEH:
        _ok = '  JK2Red.K1H2.restBoxKillAll_K1crossLGP2SH2_PGH %s ' % SLEAN
        _nk = "  JK2Red.K1H2.restBoxKillAll_K1crossLGP2SH2_PGH_evenE1' %s " % SLEAN
        _oa, _na = 't4Of Rg hRg hLab hok1 hok2', 't4Of Rg0 hRg0 %s hMono hok1 hok2' % _hm[0]
    else:
        _ok = '  restBoxKillAll_K1crossLGP2SH2_PG %s ' % SLEAN
        _nk = "  restBoxKillAll_K1crossLGP2SH2_PG_evenE1' %s " % SLEAN
        _oa, _na = 't4Of Rg hRg hLab (by rw [hc]; exact hok1) hok2', 't4Of Rg0 hRg0 %s hMono (by rw [hc]; exact hok1) hok2' % _hm[0]
    for _o, _n in ((_ob, _nb), (_oc, _ncl), (_ok, _nk), (_oa, _na)):
        if _txt.count(_o) != 1:
            raise SystemExit('--even rewrite: pattern count %d for %r' % (_txt.count(_o), _o[:80]))
        _txt = _txt.replace(_o, _n)
    _ls = _txt.split('\n')
    _ls[1:1] = ['import E1Leaf.LabelPartEvenHV1' if HUGEH else 'import E1Leaf.LabelPartEvenV1', 'import %s' % _hm[1]]
    _txt = '\n'.join(_ls)
    print('even: %d mask rewrites, %d noQ rewrites; kill via %s_evenE1\'' % (_n1, _n2, 'PGH' if HUGEH else 'PG'), flush=True)
SRCSET = '--srcset' in ARGV0
if SRCSET:
    assert GEN and SPLIT and not (HUGEH or NOISE or R5HF or COARSEN or ROT or S1ONLY or S1EXPORT or TAIL2 or N1T or SIDE or '--s12w' in ARGV0), \
        '--srcset: --gen --split [--labels ..] [--region ..] [--tmin / --twin] only (kill over a point source S via hS1_PGG)'
    _hk1 = ('theorem kill (c : RG.Eng.Cert) (hc : c.huge = %s) (hT : RG.Eng.TightOK c dP) (hnd : RG.Eng.ndOK c = true)\n'
            '    (hpos : ∀ r2 r3 : ℝ, c.prect.memR r2 r3 → 0 < r2 ∧ 0 < r3) (Rg : Set RG.GPt) (hRg : ∀ p ∈ Rg, ∃ r : ℝ, 0 < r ∧ p.2.2.2.2 = (r : ℂ))\n' % HG)
    assert _txt.count(_hk1) == 1, ('--srcset: kill header', _txt.count(_hk1))
    _txt = _txt.replace(_hk1,
        'theorem kill (S : Set RG.GPt)\n'
        '    (hS : ∀ p ∈ S, ∃ (r2 r3 : ℝ) (z : Nat → ℂ), (RCF2.EP.dS dP %s).inTight (dP.qOf r2 r3) (MinkA.CoreT1.zSOf %s z) ∧\n'
        '      RG.Eng.PlainRowsZ r2 r3 (GBCore.liftZ %s %s z) ∧ p.1 = GBCore.bkOfZ r2 r3 (GBCore.liftZ %s %s z) ∧\n'
        '      InBoxL 4 B0 (vec4 r2 r3 (chartK1 p)) ∧ ∃ r : ℝ, 0 < r ∧ p.2.2.2.2 = (r : ℂ))\n' % (SIG, SIG, HG, SIG, HG, SIG))
    _cg = '(RCF2.EP.cellGPP c dP %s B0 chartK1 Rg)' % SIG
    if S12M:
        _o12 = ('    (hS12 : ∀ p ∈ %s, GBCore.EndFactsGP p → ∀ (r2 r3 : ℝ) (z : Nat → ℂ),\n'
                '      p.1 = GBCore.bkOfZ r2 r3 (GBCore.liftZ c.huge %s z) → RCF2.a2p p = GBCore.liftZ c.huge %s z 0)\n' % (_cg, SIG, SIG))
        assert _txt.count(_o12) == 1, ('--srcset --s12: hS12 binder', _txt.count(_o12))
        _txt = _txt.replace(_o12,
            '    (hS12P : ∀ p ∈ S, GBCore.EndFactsGP p → ∀ (r2 r3 : ℝ) (z : Nat → ℂ),\n'
            '      (RCF2.EP.dS dP %s).inTight (dP.qOf r2 r3) (MinkA.CoreT1.zSOf %s z) → RG.Eng.PlainRowsZ r2 r3 (GBCore.liftZ %s %s z) →\n'
            '      p.1 = GBCore.bkOfZ r2 r3 (GBCore.liftZ %s %s z) → RCF2.a2p p = GBCore.liftZ %s %s z 0)\n' % (SIG, SIG, HG, SIG, HG, SIG, HG, SIG))
    _ncg = _txt.count(_cg)
    assert _ncg >= 2, ('--srcset: cell-set uses', _ncg)
    _txt = _txt.replace(_cg, 'S')
    if S12M:
        _o1s = '(hS1_PG_S12 %s c dP %s hT sc hnd hpos t1 B0 outsOf Rg hRg (by rw [hc]; exact hok1) hS12)' % (AT, SIG)
        assert _txt.count(_o1s) == 1, ('--srcset --s12: hS1_PG_S12 term', _txt.count(_o1s))
        _txt = _txt.replace(_o1s, '(MinkA.CoreK1.R5.hS1_PGG_S12 %s dP %s %s sc t1 B0 outsOf S hS hok1 hS12P)' % (AT, SIG, HG))
        _txt = _txt.replace('import MinkACoreK1HS1PGS12V1\n', 'import MinkACoreK1HS1PGS12V1\nimport MinkACoreK1HS1PGS12V2\n', 1)
    else:
        _o1s = '(hS1_PG %s c dP %s hT sc hnd hpos t1 B0 outsOf Rg hRg (by rw [hc]; exact hok1))' % (AT, SIG)
        assert _txt.count(_o1s) == 1, ('--srcset: hS1_PG term', _txt.count(_o1s))
        _txt = _txt.replace(_o1s, '(MinkA.CoreK1.R5.hS1_PGG %s dP %s %s sc t1 B0 outsOf S hS hok1)' % (AT, SIG, HG))
    _imp1 = 'import MinkACoreK1HS1PGS12V1\n' if S12M else 'import MinkACoreK1HS1PGV1\n'
    assert _txt.count(_imp1) == 1, ('--srcset: import line', _imp1)
    _txt = _txt.replace(_imp1, _imp1 + 'import MinkACoreK1HS1SrcGV1\n', 1)
    _kt = _txt.split('theorem kill (S', 1)[1].split('#print axioms', 1)[0]
    assert 'Rg' not in _kt and 'c.huge' not in _kt and 'hT ' not in _kt, '--srcset: leftover c / Rg / hT in the kill'
    print('srcset: kill over a point source S via MinkA.CoreK1.R5.hS1_PGG (%d cell-set uses -> S)' % _ncg, flush=True)
S12W = '--s12w' in ARGV0
if S12W and ROT:
    assert S12M and GEN and SPLIT and not (SRCSET or HUGEH), '--rot --s12w: with --s12 --gen --split (plain-chart rotated records)'
    _cgR = '(MPBR.StageR.cellGPPR c dP %s B0 chartK1 Rg)' % SIG
    _o12 = ('    (hS12 : ∀ p ∈ %s, GBCore.EndFactsGP p → ∀ (r2 r3 : ℝ) (z : Nat → ℂ),\n'
            '      p.1 = GBCore.bkOfZ r2 r3 (GBCore.liftZ c.huge %s z) → RCF2.a2p p = GBCore.liftZ c.huge %s z 0)\n' % (_cgR, SIG, SIG))
    assert _txt.count(_o12) == 1, ('--rot --s12w: hS12 binder', _txt.count(_o12))
    _txt = _txt.replace(_o12,
        '    (hS12W : ∀ p ∈ %s, GBCore.EndFactsGP p → ∀ (r2 r3 : ℝ) (z : Nat → ℂ),\n'
        '      dP.prect.memR (RGC1H4.EngR.sOf r2 r3) (RGC1H4.EngR.dOf r2 r3) → c.prect.memR (RGC1H4.EngR.sOf r2 r3) (RGC1H4.EngR.dOf r2 r3) →\n'
        '      c.inBox (c.qOf (RGC1H4.EngR.sOf r2 r3) (RGC1H4.EngR.dOf r2 r3)) z →\n'
        '      RGC1H4.EngR.rowsR c (c.qOf (RGC1H4.EngR.sOf r2 r3) (RGC1H4.EngR.dOf r2 r3)) z →\n'
        '      p.1 = GBCore.bkOfZ r2 r3 (GBCore.liftZ c.huge %s z) → RCF2.a2p p = GBCore.liftZ c.huge %s z 0)\n' % (_cgR, SIG, SIG))
    _o13 = '(hS1_PG_S12 %s c dP %s hT sc hnd hpos t1 B0 outsOf Rg hRg (by rw [hc]; exact hok1) hS12)' % (AT, SIG)
    assert _txt.count(_o13) == 1, ('--rot --s12w: hS1_PG_S12 term', _txt.count(_o13))
    _txt = _txt.replace(_o13, '(MinkA.CoreK1.RotS12.hS1_PGR_S12W %s c dP %s hT sc hnd hpos t1 B0 outsOf Rg hRg (by rw [hc]; exact hok1) hS12W)' % (AT, SIG))
    assert _txt.count('import MinkACoreK1HS1PGS12V1\n') == 1, '--rot --s12w: import line'
    _txt = _txt.replace('import MinkACoreK1HS1PGS12V1\n', 'import MinkACoreK1HS1PGS12V1\nimport MinkACoreK1RotS12V1\n', 1)
    print('rot s12w: kill takes the rotated witness-form hS12W (MinkA.CoreK1.RotS12.hS1_PGR_S12W, MinkACoreK1RotS12V1)', flush=True)
    S12W = False
if S12W:
    assert S12M and GEN and SPLIT and not SRCSET, '--s12w: with --s12 --gen --split (cell-set kill); --srcset --s12 has the witness form already'
    _cg = '(RCF2.EP.cellGPP c dP %s B0 chartK1 Rg)' % SIG
    _o12 = ('    (hS12 : ∀ p ∈ %s, GBCore.EndFactsGP p → ∀ (r2 r3 : ℝ) (z : Nat → ℂ),\n'
            '      p.1 = GBCore.bkOfZ r2 r3 (GBCore.liftZ c.huge %s z) → RCF2.a2p p = GBCore.liftZ c.huge %s z 0)\n' % (_cg, SIG, SIG))
    assert _txt.count(_o12) == 1, ('--s12w: hS12 binder', _txt.count(_o12))
    _txt = _txt.replace(_o12,
        '    (hS12W : ∀ p ∈ %s, GBCore.EndFactsGP p → ∀ (r2 r3 : ℝ) (z : Nat → ℂ),\n'
        '      dP.prect.memR r2 r3 → c.prect.memR r2 r3 → c.inBox (c.qOf r2 r3) z → c.rows (c.qOf r2 r3) z →\n'
        '      p.1 = GBCore.bkOfZ r2 r3 (GBCore.liftZ c.huge %s z) → RCF2.a2p p = GBCore.liftZ c.huge %s z 0)\n' % (_cg, SIG, SIG))
    _o13 = '(hS1_PG_S12 %s c dP %s hT sc hnd hpos t1 B0 outsOf Rg hRg (by rw [hc]; exact hok1) hS12)' % (AT, SIG)
    assert _txt.count(_o13) == 1, ('--s12w: hS1_PG_S12 term', _txt.count(_o13))
    if NOISE:
        _txt = _txt.replace(_o13, '(MinkA.CoreK1.R5.hS1_PGN_S12W %s c hc dP %s hT sc hnd hpos t1 B0 outsOf Rg hRg hok1 hS12W)' % (AT, SIG))
        _txt = _txt.replace('\n', '\nimport MinkACoreK1HS1PGNS12V1\n', 1)
        print('noise + s12w: kill takes hS1_PGN_S12W (MinkACoreK1HS1PGNS12V1)', flush=True)
    else:
        _txt = _txt.replace(_o13, '(MinkA.CoreK1.R5.hS1_PG_S12W %s c dP %s hT sc hnd hpos t1 B0 outsOf Rg hRg (by rw [hc]; exact hok1) hS12W)' % (AT, SIG))
    assert _txt.count('import MinkACoreK1HS1PGS12V1\n') == 1, '--s12w: import line'
    _txt = _txt.replace('import MinkACoreK1HS1PGS12V1\n', 'import MinkACoreK1HS1PGS12V1\nimport MinkACoreK1HS1PGS12V2\n', 1)
    print('s12w: kill takes the witness-form hS12W (hS1_PG_S12W, MinkACoreK1HS1PGS12V2)', flush=True)
if '--s12w' in ARGV0 and COARSEN:
    _fixc = 0
    for _cgc in ('(RCF2.EP.cellGPP c dP %s B0 chartK1 Rg)' % SIG, '(MPBR.StageR.cellGPPR c dP %s B0 chartK1 Rg)' % SIG):
        _oldc = ('    (hS12 : ∀ p ∈ %s, GBCore.EndFactsGP p → ∀ (r2 r3 : ℝ) (z : Nat → ℂ),\n'
                 '      p.1 = GBCore.bkOfZ r2 r3 (GBCore.liftZ c.huge %s z) → RCF2.a2p p = GBCore.liftZ c.huge %s z 0) :\n' % (_cgc, SIG, SIG))
        if _txt.count(_oldc) == 1:
            _k0 = _txt.index('    (hS12W : ∀ p ∈ %s' % _cgc)
            _k1 = _txt.index(' z 0)\n', _k0) + len(' z 0)\n')
            _txt = _txt.replace(_oldc, _txt[_k0:_k1][:-1] + ' :\n')
            _fixc += 1
    _occ = '(hS1C c hc hT hnd hpos Rg hRg hS12)'
    _ncc = _txt.count(_occ)
    _txt = _txt.replace(_occ, '(hS1C c hc hT hnd hpos Rg hRg hS12W)')
    assert _fixc == 1 and _ncc == 1 and 'hS12)' not in _txt and '(hS12 :' not in _txt, ('--s12w --coarsen: hS1C binder / call', _fixc, _ncc)
    print('s12w + coarsen: hS1C binder and the kill call patched to hS12W', flush=True)
if TMIN:
    import re as _re5
    _KN = 'restBoxKillAll_K1crossLGP_gen2SH2S12' if S12M else 'restBoxKillAll_K1crossLGP_gen2SH2'
    if _txt.count(_KN + ' ') != 1:
        raise SystemExit('--tmin Lean emission: needs a gen2SH2 kill (--gen --split, --sidecar, or --hugeH --coarsen; no --s12)')
    _q = TMINQ[0]
    _T0T = '(%d / %d : ℝ)' % (_q.numerator, _q.denominator)
    _ls = _txt.split('\n')
    _ls[1:1] = ['import MinkACoreK1Gen2SH2WinV1' if TWIN else 'import MinkACoreK1Gen2SH2S12T0V1' if S12M else 'import MinkACoreK1Gen2SH2T0V1']
    _k = next(k_ for k_, l_ in enumerate(_ls) if l_.startswith('def Tn : Int := '))
    _ls[_k + 1:_k + 1] = ['def t0n : Int := %d' % T0N] + (['def twa : Int := %d' % TWA, 'def twb : Int := %d' % TWB] if TWIN else [])
    _k = next(k_ for k_, l_ in enumerate(_ls) if l_.startswith('/-- **the') and 'kill' in l_ and k_ > _k)
    _ls[_k:_k] = ['theorem t0n_le : ((t0n : Int) : ℝ) / ((SC : Int) : ℝ) ≤ %s := by' % _T0T, '  unfold t0n SC', '  norm_num', '']
    if TWIN:
        _TA = '(%d / %d : ℝ)' % (TWINQ[0].numerator, TWINQ[0].denominator)
        _TB = '(%d / %d : ℝ)' % (TWINQ[1].numerator, TWINQ[1].denominator)
        _ls[_k + 4:_k + 4] = ['theorem twa_ge : %s ≤ ((twa : Int) : ℝ) / ((SC : Int) : ℝ) := by' % _TA, '  unfold twa SC', '  norm_num', '',
                      'theorem twb_le : ((twb : Int) : ℝ) / ((SC : Int) : ℝ) ≤ %s := by' % _TB, '  unfold twb SC', '  norm_num', '',
                      'theorem lowWin_conv (p : RG.GPt) (h : E1Leaf.QT4h2.OutWinT %s %s %s p) :' % (_T0T, _TA, _TB),
                      '    E1Leaf.QT4h2.OutWinT (((t0n : Int) : ℝ) / ((SC : Int) : ℝ)) (((twa : Int) : ℝ) / ((SC : Int) : ℝ))',
                      '      (((twb : Int) : ℝ) / ((SC : Int) : ℝ)) p := by',
                      '  obtain ⟨t, ht, hM⟩ := h', '  refine ⟨t, ?_, hM⟩', '  rcases ht with ⟨h1, h2⟩ | h3',
                      '  · exact Or.inl ⟨lt_of_le_of_lt t0n_le h1, le_trans h2 twa_ge⟩', '  · exact Or.inr (lt_of_le_of_lt twb_le h3)', '']
    _txt = '\n'.join(_ls)
    _n = len(_re5.findall(r'\(bTOf (?:\d+ \d+|i j)\) 0 Tn = true', _txt))
    assert _n >= 1, 'tmin: no t-cover statements found'
    _txt = _re5.sub(r'\(bTOf (\d+ \d+|i j)\) 0 Tn = true', r'(bTOf \1) t0n Tn = true', _txt)
    _a = _txt.index('theorem kill')
    _hd, _kl = _txt[:_a], _txt[_a:]
    _m = _re5.search(r'[ \t]*\n?[ \t]*:[ \t]*\n?[ \t]*RG\.RestBoxKillAll (.*?) :=', _kl)
    _B = _m.group(1)
    if TWIN:
        _kl = (_kl[:_m.start()] + '\n    (hLowWin : ∀ p ∈ %s, GBCore.EndFactsGP p → E1Leaf.QT4h2.OutWinT %s %s %s p) :\n    RG.RestBoxKillAll %s :='
               % (_B, _T0T, _TA, _TB, _B) + _kl[_m.end():])
    else:
        _kl = (_kl[:_m.start()] + '\n    (hLow : ∀ p ∈ %s, GBCore.EndFactsGP p → E1Leaf.LowT %s p) :\n    RG.RestBoxKillAll %s :=' % (_B, _T0T, _B)
               + _kl[_m.end():])
    if TWIN:
        _kl, _c1 = _re5.subn(_KN + r' (.*?) Tn Un \(by unfold Tn; norm_num\)',
                             _KN + r'_win \1 t0n twa twb Tn Un (by unfold t0n twb; norm_num) (by unfold Tn; norm_num)', _kl, count=1)
    else:
        _kl, _c1 = _re5.subn(_KN + r' (.*?) Tn Un \(by unfold Tn; norm_num\)',
                             _KN + r'_t0 \1 t0n Tn Un (by unfold Tn; norm_num)', _kl, count=1)
    _HLW = ('(fun p hp hef => (fun ⟨t, ht, hM⟩ => ⟨t, lt_of_le_of_lt t0n_le ht, hM⟩ : E1Leaf.LowT %s p →'
            ' E1Leaf.LowT (((t0n : Int) : ℝ) / ((SC : Int) : ℝ)) p) (hLow p hp hef))' % _T0T)
    if TWIN:
        _HLW = '(fun p hp hef => lowWin_conv p (hLowWin p hp hef))'
    _kl, _c2 = _re5.subn(r'(nr[SG]\)|hnoRS) ', lambda m_: m_.group(1) + ' ' + _HLW + ' ', _kl, count=1)
    assert _c1 == 1 and _c2 == 1, ('tmin kill rewrite', _c1, _c2)
    _txt = _hd + _kl
    print('tmin: t0n = %d (= floor(%s * SC)), %d t-cover statements from t0n' % (T0N, _T0T, _n))
if TMAX:
    _THT = '(%d / %d : ℝ)' % (TMAXQ[0].numerator, TMAXQ[0].denominator)
    _o = 'restBoxKillAll_K1crossLGP_gen2SH2_t0 '
    assert _txt.count(_o) == 1, ('--tmax: _t0 consumer call', _txt.count(_o))
    _txt = _txt.replace(_o, 'restBoxKillAll_K1crossLGP_gen2SH2_tw ')
    for _o, _n in ((' t0n Tn Un (by unfold Tn; norm_num) (by unfold SC Un Tn; norm_num)', ' t0n Tn (by unfold Tn; norm_num)'),
                   (' midOf bTOf bUOf t3Of t4Of', ' midOf bTOf t3Of'),
                   ('(hLow p hp hef)) ', '(hLow p hp hef)) (fun p hp hef t ht => le_trans (hHigh p hp hef t ht) thn_ge) ')):
        assert _txt.count(_o) == 1, ('--tmax kill rewrite', _o, _txt.count(_o))
        _txt = _txt.replace(_o, _n)
    import re as _re9
    _m9 = _re9.search(r'\n    \(hLow : ∀ p ∈ (.*?), GBCore\.EndFactsGP p → E1Leaf\.LowT (.*?) p\) :\n', _txt)
    assert _m9, '--tmax: hLow binder'
    _txt = (_txt[:_m9.end() - 3] + '\n    (hHigh : ∀ p ∈ %s, GBCore.EndFactsGP p → ∀ t : ℝ, p.2.2.2.1 = (t : ℂ) * p.1.bm5 → t ≤ %s) :\n' % (_m9.group(1), _THT)
            + _txt[_m9.end():])
    _kd9 = _txt.rindex('/-- **the', 0, _txt.index('theorem kill '))
    _txt = (_txt[:_kd9] + 'theorem thn_ge : %s ≤ ((Tn : Int) : ℝ) / ((SC : Int) : ℝ) := by\n  unfold Tn SC\n  norm_num\n\n' % _THT + _txt[_kd9:])
    _txt = _txt.replace('\n', '\nimport MinkACoreK1Gen2SH2TWV1\n', 1)
    assert 'bUOf' not in _txt.split('theorem kill ', 1)[1] and 'qUall' not in _txt and 'cU_' not in _txt, '--tmax: leftover u-parts'
    print('tmax: kill via gen2SH2_tw on the window (t0n, Tn] with hHigh (t <= %s), no u-tree' % _THT, flush=True)
if TMAXU:
    import re as _re10
    _THT = '(%d / %d : ℝ)' % (TMAXQ[0].numerator, TMAXQ[0].denominator)
    _o = 'restBoxKillAll_K1crossLGP_gen2SH2_t0 '
    assert _txt.count(_o) == 1, ('--twu: _t0 consumer call', _txt.count(_o))
    _txt = _txt.replace(_o, 'restBoxKillAll_K1crossLGP_gen2SH2_twu ')
    for _o, _n in ((' t0n Tn Un (by unfold Tn; norm_num) (by unfold SC Un Tn; norm_num)',
                    ' t0n Tn un0 Un (by unfold Tn; norm_num) (by unfold SC Un Tn; norm_num) %s un0_le' % _THT),
                   ('(hLow p hp hef)) ', '(hLow p hp hef)) (fun p hp hef t ht => hHigh p hp hef t ht) ')):
        assert _txt.count(_o) == 1, ('--twu kill rewrite', _o, _txt.count(_o))
        _txt = _txt.replace(_o, _n)
    _nu = len(_re10.findall(r'\(bUOf (?:\d+ \d+|i j)\) 0 Un = true', _txt))
    assert _nu >= 1, '--twu: no u-cover statements found'
    _txt = _re10.sub(r'\(bUOf (\d+ \d+|i j)\) 0 Un = true', r'(bUOf \1) un0 Un = true', _txt)
    _m10 = _re10.search(r'\n    \(hLow : ∀ p ∈ (.*?), GBCore\.EndFactsGP p → E1Leaf\.LowT (.*?) p\) :\n', _txt)
    assert _m10, '--twu: hLow binder'
    _txt = (_txt[:_m10.end() - 3] + '\n    (hHigh : ∀ p ∈ %s, GBCore.EndFactsGP p → ∀ t : ℝ, p.2.2.2.1 = (t : ℂ) * p.1.bm5 → t ≤ %s) :\n'
            % (_m10.group(1), _THT) + _txt[_m10.end():])
    _a10 = _txt.index('\ndef t0n : Int := ')
    _a10 = _txt.index('\n', _a10 + 1)
    _txt = _txt[:_a10] + '\ndef un0 : Int := %d' % UN0 + _txt[_a10:]
    _kd10 = _txt.rindex('/-- **the', 0, _txt.index('theorem kill '))
    _txt = (_txt[:_kd10] + 'theorem un0_le : ((un0 : Int) : ℝ) / ((SC : Int) : ℝ) ≤ 1 / %s := by\n  unfold un0 SC\n  norm_num\n\n' % _THT
            + _txt[_kd10:])
    _txt = _txt.replace('\n', '\nimport MinkACoreK1Gen2SH2TWUV1\n', 1)
    print('twu: kill via gen2SH2_twu: t-cover (t0n, Tn], u-cover [un0, Un] (%d statements), hHigh (t <= %s), un0 = %d' % (_nu, _THT, UN0), flush=True)
if BDF:
    _S12BD = bool(S12M and TMINQ and not (TMAX or TMAXU))
    _TWBD = bool(TMAX and not TMAXU and not S12M)
    assert TMAXU or (_S12BD and BD2) or (_TWBD and BD2), ('--bd: with --tmax=TH --twu (gen2SH2_twu_bd), --bd2 with --tmax=TH (TW: gen2SH2_tw_bd2), '
                                                        'or --bd2 with --s12 --tmin (gen2SH2S12_t0_bd2)')
    _o = 'restBoxKillAll_K1crossLGP_gen2SH2S12_t0 ' if _S12BD else 'restBoxKillAll_K1crossLGP_gen2SH2_tw ' if _TWBD else 'restBoxKillAll_K1crossLGP_gen2SH2_twu '
    assert _txt.count(_o) == 1, ('--bd: consumer call', _o, _txt.count(_o))
    _txt = _txt.replace(_o, 'restBoxKillAll_K1crossLGP_gen2SH2S12_t0_bd2 ' if _S12BD else 'restBoxKillAll_K1crossLGP_gen2SH2_tw_bd2 ' if _TWBD
                        else 'restBoxKillAll_K1crossLGP_gen2SH2_twu_bd ')
    _a11 = _txt.index('\ntheorem hok2 : ')
    _b11 = _txt.index('\n\n', _a11 + 1)
    _h11 = _txt[_a11:_b11]
    _o1 = '∀ j < (leafBoxes (t2Of i) ((leafBoxes t1 B0).getD i ([], []))).length,\n'
    assert _h11.count(_o1) == 1, '--bd: hok2 header'
    _h11 = _h11.replace(_o1, _o1 + '    (stage2P 3 (hbOf ((leafBoxes (t2Of i) ((leafBoxes t1 B0).getD i ([], []))).getD j ([], []))) (outsOf i) isRK1\n'
                        '      (env2K1K 2 ((leafBoxes (t2Of i) ((leafBoxes t1 B0).getD i ([], []))).getD j ([], []))) 94 bdTail bdFs 0 = true ∧\n'
                        '    sameK 2 ((leafBoxes t1 B0).getD i ([], [])) ((leafBoxes (t2Of i) ((leafBoxes t1 B0).getD i ([], []))).getD j ([], [])) = true) ∨ (\n')
    _o2 = ' := by\n  intro i hi\n'
    assert _h11.count(_o2) == 1, '--bd: hok2 proof start'
    _h11 = _h11.replace(_o2, ') := by\n  intro i hi\n')
    _h11 = _h11.replace('    · exact ⟨om_', '    · exact Or.inr ⟨om_')
    _txt = _txt[:_a11] + _h11 + _txt[_b11:]
    _txt = _txt.replace('\n', '\nimport MinkACoreK1Gen2SH2TWUBDV1\n' + ('import MinkACoreK1Gen2SH2S12T0BDV1\n' if _S12BD else '')
                        + ('import MinkACoreK1Gen2SH2TWBDV1\n' if _TWBD else ''), 1)
    if _TWBD:
        print('bd: TW window -> kill via gen2SH2_tw_bd2 (MinkACoreK1Gen2SH2TWBDV1)', flush=True)
    print('bd: %d of %d stage-1 leaves BlockDead (no K1 / Q); kill via gen2SH2_twu_bd' % (len(BDL), len(L1)), flush=True)
    if len(BDL) == len(L1) and '--nobdall' not in ARGV0 and not _S12BD and not _TWBD:
        import re as _re12
        _m12 = _re12.search(r'restBoxKillAll_K1crossLGP_gen2SH2_twu_bd (.*?) (S\w+) (S\w+) t0n Tn un0 Un \(by unfold Tn; norm_num\) '
                            r'\(by unfold SC Un Tn; norm_num\) (\(.*?\)) un0_le\n(\s+)(\(leafBoxes t1 B0\)\.length) (\(fun i => .*?\)) outsOf t2Of '
                            r'routeOf midOf bTOf bUOf t3Of t4Of', _txt)
        assert _m12, '--bd all: kill call'
        _txt = _txt[:_m12.start()] + 'restBoxKillAll_K1crossLGP_bdAll %s\n%s%s %s outsOf t2Of' % (_m12.group(1), _m12.group(5), _m12.group(6), _m12.group(7)) + _txt[_m12.end():]
        _m13 = _re12.search(r' \(fun p hp hef => \(fun ⟨t, ht, hM⟩ => .*?\(hLow p hp hef\)\) \(fun p hp hef t ht => hHigh p hp hef t ht\) hLab hok2', _txt)
        assert _m13, '--bd all: kill tail'
        _txt = _txt[:_m13.start()] + ' hok2' + _txt[_m13.end():]
        _k13 = _txt.index('\ntheorem kill ')
        _a13 = _txt.index('\n    (hLab : ', _k13)
        _b13 = _txt.index(' :\n    RG.RestBoxKillAll', _a13)
        _cut = _txt[_a13:_b13]
        assert '(hLow :' in _cut and '(hHigh :' in _cut and _cut.count('\n    (h') == 3, ('--bd all: kill binders', _cut[:300])
        _txt = _txt[:_a13] + _txt[_b13:]
        _a14 = _txt.index('\ntheorem hok2 : ')
        _b14 = _txt.index(') := by\n  intro i hi\n', _a14)
        _h14 = _txt[_a14:_b14]
        _o14 = '∀ j < (leafBoxes (t2Of i) ((leafBoxes t1 B0).getD i ([], []))).length,\n'
        _i14 = _h14.index(_o14) + len(_o14)
        _j14 = _h14.index(') ∨ (\n', _i14)
        _txt = _txt[:_a14] + _h14[:_i14] + _h14[_i14:_j14].replace('    (stage2P 3', '    stage2P 3', 1) + ' := by\n  intro i hi\n' + _txt[_b14 + len(') := by\n  intro i hi\n'):]
        _txt = _txt.replace('    · exact Or.inl ⟨bd_', '    · exact ⟨bd_')
        assert 'Or.inr ⟨om_' not in _txt and 'theorem om_' not in _txt, '--bd all: leftover K1 parts'
        print('bd: ALL %d stage-1 leaves BlockDead -> kill via restBoxKillAll_K1crossLGP_bdAll (no labels / t window)' % len(L1), flush=True)
S4G = '--s4g' in ARGV0
S4H = '--s4h' in ARGV0
if S4G or S4H:
    assert GROUP and SPLIT and not TWIN and not (S4G and S4H), '--s4g / --s4h: one of them, with --group --split (no --twin)'
    import re as _re15
    _pat15 = _re15.compile(r'set_option maxHeartbeats 0 in\ntheorem (q[TU])all_(\d+)_(\d+) : (∀ k < .*?) := by\n  decide \+kernel\n', _re15.S)
    _fn15 = 'FastEval1.S4H.leafQ' if S4H else 'FastEval1.S4G.stage2BqG'

    def _s4(m_):
        tag, i_, j_, st = m_.group(1), m_.group(2), m_.group(3), m_.group(4)
        lead = '\n     stage2Bq (' if tag == 'qT' else '\n    stage2Bq ('
        assert st.count(lead) == 1, ('--s4g: part-B line', tag, i_, j_, st.count(lead))
        stF = st.replace(lead, lead.replace('stage2Bq (', _fn15 + ' ('))
        out = ''
        if S4H:
            fsm = _re15.search(r'E1Leaf\.QT4h2\.qTail4h2B (\(fs[TU]RSH2 \(routeOf \d+ \d+\) [^)]*\))', st)
            assert fsm, ('--s4h: fs of', tag, i_, j_)
            mo = _re15.search(r'\((outsOf\w* \d+)\) \((midOf \d+ \d+)\) isRQ4', st)
            assert mo, ('--s4h: outs / mid terms of', tag, i_, j_)
            out += ('set_option maxHeartbeats 0 in\ntheorem pre%s_%s_%s : FastEval1.S4H.preQ (%s) (%s) isRQ4 565 '
                    'E1Leaf.QT4h2.qTail4h2B %s = true := by\n  decide +kernel\n' % (tag[1], i_, j_, mo.group(1), mo.group(2), fsm.group(1)))
            conv = '(FastEval1.S4H.stage2Bq_of_H pre%s_%s_%s)' % (tag[1], i_, j_)
        else:
            conv = 'FastEval1.S4G.stage2Bq_of_G'
        out += 'set_option maxHeartbeats 0 in\ntheorem %sallF_%s_%s : %s := by\n  decide +kernel\n' % (tag, i_, j_, stF)
        if tag == 'qT':
            pf = 'fun k hk => ⟨(%sallF_%s_%s k hk).1.imp id %s, (%sallF_%s_%s k hk).2⟩' % (tag, i_, j_, conv, tag, i_, j_)
        else:
            pf = 'fun k hk => ⟨%s (%sallF_%s_%s k hk).1, (%sallF_%s_%s k hk).2⟩' % (conv, tag, i_, j_, tag, i_, j_)
        return out + 'set_option maxHeartbeats 0 in\ntheorem %sall_%s_%s : %s :=\n  %s\n' % (tag, i_, j_, st, pf)
    _txt, _n15 = _pat15.subn(_s4, _txt)
    if _n15 >= 1:
        _txt = _txt.replace('\n', '\nimport %s\n' % ('FastEval1.S4H' if S4H else 'FastEval1.S4G'), 1)
    else:
        print('s4%s: no group qTall / qUall theorems (every s-leaf no-Q or BlockDead): rewrite + import skipped' % ('h' if S4H else 'g'), flush=True)
    print('s4%s: %d group Q theorems with part-B leaves on the fast twin (%s)' % ('h' if S4H else 'g', _n15, _fn15), flush=True)
if '--s1p2' in ARGV0:
    import re as _re16
    _txt, _n16 = _re16.subn(r'(theorem s1_\d+ : Rcp2\.stage1P2 [^\n]*(?:\n    [^\n]*)*? = true :=) by decide \+kernel', r'\1 FastEval1.S1P2.stage1P2_of_fast (by decide +kernel)', _txt)
    assert _n16 >= 1, '--s1p2: no Rcp2.stage1P2 stage-1 theorems found (noise / rot / hugeH stage 1 have no S1P2 twin)'
    _txt = _txt.replace('\n', '\nimport FastEval1.S1P2\n', 1)
    print('s1p2: %d stage-1 checks via FastEval1.S1P2.stage1P2_of_fast' % _n16, flush=True)
if BDF and BD2:
    _n17 = _txt.count(' 94 bdTail bdFs 0 = true')
    _txt = _txt.replace(' 94 bdTail bdFs 0 = true', ' 94 bdTail bdFs2 0 = true')
    for _o, _n in (('restBoxKillAll_K1crossLGP_gen2SH2_twu_bd ', 'restBoxKillAll_K1crossLGP_gen2SH2_twu_bd2 '),
                   ('restBoxKillAll_K1crossLGP_bdAll ', 'restBoxKillAll_K1crossLGP_bdAll2 '),
                   ('import MinkACoreK1Gen2SH2TWUBDV1\n', 'import MinkACoreK1Gen2SH2TWUBDV2\n')):
        _txt = _txt.replace(_o, _n)
    print('bd2: %d bd checks on bdFs2 (Im(bm5 / bm1) != 0 or Re < 0), consumers twu_bd2 / bdAll2 (MinkACoreK1Gen2SH2TWUBDV2)' % _n17, flush=True)
if '--qt4h4' in ARGV0:
    assert SPLIT and not (TMAXU or TWIN or HOIST) and (not BDF or (TMAX and BD2)), ('--qt4h4: --split gen2SH4 / _t0 / S12 / S12_t0 / TW '
                                                                                 '(--tmax, optionally --bd2) consumers only (no --twu / --bd / --twin / --hoist)')
    import re as _re18
    _txt = _txt.replace('E1Leaf.QT4h2.', 'E1Leaf.QT4h4.')
    _txt = _re18.sub(r'\bqTail4h2', 'qTail4h4', _txt)
    _txt = _re18.sub(r'\b(fsTRSH2|fsT0RSH2|fsURSH2)\b', lambda m_: m_.group(1).replace('SH2', 'SH4'), _txt)
    _txt = _txt.replace('restBoxKillAll_K1crossLGP_gen2SH2', 'restBoxKillAll_K1crossLGP_gen2SH4')
    _txt = _re18.sub(r'(?<![A-Za-z0-9_.])noQ(?![A-Za-z0-9_])', 'noQ_h4', _txt)
    _imp = []
    for _o, _n in (('MinkACoreK1Gen2SH2V1', 'MinkACoreK1Gen2SH4V1'), ('MinkACoreK1Gen2SH2T0V1', 'MinkACoreK1Gen2SH4T0V1'),
                   ('MinkACoreK1Gen2SH2S12V1', 'MinkACoreK1Gen2SH4S12V1'), ('MinkACoreK1Gen2SH2S12T0V1', 'MinkACoreK1Gen2SH4S12T0V1'),
                   ('MinkACoreK1LGP2SH2V1', 'MinkACoreK1LGP2SH4V1'), ('MinkACoreK1Gen2SH2TWV1', 'MinkACoreK1Gen2SH4TWV1'),
                   ('MinkACoreK1Gen2SH2TWBDV1', 'MinkACoreK1Gen2SH4TWBDV1')):
        if ('import %s\n' % _o) in _txt:
            _imp.append(_n)
    _txt = _txt.replace('\n', '\n' + ''.join('import %s\n' % m_ for m_ in _imp), 1)
    _txt = _txt.replace('/-- QT4h2 part-A mid literals', '/-- QT4 part-A mid literals')
    _chk18 = _re18.sub(r'/-.*?-/', '', _txt.split('\nnamespace ', 1)[1], flags=_re18.S)
    _chk18 = [l_ for l_ in (x_.split('--', 1)[0] for x_ in _chk18.split('\n')) if 'QT4h2' in l_]
    assert not _chk18, '--qt4h4: leftover QT4h2 names (code, comments stripped): %s' % _chk18[:3]
    print('qt4h4: tail v4h4 (u-chart W / Wm1), Lean on E1Leaf.QT4h4 + %s' % ', '.join(_imp), flush=True)
if PACKTM2:
    assert PACKED and SPLIT and not (SIDE or NOISE), '--packtm2: with --packed --split (no --sidecar / --noise; under --coarsen only the mids are PackTM2)'
    _txt = _txt.replace('\n', '\nimport FastEval1.PackTM2\n', 1)
    print('packtm2: stage-1 outs (POLC, decOutsC 2) and part-A mids (PMLC, decOutsC 3) as FastEval1.PackTM2 chunk lists', flush=True)
if '--qt4h4p' in ARGV0 or '--qt4h6p' in ARGV0:
    _p6 = '--qt4h6p' in ARGV0
    _PS12 = bool(S12M and TMINQ and not (TMAX or TMAXU) and not BDF)
    _PTW = bool(TMAX and not TMAXU and not S12M and BD2)
    assert QPC and GROUP and not (S4G or S4H) and (_PTW or _PS12), ('--qt4h4p / --qt4h6p: with --qt4h4 --split --group, no '
        '--s4g / --s4h; TW (--tmax, no --twu) + --bd2 (gen2SH4X_tw_bd2) or --s12 --tmin without --bd (h4P gen2SH4PS12_t0, h6P gen2SH4XS12_t0)')
    _ckT, _ckU = ('pcChkT6', 'pcChkU6') if _p6 else ('pcChkT', 'pcChkU')
    import re as _re22
    _pT22 = _re22.compile(r'\(stage2Bq\s+\(hbOf\s+(?P<X>.+?)\)\s+\(outsOf\s+(?P<I>\w+)\)\s+\(midOf\s+(?P<IJ>\w+\s\w+)\)\s+isRQ4\s+'
                          r'\(env2Q4K\s+2\s+(?P=X)\)\s+565\s+E1Leaf\.QT4h4\.qTail4h4B1\s+\(fsT0RSH4\s+\(routeOf\s+(?P=IJ)\)\s+(?P<S>\w+)\)\s+=\s+true\s+∨\s+'
                          r'stage2Bq\s+\(hbOf\s+(?P=X)\)\s+\(outsOf\s+(?P=I)\)\s+\(midOf\s+(?P=IJ)\)\s+isRQ4\s+\(env2Q4K\s+2\s+(?P=X)\)\s+565\s+'
                          r'E1Leaf\.QT4h4\.qTail4h4B\s+\(fsTRSH4\s+\(routeOf\s+(?P=IJ)\)\s+(?P=S)\)\s+=\s+true\)')
    _txt, _nT22 = _pT22.subn(_ckT + r' (hbOf \g<X>) (outsOf \g<I>) (midOf \g<IJ>) (env2Q4K 2 \g<X>) (routeOf \g<IJ>) \g<S> = true', _txt)
    _pU22 = _re22.compile(r'stage2Bq\s+\(hbOf\s+(?P<X>.+?)\)\s+\(outsOf\s+(?P<I>\w+)\)\s+\(midOf\s+(?P<IJ>\w+\s\w+)\)\s+isRQ4\s+'
                          r'\(env2Q4K\s+2\s+(?P=X)\)\s+565\s+E1Leaf\.QT4h4\.qTail4h4B\s+\(fsURSH4\s+\(routeOf\s+(?P=IJ)\)\s+(?P<S>\w+)\)\s+=\s+true')
    _txt, _nU22 = _pU22.subn(_ckU + r' (hbOf \g<X>) (outsOf \g<I>) (midOf \g<IJ>) (env2Q4K 2 \g<X>) (routeOf \g<IJ>) \g<S> = true', _txt)
    if _PS12 and _p6:
        _o22 = ' t0n Tn Un (by unfold Tn; norm_num)'
        assert _txt.count('restBoxKillAll_K1crossLGP_gen2SH4S12_t0 ') == 1 and _txt.count(_o22) == 1, ('--qt4h6p S12: consumer call', _txt.count(_o22))
        _txt = _txt.replace('restBoxKillAll_K1crossLGP_gen2SH4S12_t0 ', 'restBoxKillAll_K1crossLGP_gen2SH4XS12_t0 ')
        _txt = _txt.replace(_o22, ' t0n Tn Un pcChkT6 (pcT6_soundV %s) pcChkU6 (pcU6_soundV %s) (by unfold Tn; norm_num)' % (SLEAN, SLEAN))
        _txt = _txt.replace('\n', '\nimport MinkACoreK1QT4hXPSupV1\nimport MinkACoreK1Gen2SH4XS12T0V1\n', 1)
        _cons22 = 'gen2SH4XS12_t0 with pcChkT6 / pcChkU6'
    elif _PS12:
        assert _txt.count('restBoxKillAll_K1crossLGP_gen2SH4S12_t0 ') == 1, '--qt4h4p: gen2SH4S12_t0 consumer call'
        _txt = _txt.replace('restBoxKillAll_K1crossLGP_gen2SH4S12_t0 ', 'restBoxKillAll_K1crossLGP_gen2SH4PS12_t0 ')
        _txt = _txt.replace('\n', '\nimport MinkACoreK1QT4h4PSupV1\nimport MinkACoreK1Gen2SH4PS12T0V1\n', 1)
        _cons22 = 'gen2SH4PS12_t0'
    else:
        assert _nU22 == 0, ('--qt4h4p / --qt4h6p TW: u-leaf checks', _nU22)
        _txt, _nk22 = _re22.subn(r'restBoxKillAll_K1crossLGP_gen2SH4_tw_bd2 (\S+) (\S+) (\S+) ',
                                 r'restBoxKillAll_K1crossLGP_gen2SH4X_tw_bd2 \1 \2 \3 %s (%s \2) ' % (_ckT, 'pcT6_soundV' if _p6 else 'pcT_soundV'), _txt)
        assert _nk22 == 1, ('--qt4h4p / --qt4h6p TW: gen2SH4_tw_bd2 consumer call', _nk22)
        _txt = _txt.replace('\n', '\nimport MinkACoreK1QT4hXPSupV1\nimport MinkACoreK1Gen2SH4XTWBDV1\n', 1)
        _cons22 = 'gen2SH4X_tw_bd2 with ' + _ckT
    _tl22 = _txt.split('\nnamespace ', 1)[1]
    assert 'qTail4h4B1' not in _tl22 and 'fsT0RSH4' not in _tl22, '--qt4h4p / --qt4h6p: leftover B1 parts'
    assert 'qTail4h4B (fsURSH4' not in _re22.sub(r'\s+', ' ', _tl22), '--qt4h4p / --qt4h6p: leftover u-leaf checks on the full part B'
    print('qt4h%sp: %d t-leaf and %d u-leaf checks per case (consumer %s)' % ('6' if _p6 else '4', _nT22, _nU22, _cons22), flush=True)
if '--qt4h4p' in ARGV0 or '--qt4h6p' in ARGV0:
    _SPL = [int(a_.split('=', 1)[1]) for a_ in ARGV0 if a_.startswith('--qpcsplit=')]
    _SPL = _SPL[0] if _SPL else (1 if '--qt4h6p' in ARGV0 else 0)
    if _SPL:
        import re as _re23
        _len23 = dict(((t_, int(a_), int(b_)), int(n_)) for t_, a_, b_, n_ in _re23.findall(
            r'theorem lenq([TU])_(\d+)_(\d+) : \(leafBoxes \(t[34]Of \d+ \d+\) \(b[TU]Of \d+ \d+\)\)\.length = (\d+) := by rfl', _txt))
        _ns23 = [0, 0, 0]

        def _sp23(m_):
            t_, i_, j_ = m_.group(1), int(m_.group(2)), int(m_.group(3))
            n_ = _len23[(t_, i_, j_)]
            _ns23[2] += 1
            if n_ <= _SPL:
                return m_.group(0)
            _ns23[0] += 1
            _ns23[1] += n_
            ck_ = m_.group(5)
            out_ = []
            for kk_ in range(n_):
                out_.append('set_option maxHeartbeats 0 in\ntheorem q%sp_%d_%d_%d : %s = true := by\n  decide +kernel\n'
                            % (t_, i_, j_, kk_, ck_.replace('.getD k ([], [])', '.getD %d ([], [])' % kk_)))
            out_.append('set_option maxHeartbeats 0 in\ntheorem q%sall_%d_%d : ∀ k < %s.length,\n    %s = true ∧\n      %s = true := by\n'
                        '  intro k hk\n  rw [lenq%s_%d_%d] at hk\n  interval_cases k\n' % (t_, i_, j_, m_.group(4), ck_, m_.group(6), t_, i_, j_))
            out_.extend('  · exact ⟨q%sp_%d_%d_%d, by decide⟩\n' % (t_, i_, j_, kk_) for kk_ in range(n_))
            return ''.join(out_)
        _txt = _re23.sub(r'set_option maxHeartbeats 0 in\ntheorem q([TU])all_(\d+)_(\d+) : ∀ k < (\(leafBoxes \(t[34]Of \d+ \d+\) \(b[TU]Of \d+ \d+\)\))\.length,\n'
                         r'    (pcChk[TU]6? [^\n]*) = true ∧\n      (sameK 3 [^\n]*) = true := by\n  decide \+kernel\n', _sp23, _txt)
        assert _ns23[2] == len(_len23), ('--qpcsplit: per-case group theorems matched vs t / u leaf groups', _ns23[2], len(_len23))
        print('qpcsplit: %d of %d per-case group theorems (more than %d leaves) split into %d per-leaf decides' % (_ns23[0], _ns23[2], _SPL, _ns23[1]),
              flush=True)
_DPT = [a_.split('=', 1)[1] for a_ in ARGV0 if a_.startswith('--dP=')]
if _DPT:
    _i0 = _txt.index('\ndef dP : RG.Eng.PCert where\n')
    _i1 = _txt.index('\n  rI := fun j => ', _i0)
    _i1 = _txt.index('\n', _i1 + 1)
    assert _txt.count('\ndef dP : RG.Eng.PCert where\n') == 1, '--dP: dP block'
    _txt = _txt[:_i0] + '\ndef dP : RG.Eng.PCert := %s' % _DPT[0] + _txt[_i1:]
    print('dP := %s (consumer term; --import its module)' % _DPT[0], flush=True)
if not SUBBOX and _txt.count('\ndef B0 : BoxL := ') == 1 and (_DPT or _txt.count('\ndef dP : RG.Eng.PCert where') == 1):
    _ib = _txt.index('\ndef B0 : BoxL := ')
    _ie = _txt.index('\n', _ib + 1)
    _txt = (_txt[:_ie + 1] + 'def sCen : Int := %d\ndef sRad : Int := %d\n' % (cs, sr)
            + '/-- B0 from the record (dims 0 / 1 = dP.pc / dP.h) and the s-slab (sCen, sRad; dim 3 = 0 +- 0), for glue rewrites -/\n'
            + 'theorem B0_eq : B0 = ([dP.pc 0, dP.pc 1, sCen, 0], [dP.h 0, dP.h 1, sRad, 0]) := by decide +kernel\n'
            + _txt[_ie + 1:])
import re as _re21
_txt, _n21 = _re21.subn(r'(?<!set_option maxHeartbeats 0 in\n)(theorem \w+ : ∀ i < \(leafBoxes t1 B0\)\.length,[^\n]*\n(?:    [^\n]*\n)*?'
                       r'  intro i hi\n  rw \[len1\] at hi\n  interval_cases i <;> decide)', r'set_option maxHeartbeats 0 in\n\1', _txt)
if _n21:
    print('heartbeats: maxHeartbeats 0 on %d interval_cases theorems over the stage-1 leaves' % _n21, flush=True)
import re as _re24
_m24 = _re24.search(r'(?:set_option maxHeartbeats 0 in\n)?theorem nrS : ∀ i < \(leafBoxes t1 B0\)\.length, \(outsOf i\)\.all \(fun sL => decide \(sL\.1 ≠ 8\) && '
                    r'decide \(sL\.1 ≠ 9\) &&\n    decide \(sL\.1 ≠ 10\) && decide \(sL\.1 ≠ 12\)\) = true := by\n  intro i hi\n  rw \[len1\] at hi\n'
                    r'  interval_cases i <;> decide\n', _txt)
_l24 = _re24.search(r'theorem len1 : \(leafBoxes t1 B0\)\.length = (\d+) := by rfl', _txt)
if _m24 and _l24 and int(_l24.group(1)) > 128:
    _n24 = int(_l24.group(1))
    _b24 = ''.join('theorem nr_%d : (outsOf %d).all (fun sL => decide (sL.1 ≠ 8) && decide (sL.1 ≠ 9) && decide (sL.1 ≠ 10) && '
                   'decide (sL.1 ≠ 12)) = true := by decide +kernel\n' % (i_, i_) for i_ in range(_n24))
    _b24 += ('theorem nrS : ∀ i < (leafBoxes t1 B0).length, (outsOf i).all (fun sL => decide (sL.1 ≠ 8) && decide (sL.1 ≠ 9) &&\n'
             '    decide (sL.1 ≠ 10) && decide (sL.1 ≠ 12)) = true := by\n  intro i hi\n  rw [len1] at hi\n  interval_cases i\n'
             + ''.join('  · exact nr_%d\n' % i_ for i_ in range(_n24)))
    _txt = _txt[:_m24.start()] + _b24 + _txt[_m24.end():]
    print('nrS: %d per-leaf decides + interval_cases assembly' % _n24, flush=True)
_kit4_write(OUT, _ncdefs(_txt))
print('wrote', OUT, 'lines', len(Lsrc))
