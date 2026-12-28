# window_stage_one_graded.py: the first file of a window whose first division is graded along a valley
import os as _os
_H = _os.path.dirname(_os.path.abspath(__file__))
_D = _H + '/../../data'
import json
import math
import sys

ARGV0 = list(sys.argv)
args = [a for a in sys.argv[1:] if not a.startswith('--')]
TBF, LINE, SUBI, SUBK, PROGJ = args[0], int(args[1]), int(args[2]), int(args[3]), args[4]
SLO, SHI, OUT, NS, SIDEF = float(args[5]), float(args[6]), args[7], args[8], args[9]

def opt(name, default=None):
    v = [a.split('=', 1)[1] for a in ARGV0 if a.startswith('--' + name + '=')]
    return v[0] if v else default

MARGIN = int(opt('margin', '1024'))
N0T = int(opt('n0', '120'))
ATQ = opt('atq', 'RCF3.CLConsT.atqR5hfV1')
SIGMA = 0
RECF = opt('certs', _D + '/band_CL12s_k2_certs.jsonl')
CLPRE = opt('clpre', _D + '/clpre12_v1.json')
sys.argv = [sys.argv[0], '--tight', '--rcp2']
src = open(_H + '/tm2_slp_mirror_v3.py').read().replace('\nmain()\n', '\n')
g = {'__name__': 'm3', '__file__': _H + '/tm2_slp_mirror_v3.py'}
exec(compile(src, 'm3', 'exec'), g)
sys.path.insert(0, _H)
import tm2mir_v1 as M
M.RCP2 = False
T, SC = g['T'], g['SC']
crecip1, crecip2, rcen, ceval = g['crecip'], g['crecip2'], g['rcen'], g['ceval']

OUTS = [0, 1, 2, 3, 4, 5, 6, 7, 25, 26, 27, 29, 33, 35, 50, 51, 52, 54, 86, 87, 91, 92, 93]
prog = json.load(open(PROGJ))
clpre = json.load(open(CLPRE))
HUGEH = False

assert clpre.get('in20Slot') is not None and clpre['inputs'].get('sc') == 8, 'not the clPreT json'
d = None
for i_, l_ in enumerate(open(RECF)):
    if i_ == LINE:
        d = json.loads(l_)
        break
assert d is not None and d['chart'] == 'CL12s', 'not a CL12s record'
tb = None
for l_ in open(TBF):
    r_ = json.loads(l_)
    if r_['line'] == LINE and r_['sub'] == [SUBI, SUBK]:
        tb = r_
        break
assert tb is not None, 'no tight row for this line / sub'
assert tb['chart'] == 'CL12s' and tb['scale'] == '2^80' and len(tb['tubes']) == 12
pcR = [int(x) for x in d['pc']]
QC = [int(x) for x in tb['qc']]
HQ = [int(x) for x in tb['hq']]
SCI, LCI = pcR[0] + QC[0], pcR[1] + QC[1]
TMOD = tb['module']
TTHM = tb['theorem']
TK = TTHM.rsplit('.', 1)[1].split('_')[1]
pc = [0, 0]
hrec = [SC, SC]
MONS = [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2)]

P = ([[(MONS[m][0], MONS[m][1], int(tb['tubes'][j]['a'][m][0]) - int(tb['tubes'][6 + j]['a'][m][1])) for m in range(6)] for j in range(6)] +
     [[(MONS[m][0], MONS[m][1], int(tb['tubes'][j]['a'][m][1]) + int(tb['tubes'][6 + j]['a'][m][0])) for m in range(6)] for j in range(6)])
rR = [int(tb['tubes'][j]['e']) + int(tb['tubes'][6 + j]['e']) for j in range(6)]
rI = [int(tb['tubes'][j]['e']) + int(tb['tubes'][6 + j]['e']) for j in range(6)]
NEG = '--neg' in ARGV0
NEGL = 'true' if NEG else 'false'
if NEG:

    for j_ in (3, 4, 5):
        P[j_] = [(a_, b_, -c_) for (a_, b_, c_) in P[j_]]
        P[6 + j_] = [(a_, b_, -c_) for (a_, b_, c_) in P[6 + j_]]
    print('NEG: side B (negD record: W3, W4, W5 negated)', flush=True)
HUGE = False
KJ, KI = LINE // 50, LINE % 50
CMOD = 'TM2GK.ProdB.band_CL12s_k2_k%d' % KJ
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

F1 = int(opt('f1', '0'))
SCSR = opt("scsr")
if SCSR:
    cs, sr = [int(x) for x in SCSR.split(",")]
    assert sr > 0, "sr must be positive"
else:
    cs = int(round((SLO + SHI) / 2 * SC))
    sr = int(math.ceil((SHI - SLO) / 2 * SC)) + 1
SBOX = opt('sbox')
assert SBOX, 'gen_ebs1_v2 needs --sbox=cu,cv,hu,hv'
CU, CV, HU, HV = [int(x) for x in SBOX.split(',')]
assert HU > 0 and HV > 0 and abs(CU) + HU <= SC and abs(CV) + HV <= SC, 'sub-box outside the cell'
B0 = ([CU, CV, cs, 0], [HU, HV, sr, 0])
PARTSOVR = opt('partsovr')
e0 = None if PARTSOVR else stage1_exact([0, 0], [hrec[0] // 8, hrec[1] // 8], [SC, SC, SC], stop='den')
SCALE_AT = 'override' if PARTSOVR else 'cell'
if e0 is None and not PARTSOVR:

    e0 = stage1_exact([CU - pc[0], CV - pc[1]], [max(1, HU // 4), max(1, HV // 4)], [SC, SC, SC], stop='den')
    SCALE_AT = 'sub'
if e0 is None and not PARTSOVR:
    raise SystemExit('scale pass fails (cell centre and sub-box centre)')
print('scale pass at %s' % SCALE_AT, flush=True)
if PARTSOVR:
    parts = [int(x) for x in PARTSOVR.split(',')]
else:
    z = e0[0][e0[1]]
    print('scale pass den log2 |den| / SC = %.3f' % math.log2(math.hypot(z[0][0], z[1][0]) / SC), flush=True)
    parts = g['split_e'](int(round(math.log2(math.hypot(z[0][0], z[1][0]) / SC))))
scales = [2 ** (80 - e) for e in parts]

def uniform(levels, dims):
    if levels == 0:
        return None
    dm = dims[levels % len(dims)]
    sub = uniform(levels - 1, dims)
    return (dm, sub, sub)

t1 = uniform(2 * F1, [0, 1]) if F1 > 0 else None
T1J = opt('t1json')
if T1J:
    def _tr_of(x):
        if x is None:
            return None
        return (int(x[0]), _tr_of(x[1]), _tr_of(x[2]))
    t1 = _tr_of(json.load(open(T1J)))
WGRADE = opt('wgrade')
if WGRADE:
    _wa, _wb, _wc0, _wc1, _woff, _wfrac, _wmaxd = [float(x) for x in WGRADE.split(',')]
    _WTHICK = [0, 0]

    def _wrange(b):
        cu_, cv_, hu_, hv_ = getd(b[0], 0) / SC, getd(b[0], 1) / SC, getd(b[1], 0) / SC, getd(b[1], 1) / SC
        ws = [v_ + _woff - (_wc0 + _wc1 * (_wa * u_ + _wb)) for u_ in (cu_ - hu_, cu_ + hu_) for v_ in (cv_ - hv_, cv_ + hv_)]
        mn = 0.0 if min(ws) <= 0 <= max(ws) else min(abs(x) for x in ws)
        return mn, hv_, abs(_wc1 * _wa) * hu_

    def wgrade(tr, b, depth):
        if tr is not None:
            dm, l, r = tr
            return (dm, wgrade(l, halfL(b, dm), depth), wgrade(r, halfR(b, dm), depth))
        mn, hvc, huc = _wrange(b)
        if hvc + huc <= _wfrac * mn:
            return None
        if depth >= _wmaxd:
            _WTHICK[0] += 1
            return None
        _WTHICK[1] += 1
        dm = 1 if hvc >= huc else 0
        return (dm, wgrade(None, halfL(b, dm), depth + 1), wgrade(None, halfR(b, dm), depth + 1))
    t1 = wgrade(t1, B0, 0)
    print('valley-graded stage-1 tree: wgrade %s: %d extra splits, %d leaves still thicker than frac * |w| at maxd'
          % (WGRADE, _WTHICK[1], _WTHICK[0]), flush=True)
ADEPTH = int(opt('adepth', '0'))
AFAIL = []
ASPLITS = [0]

def _s1ok(b):
    o = [getd(b[0], 0) - pc[0], getd(b[0], 1) - pc[1]]
    hb = [getd(b[1], 0), getd(b[1], 1)]
    return stage1_exact(o, hb, scales) is not None, o, hb

def refine(tr, b, depth):

    if tr is not None:
        dm, l, r = tr
        return (dm, refine(l, halfL(b, dm), depth), refine(r, halfR(b, dm), depth))
    ok, o, hb = _s1ok(b)
    if ok:
        return None
    if depth >= ADEPTH or min(hb) < 2:
        AFAIL.append((o, hb))
        return None
    dm = 0 if hb[0] > hb[1] else 1
    ASPLITS[0] += 1
    return (dm, refine(None, halfL(b, dm), depth + 1), refine(None, halfR(b, dm), depth + 1))

if ADEPTH > 0:
    t1 = refine(t1, B0, 0)
    print('adaptive stage-1: adepth %d, %d extra splits, %d leaves failing at depth' % (ADEPTH, ASPLITS[0], len(AFAIL)), flush=True)
    for (o_, hb_) in AFAIL:
        print('  stage-1 leaf FAILS AT DEPTH (o %s hb %s) u [%.6f, %.6f] v [%.6f, %.6f]'
              % (o_, hb_, (o_[0] - hb_[0]) / SC, (o_[0] + hb_[0]) / SC, (o_[1] - hb_[1]) / SC, (o_[1] + hb_[1]) / SC), flush=True)
    if AFAIL:
        raise SystemExit(2)
L1 = leaves(t1, B0)
print('record line %d chart %s neg %s slab [%.6f, %.6f] scales %s stage-1 leaves %d'
      % (LINE, d.get('chart'), NEG, SLO, SHI, parts, len(L1)), flush=True)
LITS = []
for i, b1 in enumerate(L1):
    o = [getd(b1[0], 0) - pc[0], getd(b1[0], 1) - pc[1]]
    hb = [getd(b1[1], 0), getd(b1[1], 1)]
    env = stage1_exact(o, hb, scales)
    if env is None:
        print('  stage-1 leaf %d FAILS (o %s hb %s)' % (i, o, hb), flush=True)
        raise SystemExit(2)
    LITS.append({s_: ((env[s_][0][0], env[s_][0][1], env[s_][0][2], env[s_][0][3] + MARGIN),
                      (env[s_][1][0], env[s_][1][1], env[s_][1][2], env[s_][1][3] + MARGIN)) for s_ in OUTS})
    print('  stage-1 leaf %d ok: o %s hb %s' % (i, o, hb), flush=True)

def tm_list(a):
    c, l, Q, e = a
    return [str(c), str(l[0]), str(l[1]), str(Q[(0, 0)]), str(Q[(0, 1)]), str(Q[(1, 1)]), str(e)]

side = {'stage1': [{'box': [[str(getd(b[0], 0)), str(getd(b[0], 1))], [str(getd(b[1], 0)), str(getd(b[1], 1))]],
                    'lits': {str(s_): [tm_list(LITS[i][s_][0]), tm_list(LITS[i][s_][1])] for s_ in OUTS}}
                   for i, b in enumerate(L1)],
        'sc': str(cs), 'sr': str(sr), 'line': LINE, 'record': CREC, 'cell': [SUBI, SUBK], 'slab': [SLO, SHI],
        'scales': [str(x) for x in scales], 'neg': NEG, 'consumer': 'RBCLEB.CLX.restBoxKillAll_CL12EBGTP',
        'tube_theorem': TTHM, 'tube_module': TMOD, 'tube_term': tb['tube'], 'tk': TK, 'producer': NS, 'sbox': [CU, CV, HU, HV],
        'nleaves1': len(L1), 'outs': OUTS, 'atq': ATQ}

def li(x):
    return '(%d)' % x if x < 0 else str(x)

def tm_text(a):
    c, l, Q, e = a
    return ('(⟨%s, fun t => if t = 0 then %s else if t = 1 then %s else 0, fun s t => if s = 0 ∧ t = 0 then %s else '
            'if s = 0 ∧ t = 1 then %s else if s = 1 ∧ t = 1 then %s else 0, %s⟩ : TM)'
            % (li(c), li(l[0]), li(l[1]), li(Q[(0, 0)]), li(Q[(0, 1)]), li(Q[(1, 1)]), li(e)))

Lsrc = []
A = Lsrc.append
A('import RBCLEB.EBGTAdaptV1')
A('import FastEval1.S1T12')
A('import %s' % CMOD)
A('import %s' % TMOD)
A('')
A('set_option autoImplicit false')
A('set_option maxRecDepth 100000')
A('')
A('/-! # %s (regBCLeb1, generated by py/gen_ebs1_v2.py): STAGE-1 PRODUCER of one E_B window of a CL12s band strip' % NS)
A('(record band_CL12s_k2 0-based line %d = `%s`, tube `%s`, sub-box (%d, %d), side neg = %s), sbox (cu, cv, hu, hv) = (%d, %d, %d, %d),'
  % (LINE, CREC, TTHM, SUBI, SUBK, NEGL, CU, CV, HU, HV))
A('sqrt rK window [%.6f, %.6f], program `%s` (R5hf V1), KG scales %s, %d stage-1 leaves; outputs %s; literal margin %d.'
  % (SLO, SHI, ATQ, parts, len(L1), OUTS, MARGIN))
A('For RBCLEB.CLX.restBoxKillAll_CL12EBGTP: hok1 (stage1CLT12 + noRestCL by decide), hnoR (outputs avoid 8, 9, 10, 11, 12).')
A('Standard axioms only. -/')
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
A('def t1 : Tr := %s' % tr_text(t1))
A('')
A('-- stage-1 literals per stage-1 leaf (gen_ebs1_v3: one def per leaf, outsL = list of constants)')
for i in range(len(L1)):
    lits = LITS[i]
    A('set_option maxHeartbeats 0 in')
    A('def outs_%d : List (Nat × CTM) :=' % i)
    A('  [' + ',\n   '.join('(%d, (%s,\n     %s))' % (s_, tm_text(lits[s_][0]), tm_text(lits[s_][1])) for s_ in OUTS) + ']')
A('def outsL : List (List (Nat × CTM)) := [%s]' % ', '.join('outs_%d' % i for i in range(len(L1))))
A('def outsOf (i : Nat) : List (Nat × CTM) := outsL.getD i []')
R0 = '(RCF3.CLConsT.sbox cuS cvS huS hvS scS srS)'
A('def b1Of (i : Nat) : BoxL := (leafBoxes t1 %s).getD i ([], [])' % R0)
A('')
A('theorem hch : cRec.chart = K03HGB.CB.ChartB.CL12s := by decide +kernel')
A('theorem hokR : K03HGB.CB.CertOKB2 cRec := %s.sound %d (by decide)' % (CMOD, KI))
A('theorem hsymR : cRec.base.conjSym := K03HGBL.TA.conjSym_of cRec.base (by decide +kernel)')
A('theorem hndR : K03HGBL.Band.gPosSp cRec.base 2 = true ∧ K03HGBL.Band.reNe0Of cRec.base 2 = true := ⟨by decide +kernel, by decide +kernel⟩')
A('theorem hpre : ∀ (q : ℕ → ℝ) (z : ℕ → ℂ), cRec.base.qOK q → 0 < cRec.base.par q 0 → 0 < cRec.base.par q 1 →')
A('    cRec.base.inBox q z → cRec.base.rows q z → K03HGBL.Band.preBand (cRec.base.par q) z :=')
A('  fun q z hq h0 h1 hb hr => K03HGBL.Band.preOKN_band [cRec] (fun c hc => by rw [List.mem_singleton.mp hc]; exact hokR)')
A('    (fun c hc => by rw [List.mem_singleton.mp hc]; exact hch) (fun c hc => by rw [List.mem_singleton.mp hc]; exact hsymR)')
A('    (fun c hc => by rw [List.mem_singleton.mp hc]; exact hndR) cRec (List.mem_singleton_self _) q hq h0 h1 z hb hr')
A('theorem hscI : scI = cRec.base.pc 0 + %s.qa_%s := by decide +kernel' % (TMOD, TK))
A('theorem hlcI : lcI = cRec.base.pc 1 + %s.qb_%s := by decide +kernel' % (TMOD, TK))
A('')
XT = tb['tube']
B1 = '((leafBoxes t1 ' + R0 + ').getD %d ([], []))'
A('theorem len1 : (leafBoxes t1 %s).length = %d := by decide +kernel' % (R0, len(L1)))
RCLT = '(RCF3.CLConsT.restCLT scI %s.ha_%s lcI %s.hb_%s kS.1 kS.2.1 kS.2.2)' % (TMOD, TK, TMOD, TK)
for i in range(len(L1)):
    A('set_option maxHeartbeats 0 in')
    A('theorem s1_%d : RBCL.CLS1T12.stage1CLT12 (E1Leaf.KRec.recOfTM2 (RBCL.CLT1C12.packN %s %s)) 2 (oOf (kdOfP (E1Leaf.KRec.recOfTM2 (RBCL.CLT1C12.packN %s %s))) %s) (hbOf %s)'
      % (i, NEGL, XT, NEGL, XT, B1 % i, B1 % i))
    A('    %s %s.ps (outsOf %d) = true ∧ E1F3.CLCons.noRestCL (outsOf %d) = true :=' % (RCLT, ATQ, i, i))
    A('  ⟨FastEval1.S1T12.stage1CLT12_of_fast (by decide +kernel), by decide +kernel⟩')
    A('theorem nr_%d : ∀ sL ∈ outsOf %d, sL.1 ≠ 8 ∧ sL.1 ≠ 9 ∧ sL.1 ≠ 10 ∧ sL.1 ≠ 11 ∧ sL.1 ≠ 12 ∧ sL.1 < %d := by decide +kernel'
      % (i, i, N0T))
A('')
A('theorem hok1 : ∀ i < (leafBoxes t1 %s).length,' % R0)
A('    RBCL.CLS1T12.stage1CLT12 (E1Leaf.KRec.recOfTM2 (RBCL.CLT1C12.packN %s %s)) 2 (oOf (kdOfP (E1Leaf.KRec.recOfTM2 (RBCL.CLT1C12.packN %s %s))) ((leafBoxes t1 %s).getD i ([], [])))' % (NEGL, XT, NEGL, XT, R0))
A('      (hbOf ((leafBoxes t1 %s).getD i ([], []))) %s %s.ps (outsOf i) = true ∧' % (R0, RCLT, ATQ))
A('      E1F3.CLCons.noRestCL (outsOf i) = true := by')
A('  intro i hi')
A('  rw [len1] at hi')
A('  interval_cases i')
for i in range(len(L1)):
    A('  · exact s1_%d' % i)
A('')
A('/-- the outputs avoid the rest slots and lie below the tail start %d (split consumer form) -/' % N0T)
A('theorem hnoRS : ∀ i < (leafBoxes t1 %s).length, ∀ sL ∈ outsOf i,' % R0)
A('    sL.1 ≠ 8 ∧ sL.1 ≠ 9 ∧ sL.1 ≠ 10 ∧ sL.1 ≠ 11 ∧ sL.1 ≠ 12 ∧ sL.1 < %d := by' % N0T)
A('  intro i hi')
A('  rw [len1] at hi')
A('  interval_cases i')
for i in range(len(L1)):
    A('  · exact nr_%d' % i)
A('')
A('/-- the outputs avoid the rest slots (EBGTP form) -/')
A('theorem hnoR : ∀ i < (leafBoxes t1 %s).length, ∀ sL ∈ outsOf i,' % R0)
A('    sL.1 ≠ 8 ∧ sL.1 ≠ 9 ∧ sL.1 ≠ 10 ∧ sL.1 ≠ 11 ∧ sL.1 ≠ 12 := by')
A('  intro i hi sL hsL')
A('  obtain ⟨h8, h9, h10, h11, h12, -⟩ := hnoRS i hi sL hsL')
A('  exact ⟨h8, h9, h10, h11, h12⟩')
A('')
A('end %s' % NS)
A('')
A('#print axioms %s.hok1' % NS)
import os
for fp in (OUT, SIDEF):
    if os.path.exists(fp):
        raise SystemExit('refusing to overwrite existing %s (fresh names)' % fp)
os.makedirs(os.path.dirname(OUT), exist_ok=True)
open(OUT, 'w').write('\n'.join(Lsrc) + '\n')
os.makedirs(os.path.dirname(SIDEF), exist_ok=True)
json.dump(side, open(SIDEF, 'w'))
print('wrote', OUT, 'lines', len(Lsrc), 'and', SIDEF, flush=True)
