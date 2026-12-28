# window_cover_K7.py: the same for windows over a first file with scaled outputs
import os as _os
_H = _os.path.dirname(_os.path.abspath(__file__))
_D = _H + '/../../data'
import json
import math
import os
import sys
import time
from multiprocessing import get_context
Pool = get_context('fork').Pool

sys.path.insert(0, _H)
import tm2mir_v1 as M

T = M.T
M.RCP2 = False
SC = T.SC
OMGN = 1046960471077192669696698
HALF = 604462909807314587353088
TSLOT = 11
ARGV = list(sys.argv)

def opt(name, default=None):
    v = [a.split('=', 1)[1] for a in ARGV if a.startswith('--' + name + '=')]
    return v[0] if v else default

SIDE = opt('sidecar')
TAILPAT = opt('tailpat')
LABELS = [int(x) for x in opt('labels', '').split(',') if x != '']

ODDV = '--odd-vacuous' in ARGV
if ODDV and any(c % 2 == 1 for c in LABELS):
    raise SystemExit('--odd-vacuous: run the even labels only (the odd twins are added as vacuous labels)')
LABELS_SL = sorted(set(LABELS) | (set(c + 1 for c in LABELS if c % 2 == 0) if ODDV else set()))
WMAP = {int(k): int(v) for k, v in json.loads(opt('W', '{}')).items()}
RMAP = {int(k): int(v) for k, v in json.loads(opt('R', '{}')).items()}

for _o, _m in (('Wfile', WMAP), ('Rfile', RMAP)):
    if opt(_o):
        _p, _k = opt(_o).rsplit(':', 1)
        _m.update({int(k): int(v) for k, v in json.load(open(_p))[_k].items()})

DLANE = opt('dlane', None)
_D2 = {0: -4, 1: -4, 2: -2, 3: -2, 4: -2, 5: -3, 6: -6, 7: -8, 25: 4, 26: 4, 27: -2, 29: 4, 33: 0, 35: 0, 87: 0, 86: -28, 91: 6, 92: 6,
       54: 6, 50: 22, 51: 18, 52: 18}
if DLANE:
    if DLANE not in ('D2', 'D1'):
        raise SystemExit('--dlane must be D2 or D1')
    _pre = dict(_D2)
    if DLANE == 'D1':
        _pre.update({5: -6, 6: -3})
    for k_, v_ in _pre.items():
        WMAP.setdefault(k_, v_)
CMAP = {int(k): int(v) for k, v in json.loads(opt('C', '{}')).items()}
K7DEFS = '--k7defs' in sys.argv
if K7DEFS:
    _WSTAR = {0: -1, 1: -1, 2: 1, 3: 1, 4: 1, 5: 1, 6: 1, 7: 1, 50: -2, 51: -3, 52: -3, 86: 2, 92: -2, 93: -5}
    _C6 = {2: 6, 50: -30, 51: -30, 52: -36, 54: -18, 86: 12, 91: -30, 92: -54, 93: -54}
    assert {k: v for k, v in WMAP.items() if v != 0} == _WSTAR, ('--k7defs: --W is not W*', WMAP)
    assert {k: v for k, v in CMAP.items() if v != 0} == _C6, ('--k7defs: --C is not C6', CMAP)
GRADED = bool(WMAP) or bool(RMAP) or bool(CMAP)
CENTRE_W = {}
DMS = int(opt('dms', '3'))
DMT = int(opt('dmt', '18'))
TBAIL = float(opt('tbail', '0'))
MAXL = int(opt('maxleaves', '4096'))
MCMODE = opt('mc', 'centre')
SCMODE = opt('scales', 'auto')
TNMUL = float(opt('tnmul', '1.25'))
PROCS = int(opt('procs', '1'))
ONLY = [int(x) for x in opt('leaves', '').split(',') if x != '']
S5SLOTS = [int(x) for x in opt('s5slots', '16,17,19,20').split(',')]
SPDSLOTS = [int(x) for x in opt('spdslots', '18,15').split(',')]

KMIN = int(opt('kmin', '-80'))
PARTMODE = opt('parts', 'both')
SPLIT = '--split' in ARGV

MODE3 = '--mode3' in ARGV
ROOTFREE = '--rootfree' in ARGV
TMOPT = opt('tm', 'auto')
if MODE3 or ROOTFREE:
    SPLIT = True
if MODE3 and ROOTFREE:
    raise SystemExit('--mode3 and --rootfree exclude each other')

PARTBASE = int(opt('part-base', '0'))

def parts_file(c):
    if PARTMODE == 'both':
        return [2 * c, 2 * c + 1]
    if PARTMODE == 'sig4':
        return [4 * c, 4 * c + 1, 4 * c + 2, 4 * c + 3]
    if PARTMODE == 'one':
        return [c]
    if PARTMODE == 'sigk':
        return [4 * c + SIGK]
    return [2 * c]

SIGK = int(opt('sigk', '0'))

def lean_part(c, fp):
    if PARTMODE == 'sigk':
        return PARTBASE + 2 * c
    return PARTBASE + fp

def parts_of(c):
    if ODDV and c % 2 == 1 and c not in LABELS:
        return []
    return [lean_part(c, p) for p in parts_file(c)]

def parts_text():
    t_ = {'both': '[2 * c, 2 * c + 1]', 'sig4': '[4 * c, 4 * c + 1, 4 * c + 2, 4 * c + 3]', 'one': '[c]'}.get(PARTMODE, '[2 * c]')
    if PARTBASE:

        t_ = ' else '.join('if c = %d then [%s]' % (c, ', '.join(str(k_) for k_ in parts_of(c))) for c in LABELS) + ' else [2 * c]'
    if ODDV:
        t_ = 'if c % 2 = 1 then [] else ' + t_
    return t_
REPORT = opt('report')
CHUNK = int(opt('chunk', '24'))

def getd(lst, i, dflt=0):
    return lst[i] if i < len(lst) else dflt

def setl(lst, i, v):
    out = list(lst)
    if i < len(out):
        out[i] = v
    return out

def halfL(b, d):
    c, h = getd(b[0], d), getd(b[1], d)
    return (setl(b[0], d, c - h + h // 2), setl(b[1], d, h // 2))

def halfR(b, d):
    c, h = getd(b[0], d), getd(b[1], d)
    return (setl(b[0], d, c + h // 2), setl(b[1], d, h - h // 2))

def leaves_of(tr, b):
    if tr is None:
        return [b]
    d, lt, rt = tr
    return leaves_of(lt, halfL(b, d)) + leaves_of(rt, halfR(b, d))

def tr_text(tr):
    if tr is None:
        return 'Tr.lf'
    d, lt, rt = tr
    return '(Tr.nd %d %s %s)' % (d, tr_text(lt), tr_text(rt))

def load_sidecar(path):
    d = json.load(open(path))
    leaves, kL = [], None
    def flatTM(t):
        if isinstance(t[1], list):
            return [t[0]] + list(t[1]) + list(t[2]) + [t[3]]
        return t
    if 'stage1' in d:
        raw = [(((lf['box'][0][:2] + [lf['box'][0][2]], lf['box'][1][:2] + [lf['box'][1][2]]) if len(lf['box'][0]) > 2 else
                 (lf['box'][0] + [d['sc']], lf['box'][1] + [d['sr']])), lf['lits']) for lf in d['stage1']]
    elif 'coarse' in d:
        raw = []
        for lf in d['coarse']:
            lits = {}
            for ent in list(lf.get('extra', [])) + list(lf.get('outs', [])):
                s_, re_, im_ = ent
                lits[str(s_)] = [flatTM(re_), flatTM(im_)]
            raw.append(((list(lf['box'][0][:3]), list(lf['box'][1][:3])), lits))
    else:
        raw = [((lf['box'][0], lf['box'][1]), lf['outs']) for lf in d['leaves']]
    sbox = opt('sbox')
    if sbox:
        lo_, hi_ = (float(x) for x in sbox.split(','))
        sc_, sh_ = int(round((lo_ + hi_) / 2 * SC)), int(math.ceil((hi_ - lo_) / 2 * SC)) + 1
        raw = [((list(bc[:-1]) + [sc_], list(bh[:-1]) + [sh_]), lits) for (bc, bh), lits in raw]
    for (bc, bh), lits in raw:
        k = len(bc) - 1
        if kL is None:
            kL = k
        if k != kL or len(bh) != len(bc):
            raise SystemExit('sidecar: inconsistent box dims')

        def tmj(a):
            a = [int(x) for x in a]
            lv = a[1:1 + kL]
            Qd, idx = {}, 1 + kL
            for s_ in range(kL):
                for t_ in range(s_, kL):
                    Qd[(s_, t_)] = a[idx]
                    idx += 1
            if idx != len(a) - 1:
                raise SystemExit('sidecar: TM length %d, expected %d' % (len(a), idx + 1))
            return (a[0], lv, Qd, a[idx])
        outs = {int(s_): (tmj(v[0]), tmj(v[1])) for s_, v in lits.items()}
        leaves.append(((list(map(int, bc)), list(map(int, bh))), outs))
    meta = {k_: d[k_] for k_ in ('line', 'record', 'cell', 'slab', 'labels', 'scales', 'Tn', 'consumer', 'tube_theorem') if k_ in d}
    return kL, leaves, meta

def ce_vars(t, acc):
    op = t[0]
    if op == 'var':
        acc.add(int(t[1]))
    elif op in ('cst', 'icst'):
        pass
    else:
        for u in t[1:]:
            ce_vars(u, acc)
    return acc

def powT(k):
    return ['cst', SC, 0] if k == 0 else ['mul', ['var', TSLOT], powT(k - 1)]

def padT(k, e):
    return e if k == 0 else ['mul', powT(k), e]

def padC(kt, kc, e):
    return padT(kt, e) if kc == 0 else ['mul', ['cst', (2 ** kc) * SC, 0], padT(kt, e)]

def readC(i):
    r = RMAP.get(i, 0)
    return ['var', i] if r == 0 else ['mul', ['cst', (2 ** r) * SC, 0], ['var', i]]

def gradeCEC(W, C, e):
    op = e[0]
    if op == 'cst':
        if len(e) == 2:
            raise SystemExit('integer cst form not supported in graded mode')
        return (['cst', e[1], e[2]], 0, 0)
    if op == 'var':
        i = int(e[1])
        return (readC(i), W(i), C(i) + RMAP.get(i, 0))
    if op in ('neg', 'conj'):
        ea, wa, ca = gradeCEC(W, C, e[1])
        return ([op, ea], wa, ca)
    if op == 'mul':
        ea, wa, ca = gradeCEC(W, C, e[1])
        eb, wb, cb = gradeCEC(W, C, e[2])
        return (['mul', ea, eb], wa + wb, ca + cb)
    if op in ('add', 'sub'):
        ea, wa, ca = gradeCEC(W, C, e[1])
        eb, wb, cb = gradeCEC(W, C, e[2])
        w, c = min(wa, wb), max(ca, cb)
        return ([op, padC(wa - w, c - ca, ea), padC(wb - w, c - cb, eb)], w, c)
    raise SystemExit('graded: unsupported CE op %s' % op)

def int_div_trunc(a, b):
    q = abs(a) // abs(b)
    return q if (a >= 0) == (b > 0) else -q

def grade_steps(steps_json, n0):
    Wd, Cd = dict(WMAP), dict(CMAP)

    def W(i):
        return Wd.get(i, 0)

    def C(i):
        return Cd.get(i, 0)
    out, ok = [], True
    for idx, st in enumerate(steps_json):
        n = n0 + idx
        kind = st['kind']
        if kind == 'ce':
            e2, w, c = gradeCEC(W, C, st['x'])
            out.append({'slot': n, 'kind': 'ce', 'x': e2, 'name': st.get('name')})
        elif kind == 'rcp':
            i = int(st['x'])
            w, c = -W(i), -C(i)
            out.append(dict(st))
        elif kind == 'sqrt':
            i = int(st['x'])
            if W(i) % 2 != 0 or C(i) % 2 != 0:
                ok = False
            w, c = int_div_trunc(W(i), 2), int_div_trunc(C(i), 2)
            out.append(dict(st))
        else:
            raise SystemExit('graded: unsupported step kind %s' % kind)
        Wd[n], Cd[n] = w, c
    return out, ok, Wd, Cd

def load_tail(c, pk):
    tl = json.load(open(TAILPAT % pk))
    n0 = int(tl['n0'])
    sj = tl['steps']
    for idx, st in enumerate(sj):
        if int(st['slot']) != n0 + idx:
            raise SystemExit('tail %d: step %d writes slot %s, expected %d' % (c, idx, st['slot'], n0 + idx))

    if opt('patch-name'):
        if opt('mod'):
            raise SystemExit('--patch-name is a diagnostic: no Lean output')
        _pm = dict((a, int(b)) for a, b in (x.split(':') for x in opt('patch-name').split(',')))
        sj = [dict(st) for st in sj]
        for st in sj:
            if st.get('name') in _pm:
                st['kind'] = 'ce'
                st['x'] = ['var', _pm[st['name']]]
    chk, Wf, Cf = True, {}, {}
    if GRADED and opt('centres', '') == 'auto' and not CENTRE_W:

        _sj0, _ok0, Wf0, _Cf0 = grade_steps(sj, n0)
        nm0 = {st.get('name'): int(st['slot']) for st in tl['steps'] if st.get('name')}
        for i_ in range(5):
            for j_ in range(5):
                for nm in ('jk%d%d' % (i_, j_), 'a%d%d' % (i_, j_)):
                    if nm in nm0:
                        CENTRE_W[94 + 5 * i_ + j_] = Wf0.get(nm0[nm], 0)
                        break
        WMAP.update(CENTRE_W)
    if GRADED:
        sj, chk, Wf, Cf = grade_steps(sj, n0)
        if not chk:
            raise SystemExit('tail %d: chk3C fails (odd pair under a sqrt)' % c)
    steps = []
    for st in sj:
        s_, kind = int(st['slot']), st['kind']
        if kind == 'ce':
            steps.append((s_, 'ce', st['x'], frozenset(ce_vars(st['x'], set()))))
        elif kind in ('rcp', 'sqrt'):
            steps.append((s_, kind, int(st['x']), frozenset([int(st['x'])])))
        else:
            raise SystemExit('tail %d: unsupported step kind %s' % (c, kind))
    names = {st.get('name'): int(st['slot']) for st in tl['steps'] if st.get('name')}
    regs = [p['regs'] for p in tl['parts']] if 'parts' in tl else [tl['regs']]
    quslots = set(r['QU'] for r in regs if 'QU' in r)
    fs = tl['fsE']
    qu_f = [all(a // 4 in quslots for cl in f for a in cl) for f in fs]
    dl = {}
    for i_ in range(5):
        for j_ in range(5):
            for nm in ('dl%d%d' % (i_, j_), 'dl%d%d_p' % (i_, j_)):
                if nm in names:
                    dl[(i_, j_)] = names[nm]
                    break
    if len(dl) not in (0, 25):
        raise SystemExit('tail %d: found %d of the 25 dl_ij steps' % (c, len(dl)))

    first = None
    if not ROOTFREE:
        for idx, (s_, kind, x, vs) in enumerate(steps):
            if 12 in vs:
                first = idx
                break
    if first is None:
        first = len(steps)
    if tl.get('suffix_from') is not None and not ROOTFREE:
        sf = int(tl['suffix_from']) - n0
        if sf > first:
            raise SystemExit('tail %d: suffix_from %d after the first T-reading step %d' % (pk, n0 + sf, n0 + first))
        first = sf
    sfx_slot = n0 + first
    fs_reads = set(a // 4 for f in fs for cl in f for a in cl)
    reads = set(fs_reads)
    for (s_, kind, x, vs) in steps[first:]:
        reads |= set(vs)
    mids = sorted(r for r in reads if n0 <= r < sfx_slot)
    out = {'label': c, 'part': pk, 'n0': n0, 'steps': steps, 'fs': fs, 'qu_f': qu_f, 'regs': regs, 'names': names, 'Wf': Wf, 'Cf': Cf,
           'dl': dl, 'tag': tl.get('tag'), 'patched': tl.get('patched'),
           'prefix': steps[:first], 'suffix': steps[first:], 'sfx_slot': sfx_slot, 'mids': mids,
           'layout': tl.get('layout') or {}}

    if MODE3 or ROOTFREE:
        if tl.get('shared_to') is None and '--no-share' not in ARGV:
            raise SystemExit('tail %d: --mode3 / --rootfree need a shared-first tail ("shared_to"; mixEBQ1 v8s / v8t) or --no-share' % pk)

        sh = 0 if '--no-share' in ARGV else int(tl['shared_to']) - n0
        if not (0 <= sh <= first):
            raise SystemExit('tail %d: shared_to %d outside [n0, suffix start %d]' % (pk, n0 + sh, sfx_slot))
        later = set(fs_reads)
        for (s_, kind, x, vs) in steps[sh:]:
            later |= set(vs)
        out['gS'] = steps[:sh]
        out['n1'] = n0 + sh
        out['midS'] = sorted(r for r in later if n0 <= r < n0 + sh)
        if MODE3:
            out['gL'] = steps[sh:first]
            out['midL'] = sorted(r for r in reads if n0 + sh <= r < sfx_slot)
        else:
            out['gR'] = steps[sh:]
    return out

KL, LEAVES, META = load_sidecar(SIDE)

DROPL = set(int(x) for x in opt('drop-lits', '').split(',') if x != '')
if DROPL:
    for b_, lits_ in LEAVES:
        for s_ in list(lits_):
            if s_ in DROPL:
                del lits_[s_]

REMSC = opt('rem-scale', None)
if REMSC:
    if opt('mod'):
        raise SystemExit('--rem-scale is a diagnostic: no Lean output (--mod) allowed')
    _rx = REMSC.split(':')
    _f = float(_rx[0])
    _sl = set(int(x) for x in _rx[1].split('+')) if len(_rx) > 1 and _rx[1] else None
    for b_, lits_ in LEAVES:
        for s_ in list(lits_):
            if _sl is None or s_ in _sl:
                (c1, l1, q1, e1), (c2, l2, q2, e2) = lits_[s_]
                lits_[s_] = ((c1, l1, q1, int(math.ceil(e1 * _f))), (c2, l2, q2, int(math.ceil(e2 * _f))))

if '--huge-lift' in ARGV:
    for b_, lits_ in LEAVES:
        XL = M.Ctx(KL, [getd(b_[1], t_) for t_ in range(KL)])
        envL = dict(lits_)
        rw = M.crecip(envL[3], XL)[0]
        if rw is None:
            raise SystemExit('--huge-lift: 1 / slot 3 (w) fails on a stage-1 leaf')
        envL[-1] = rw
        lits_[4] = M.ceval(['mul', ['var', 4], ['var', -1]], envL, XL)
        lits_[7] = M.ceval(['mul', ['var', 7], ['var', -1]], envL, XL)
        lits_[3] = rw

RCPOUT = opt('rcp-out', None)
RCPO = None
if RCPOUT:

    RCPO = tuple(int(x) for x in RCPOUT.split(':'))
    for b_, lits_ in LEAVES:
        if RCPO[0] in lits_:
            raise SystemExit('--rcp-out: slot %d is already a sidecar literal' % RCPO[0])
        if RCPO[1] not in lits_:
            raise SystemExit('--rcp-out: source slot %d missing on a stage-1 leaf' % RCPO[1])
        XL = M.Ctx(KL, [getd(b_[1], t_) for t_ in range(KL)])
        r_ = M.crecip(lits_[RCPO[1]], XL)[0]
        if r_ is None:
            raise SystemExit('--rcp-out: rcp of slot %d fails on a stage-1 leaf (literal straddles 0)' % RCPO[1])
        lits_[RCPO[0]] = r_
if CMAP:

    for b_, lits_ in LEAVES:
        XL = M.Ctx(KL, [getd(b_[1], t_) for t_ in range(KL)])
        for s_ in list(lits_.keys()):
            c_ = CMAP.get(s_, 0)
            if c_ < -80:
                raise SystemExit('--C: C %d at slot %d < -80' % (c_, s_))
            lits_[s_] = M.ceval(['mul', ['cst', 2 ** (80 + c_), 0], ['var', 0]], {0: lits_[s_]}, XL)
    print('v7k: stage-1 literals scaled by 2^(C m) (cscaleT) on %d leaves, C map %s' % (len(LEAVES), CMAP), flush=True)
KX = KL + 2
TAILS = [load_tail(c, pk) for c in LABELS for pk in parts_file(c)]
for t_ in TAILS:
    t_['fpart'] = t_['part']
    t_['part'] = lean_part(t_['label'], t_['fpart'])
N0 = TAILS[0]['n0']
if any(t['n0'] != N0 for t in TAILS):
    raise SystemExit('tails disagree on n0')
GS, MIDS_ALL, TMSLOT_RF = None, [], None

BASE_READS = set(r for t_ in TAILS for (s_, kind_, x_, vs_) in t_['steps'] for r in vs_ if r < N0)
BASE_READS |= set(a // 4 for t_ in TAILS for f_ in t_['fs'] for cl_ in f_ for a in cl_ if a // 4 < N0)
if MODE3 or ROOTFREE:

    def _canon(st):
        return json.dumps([st[0], st[1], st[2]], sort_keys=True)
    GS = TAILS[0]['gS']
    g0 = [_canon(st) for st in GS]
    for t_ in TAILS[1:]:
        if [_canon(st) for st in t_['gS']] != g0:
            raise SystemExit('v7: the shared chain gS differs between part %d and part %d' % (TAILS[0]['part'], t_['part']))
    MIDS_ALL = sorted(set(r for t_ in TAILS for r in t_['midS']))
    if ROOTFREE:
        TMSLOT_RF = TAILS[0]['layout'].get('Tm')

        if TMSLOT_RF not in (12, 14, None):
            raise SystemExit('v7 --rootfree: unexpected Tm slot in the tail layout: %s' % TAILS[0]['layout'])
        if any(t_['layout'].get('Tm') != TMSLOT_RF for t_ in TAILS):
            raise SystemExit('v7 --rootfree: tails disagree on the Tm slot')
PAIRS = T.pairs(KX)
Q0 = {p: 0 for p in PAIRS}
if SPLIT and KL != 2 and not opt('rfprobe') and '--kl-any' not in ARGV:

    raise SystemExit('split mode = EBGTPS on minkA MinkALeafSplitV1: kL must be 2 (dims 2 / 3 / 4), got %d' % KL)
if '--kl-any' in ARGV and opt('mod'):
    raise SystemExit('--kl-any is engine-only: no Lean output (the split consumers need kL = 2)')
if GRADED and any(WMAP.get(k, 0) != 0 for k in (8, 9, 10)):
    raise SystemExit('EBGT needs W 8 = W 9 = W 10 = 0')

def zt():
    return (T.tconst(0, KX), T.tconst(0, KX))

def parslot(c, d):
    return ((c, [SC if i == d else 0 for i in range(KX)], dict(Q0), 0), T.tconst(0, KX))

def cstslot(re, im, e):
    return ((re, [0] * KX, dict(Q0), e), (im, [0] * KX, dict(Q0), e))

def lit_k(t):
    c, l, Q, e = t
    return (c, [l[i] if i < KL else 0 for i in range(KX)],
            {p: (Q.get(p, 0) if (p[0] < KL and p[1] < KL) else 0) for p in PAIRS}, e)

LITK = {}

def lits_of(i):
    if i not in LITK:
        LITK[i] = {s_: (lit_k(L[0]), lit_k(L[1])) for s_, L in LEAVES[i][1].items()}
    return LITK[i]

def cs_lookup(cs, k):
    for s_, v in cs:
        if s_ == k:
            return v
    return None

def is_ret(cs, k):

    return k in (8, 9, 10) or (k == 12 and not ROOTFREE) or cs_lookup(cs, k) is not None

def base_env(i, b, cs):
    env = {}
    Z = zt()
    for s_ in range(N0):
        if is_ret(cs, s_):
            if s_ == 8:
                env[s_] = parslot(getd(b[0], KL), KL)
            elif s_ == 9:
                env[s_] = cstslot(-HALF, OMGN, 1)
            elif s_ == 10:
                env[s_] = cstslot(-HALF, -OMGN, 1)
            elif s_ == 12:
                env[s_] = parslot(getd(b[0], KL + 1), KL + 1)
            else:
                re, im = cs_lookup(cs, s_)
                env[s_] = cstslot(re, im, 0)
        else:
            env[s_] = Z
    for s_, L in lits_of(i).items():
        env[s_] = L
    return env

def run_tail(steps, env, X):
    for (s_, kind, x, vs) in steps:
        if kind == 'ce':
            if any(env.get(v) is None for v in vs):
                env[s_] = None
                continue
            env[s_] = M.ceval(x, env, X)
        else:
            a = env.get(x)
            if a is None:
                env[s_] = None
                continue
            env[s_] = M.crecip(a, X)[0] if kind == 'rcp' else M.csqrtT(a, X)
    return env

def atom_ok(env, a, hb):
    return env.get(a // 4) is not None and M.atomOK(env, a, hb)

def fm_ok(env, f, hb):
    return any(all(atom_ok(env, a, hb) for a in cl) for cl in f)

def static_checks(i, cs):
    outs = set(LEAVES[i][1].keys())
    bad = []
    for s_ in ((8, 9, 10) if ROOTFREE else (8, 9, 10, 12)):
        if s_ in outs:
            bad.append('hnoR: output slot %d' % s_)
    for s_ in outs:
        if s_ >= N0:
            bad.append('hnoR: output slot %d >= n0' % s_)
    for s_ in (8, 9, 10, 11):
        if cs_lookup(cs, s_) is not None:
            bad.append('csOK: constant at %d' % s_)
    for s_ in outs:
        if cs_lookup(cs, s_) is not None:
            bad.append('csOK: constant at output slot %d' % s_)
    if cs_lookup(cs, 12) is not None and not ROOTFREE:
        bad.append('lookup 12 not none')
    for s_, _v in cs:
        if s_ >= N0:
            bad.append('csOf key %d >= n0' % s_)

    def allowed(r):
        return r in outs or is_ret(cs, r)
    for tl in TAILS:
        for (s_, kind, x, vs) in tl['steps']:
            for r in vs:
                if not (allowed(r) or (N0 <= r < s_)):
                    bad.append('readsOK: label %d step slot %d reads %d' % (tl['label'], s_, r))
        n2 = N0 + len(tl['steps'])
        for f in tl['fs']:
            for cl in f:
                for a in cl:
                    r = a // 4
                    if not (allowed(r) or (N0 <= r < n2)):
                        bad.append('fmReadsOK: label %d atom %d' % (tl['label'], a))
    return bad

def cnum(z):
    return complex(z[0][0] / SC, z[1][0] / SC)

def rel_width(z, hb):
    if z is None:
        return None
    mag = abs(z[0][0]) + abs(z[1][0])
    dev = M.tdev(z[0], hb) + M.tdev(z[1], hb)
    return dev / max(mag, 1)

def split_score(env, tl, fo, hb):
    sc = [0.0, 0.0]
    for fi, f in enumerate(tl['fs']):
        if fo[fi]:
            continue
        if tl['qu_f'][fi]:
            sc[0] += 1.0
            continue
        part = tl['regs'][min(fi // 2, len(tl['regs']) - 1)]
        best = None
        for nm in ('QZ', 'EB', 'G'):
            sl = part.get(nm)
            if sl is None:
                continue
            z = env.get(sl)
            rw = rel_width(z, hb)
            if rw is None:
                continue
            if best is None or rw < best[0]:
                best = (rw, z, nm)
        if best is None:
            continue
        z = best[1]
        mag = max(abs(z[0][0]) + abs(z[1][0]), 1)
        for k_, d in enumerate((KL, KL + 1)):
            sc[k_] += (abs(z[0][1][d]) + abs(z[1][1][d])) * hb[d] / SC / mag
        if best[2] in ('EB', 'G'):
            for nm in ('det5sq', 'Pdensq'):
                zz = env.get(part.get(nm, -1))
                if zz is None or not M.tposB(zz[0], hb):
                    sc[0] += 1.0
    return sc

def _tc(x, k):
    return (x, [0] * k, {p: 0 for p in T.pairs(k)}, 0)

def _mask_lift(t, kD, k):
    c, l, Q, e = t
    return (c, [l[s] if s < kD and s < len(l) else 0 for s in range(k)],
            {p: (Q.get(p, 0) if (p[0] < kD and p[1] < kD) else 0) for p in T.pairs(k)}, e)

def prefix_mids(i, bT, cs):
    env0, X3, hb3 = env3_base(i, bT, cs)
    if MODE3 or ROOTFREE:

        envS = run_tail(GS, dict(env0), X3)
        mS = {s_: envS.get(s_) for s_ in MIDS_ALL}
        out = {'_S': mS, '_L': {}}
        if ROOTFREE:
            out['_rf'] = rf_parts(env0, mS, X3, hb3)
        if MODE3:
            for tl in TAILS:
                env1 = dict(env0)
                env1.update(mS)
                env1 = run_tail(tl['gL'], env1, X3)
                mL = {s_: env1.get(s_) for s_ in tl['midL']}
                out['_L'][tl['part']] = mL
                d_ = dict(mS)
                d_.update(mL)
                out[tl['part']] = d_
        return out
    out = {}
    for tl in TAILS:
        env = run_tail(tl['prefix'], dict(env0), X3)
        out[tl['part']] = {s_: env.get(s_) for s_ in tl['mids']}
    return out

def env3_base(i, bT, cs):
    k3 = KL + 1
    hb3 = [getd(bT[1], t) for t in range(k3)]
    X3 = M.Ctx(k3, hb3)
    Z = (_tc(0, k3), _tc(0, k3))
    env0 = {}
    for s_ in range(N0):
        if s_ == 8:
            env0[s_] = ((getd(bT[0], KL), [SC if t == KL else 0 for t in range(k3)], {p: 0 for p in T.pairs(k3)}, 0), _tc(0, k3))
        elif s_ == 9:
            env0[s_] = ((-HALF, [0] * k3, {p: 0 for p in T.pairs(k3)}, 1), (OMGN, [0] * k3, {p: 0 for p in T.pairs(k3)}, 1))
        elif s_ == 10:
            env0[s_] = ((-HALF, [0] * k3, {p: 0 for p in T.pairs(k3)}, 1), (-OMGN, [0] * k3, {p: 0 for p in T.pairs(k3)}, 1))
        elif (s_ != 12 or ROOTFREE) and cs_lookup(cs, s_) is not None:
            re, im = cs_lookup(cs, s_)
            env0[s_] = ((re, [0] * k3, {p: 0 for p in T.pairs(k3)}, 0), (im, [0] * k3, {p: 0 for p in T.pairs(k3)}, 0))
        else:
            env0[s_] = Z
    for s_, L in LEAVES[i][1].items():
        env0[s_] = (_mask_lift(L[0], KL, k3), _mask_lift(L[1], KL, k3))
    return env0, X3, hb3

def rf_parts(env0, mS, X3, hb3):
    res = {}
    for tl in TAILS:
        env1 = dict(env0)
        env1.update(mS)
        env1 = run_tail(tl['gR'], env1, X3)
        fo = [fm_ok(env1, f, hb3) for f in tl['fs']]
        rec = {'c': tl['label'], 'pk': tl['part'], 'ok': all(fo), 'fs': fo}
        if not rec['ok']:
            pois = [s_ for (s_, kind, x, vs) in tl['gR'] if env1.get(s_) is None]
            if pois:
                rec['poison_first'] = pois[0]
        res[tl['part']] = rec
    return res

def lift_mids(m3):
    return {s_: (None if z is None else (_mask_lift(z[0], KL + 1, KX), _mask_lift(z[1], KL + 1, KX))) for s_, z in m3.items()}

if os.environ.get('FAST_FORMS'):          # for speed only: the same numbers from a compiled program, see fast_forms.py
    import fast_forms
    run_tail, atom_ok, lift_mids = fast_forms.install(M, run_tail, atom_ok, lift_mids, os.environ['FAST_FORMS'])

def eval_leaf(i, b, cs, mids=None):
    hb = [getd(b[1], t) for t in range(KX)]
    if any(h < 0 for h in hb):
        return False, {'why': 'hb<0', 'labels': []}
    X = M.Ctx(KX, hb)
    env0 = base_env(i, b, cs)
    info = {'labels': []}
    ok_all = True
    for tl in TAILS:
        if mids is not None:
            env = dict(env0)
            env.update(lift_mids(mids[tl['part']]))
            env = run_tail(tl['suffix'], env, X)
        else:
            env = run_tail(tl['steps'], dict(env0), X)
        fo = [fm_ok(env, f, hb) for f in tl['fs']]
        ok = all(fo)
        ok_all = ok_all and ok
        rec = {'c': tl['label'], 'pk': tl['part'], 'ok': ok, 'fs': fo}
        if not ok:
            rec['split'] = split_score(env, tl, fo, hb)

            pois = [s_ for (s_, kind, x, vs) in (tl['suffix'] if mids is not None else tl['steps']) if env.get(s_) is None]
            if pois:
                rec['poison_first'] = pois[0]
                rec['poison_name'] = [k_ for k_, v_ in tl['names'].items() if v_ == pois[0]][:1]
        info['labels'].append(rec)
    return ok_all, info

def eval_task(args):
    i, b, cs, mids = args
    t0 = time.time()
    ok, info = eval_leaf(i, b, cs, mids)
    info['t'] = round(time.time() - t0, 3)
    return ok, info

def choose_dim(info, b, depth):
    sc = [0.0, 0.0]
    for rec in info['labels']:
        if not rec['ok'] and 'split' in rec:
            sc[0] += rec['split'][0]
            sc[1] += rec['split'][1]
    if sc[0] == 0.0 and sc[1] == 0.0:
        d = (KL, KL + 1)[depth % 2]
    else:
        d = KL if sc[0] > sc[1] else KL + 1
    if getd(b[1], d) < 2:
        d = KL + 1 if d == KL else KL
    if getd(b[1], d) < 2:
        return None
    return d

def dyadic_pow2(e):
    return SC >> (-e) if e < 0 else SC << e

def tslot_centre(i):
    L = LEAVES[i][1].get(TSLOT)
    return (L[0][0] / SC) if L is not None else 1.0

def prep_sleaf(i, b2, log):
    tl = TAILS[0]
    one = (SC, 0)
    sc_cs = [(sl, one) for sl in S5SLOTS + SPDSLOTS]
    mc_cs = [(94 + k, (0, 0)) for k in range(25)]
    Tn = SC
    bT = (list(b2[0][:KL + 1]) + [(Tn + 1) // 2], list(b2[1][:KL + 1]) + [(Tn + 1) // 2 + 1])
    cs = [(13, (Tn, 0))] + sc_cs + mc_cs
    hb = [getd(bT[1], t) for t in range(KX)]
    X = M.Ctx(KX, hb)
    env = run_tail(tl['steps'], base_env(i, bT, cs), X)
    part = tl['regs'][0]
    det5 = env.get(part.get('det5', -1))
    pden = env.get(part.get('P_den', -1))
    notes = {}
    if SCMODE == 'auto' and det5 is not None and pden is not None:
        m5, mp = abs(cnum(det5)), abs(cnum(pden))
        e5 = -int(math.floor(math.log2(m5))) if m5 > 0 else 0
        ep = -int(math.floor(math.log2(mp))) if mp > 0 else 0
        def split_exp(tot, n):
            out_, rem_ = [], tot
            for k_ in range(n):
                e_ = max(KMIN, int(round(rem_ / (n - k_))))
                out_.append(e_)
                rem_ -= e_
            return out_
        es = split_exp(e5, len(S5SLOTS))
        eps_ = split_exp(ep, len(SPDSLOTS))
        notes.update({'log2det5': round(math.log2(m5), 2) if m5 > 0 else None, 'log2Pden': round(math.log2(mp), 2) if mp > 0 else None,
                      'S5': es, 'SPd': eps_, 'S5_short': sum(es) - e5, 'SPd_short': sum(eps_) - ep})
        sc_cs = [(sl, (dyadic_pow2(e_), 0)) for sl, e_ in zip(S5SLOTS, es)] + [(sl, (dyadic_pow2(e_), 0)) for sl, e_ in zip(SPDSLOTS, eps_)]
    elif SCMODE == 'auto':
        notes['scales'] = 'det5 / P_den poisoned at the s-leaf root: scales left at 1'
    if MCMODE == 'centre' and tl['dl']:
        mc = []
        for (i_, j_), sl in sorted(tl['dl'].items()):
            z = env.get(sl)
            mc.append((94 + 5 * i_ + j_, (z[0][0], z[1][0]) if z is not None else (0, 0)))
        mc_cs = mc
    cs = [(13, (Tn, 0))] + sc_cs + mc_cs
    s_c = getd(b2[0], KL) / SC
    r = s_c * s_c
    tcen = tslot_centre(i)
    x = None
    for tl_ in TAILS:
        env = run_tail(tl_['steps'], base_env(i, bT, cs), X)
        pt = tl_['regs'][0]
        ac, zc = env.get(pt.get('ac', -1)), env.get(pt.get('Zc', -1))
        if ac is None or zc is None:
            notes['tn_poison_label'] = tl_['label']
            continue
        a_, z_ = abs(cnum(ac)), abs(cnum(zc))
        if GRADED:

            for nm, val in (('ac', a_), ('Zc', z_)):
                sl = pt[nm]
                pv = val * 2.0 ** (-tl_['Cf'].get(sl, 0)) * tcen ** tl_['Wf'].get(sl, 0)
                if nm == 'ac':
                    a_ = pv
                else:
                    z_ = pv
        a2, z2 = a_ ** 2, z_ ** 2

        def f(x_):
            return (1 + r) ** 2 * x_ ** 8 - 2 * (a2 * x_ ** 6 + z2)
        lo, hi = 1e-12, 1.0
        while f(hi) <= 0 and hi < 1e12:
            hi *= 2
        for _ in range(200):
            mid = math.sqrt(lo * hi)
            if f(mid) > 0:
                hi = mid
            else:
                lo = mid
        x = hi if x is None else max(x, hi)
    if x is None:
        notes['tn'] = 'ac / Zc poisoned for every label: Tn search from 1'
        x = 1.0
    if GRADED:
        x = x * tcen ** (-WMAP.get(13, 0))
    mul = TNMUL
    okqu = False
    for attempt in range(16):
        Tn = int(math.ceil(mul * x * 256)) << 72
        bT = (list(b2[0][:KL + 1]) + [(Tn + 1) // 2], list(b2[1][:KL + 1]) + [(Tn + 1) // 2 + 1])
        cs = [(13, (Tn, 0))] + sc_cs + mc_cs
        hb = [getd(bT[1], t) for t in range(KX)]
        X = M.Ctx(KX, hb)
        okqu = True
        for tl_ in TAILS:
            env = run_tail(tl_['steps'], base_env(i, bT, cs), X)
            for fi, f in enumerate(tl_['fs']):
                if tl_['qu_f'][fi] and not fm_ok(env, f, hb):
                    okqu = False
        if okqu:
            break
        mul *= 1.25
    notes.update({'Tmax': Tn / SC, 'tn_float': x, 'qu_ok': okqu, 'tn_attempts': attempt + 1})

    cs = [(k_, v_) for (k_, v_) in cs if k_ in BASE_READS or k_ in (13, 15, 16, 17, 18, 19, 20)]
    log.append(notes)
    return cs, Tn, bT, okqu, notes

def tm_value(i):
    if TMOPT not in ('auto', 'm5'):
        return int(round(float(TMOPT) * SC))
    L = LEAVES[i][1].get(54)
    if L is None:
        return SC
    m5 = math.hypot(L[0][0], L[1][0]) / SC
    if m5 <= 0:
        return SC
    return dyadic_pow2(int(round(-math.log2(m5))))

def prep_sleaf_rf(i, b2, log):
    tl = TAILS[0]
    one = (SC, 0)
    sc_cs = [(sl, one) for sl in S5SLOTS + SPDSLOTS]
    mc_cs = [(94 + k, (0, 0)) for k in range(25)]
    tm_cs = [(TMSLOT_RF, (tm_value(i), 0))] if TMSLOT_RF is not None else []
    cs = tm_cs + sc_cs + mc_cs
    env0, X3, hb3 = env3_base(i, b2, cs)
    env = run_tail(tl['steps'], env0, X3)
    part = tl['regs'][0]
    det5 = env.get(part.get('det5', -1))
    pden = env.get(part.get('P_den', -1))
    notes = {'Tm': (tm_cs[0][1][0] / SC) if tm_cs else None, 'Tm_slot': TMSLOT_RF}
    if SCMODE == 'auto' and det5 is not None and pden is not None:
        m5, mp = abs(cnum(det5)), abs(cnum(pden))
        e5 = -int(math.floor(math.log2(m5))) if m5 > 0 else 0
        ep = -int(math.floor(math.log2(mp))) if mp > 0 else 0

        def split_exp(tot, n):
            out_, rem_ = [], tot
            for k_ in range(n):
                e_ = max(KMIN, int(round(rem_ / (n - k_))))
                out_.append(e_)
                rem_ -= e_
            return out_
        es = split_exp(e5, len(S5SLOTS))
        eps_ = split_exp(ep, len(SPDSLOTS))
        notes.update({'log2det5': round(math.log2(m5), 2) if m5 > 0 else None, 'log2Pden': round(math.log2(mp), 2) if mp > 0 else None,
                      'S5': es, 'SPd': eps_, 'S5_short': sum(es) - e5, 'SPd_short': sum(eps_) - ep})
        sc_cs = [(sl, (dyadic_pow2(e_), 0)) for sl, e_ in zip(S5SLOTS, es)] + [(sl, (dyadic_pow2(e_), 0)) for sl, e_ in zip(SPDSLOTS, eps_)]
    elif SCMODE == 'auto':
        notes['scales'] = 'det5 / P_den poisoned at the s-leaf: scales left at 1'
    if MCMODE == 'centre' and tl['dl']:
        mc = []
        for (i_, j_), sl in sorted(tl['dl'].items()):
            z = env.get(sl)
            mc.append((94 + 5 * i_ + j_, (z[0][0], z[1][0]) if z is not None else (0, 0)))
        mc_cs = mc
    cs = tm_cs + sc_cs + mc_cs
    if TMOPT == 'auto' and TMSLOT_RF is not None:

        env0, X3, hb3 = env3_base(i, b2, cs)
        env = run_tail(tl['steps'], env0, X3)
        part = tl['regs'][0]
        zc, ac, rk = env.get(part.get('Zc', -1)), env.get(part.get('ac', -1)), env.get(tl['names'].get('rK', -1))
        tlo = None
        if zc is not None and ac is not None and rk is not None:
            def lohi(z):
                c_ = abs(cnum(z))
                d_ = (M.tdev(z[0], hb3) + M.tdev(z[1], hb3)) / SC
                return c_ - d_, c_ + d_
            zlo, _zhi = lohi(zc)
            _alo, ahi = lohi(ac)
            _rlo, rhi = lohi(rk)
            if zlo > 0:
                def g(T_):
                    return 2 * T_ ** 6 * ((1 + rhi) ** 2 * T_ ** 2 + ahi ** 2) - zlo ** 2
                lo, hi = 0.0, 1.0
                while g(hi) < 0 and hi < 1e30:
                    hi *= 2
                for _ in range(200):
                    mid = 0.5 * (lo + hi)
                    if g(mid) < 0:
                        lo = mid
                    else:
                        hi = mid
                tlo = lo
        if tlo is not None and tlo > 0:
            tm = max(1, int(math.floor(0.99 * tlo * SC)))
            notes.update({'Tm_rule': 'tstar', 'tstar_lo': tlo, 'Tm': tm / SC})
        else:
            tm = dyadic_pow2(-20)
            notes.update({'Tm_rule': 'tstar: Zc encloses 0 or poisoned -> Tm = 2^-20 (QL cannot pass; DD / split)', 'Tm': tm / SC})
        tm_cs = [(TMSLOT_RF, (tm, 0))]
        cs = tm_cs + sc_cs + mc_cs

    if TMSLOT_RF is None:
        cs = [(12, (SC, 0))] + cs
    cs = [(k_, v_) for (k_, v_) in cs if k_ in BASE_READS or k_ in (12, 15, 16, 17, 18, 19, 20)]
    log.append(notes)
    return cs, notes

def t_tree(i, bT, cs, pool, hs_split=None):
    nodes = {(): bT}
    tree = {}
    frontier = [()]
    opens = []
    nleaf, nevals = 0, 0
    t0 = time.time()
    tsum = 0.0
    mids = prefix_mids(i, bT, cs) if SPLIT else None
    for depth in range(DMT + 1):
        if not frontier:
            break
        boxes = [nodes[p] for p in frontier]
        tasks = [(i, bx, cs, mids) for bx in boxes]
        res = pool.map(eval_task, tasks) if pool else [eval_task(tk) for tk in tasks]
        nevals += len(tasks)
        nxt = []
        for p, bx, (ok, info) in zip(frontier, boxes, res):
            tsum += info.get('t', 0.0)
            if ok:
                nleaf += 1
                continue
            d = None
            bail = (SPLIT and TBAIL > 0 and hs_split is not None and getd(bx[1], KL + 1) < TBAIL * hs_split)
            if depth < DMT and nleaf + len(nxt) + 2 <= MAXL and not bail:
                if SPLIT:
                    d = KL + 1 if getd(bx[1], KL + 1) >= 2 else None
                else:
                    d = choose_dim(info, bx, depth)
            if d is None:
                nleaf += 1
                opens.append({'path': ''.join(map(str, p)), 's': [getd(bx[0], KL) / SC, getd(bx[1], KL) / SC],
                              'T': [getd(bx[0], KL + 1) / SC, getd(bx[1], KL + 1) / SC],
                              'labels': [{k_: v for k_, v in rec.items() if k_ in ('c', 'pk', 'ok', 'fs', 'poison_first', 'poison_name')}
                                         for rec in info['labels']]})
                continue
            tree[p] = d
            nodes[p + (0,)] = halfL(bx, d)
            nodes[p + (1,)] = halfR(bx, d)
            nxt += [p + (0,), p + (1,)]
        frontier = nxt
        if opens and TBAIL > 0 and hs_split is not None:
            break

    def mk(p):
        d = tree.get(p)
        if d is None:
            return None
        return (d, mk(p + (0,)), mk(p + (1,)))
    return mk(()), nleaf, opens, nevals, time.time() - t0, tsum, mids

def run_stage1_leaf(i, pool):
    b1, lits = LEAVES[i]
    rep = {'leaf': i, 'box_s': [getd(b1[0], KL) / SC, getd(b1[1], KL) / SC], 'sleaves': []}
    t0 = time.time()
    plog = []

    def srec(b2, depth):
        can_s = depth < DMS and getd(b2[1], KL) >= 2
        if ROOTFREE:

            cs, notes = prep_sleaf_rf(i, b2, plog)
            bad = static_checks(i, cs)
            if bad:
                return None, [{'b2': b2, 'static': bad[:10]}]
            t0_ = time.time()
            mids = prefix_mids(i, b2, cs)
            rf = mids.pop('_rf')
            opens = [r_ for r_ in rf.values() if not r_['ok']]
            pz = [k_ for k_, v_ in mids['_S'].items() if v_ is None]
            if pz:
                opens.append({'why': 'midS poisoned', 'slots': pz[:5]})
            if opens and can_s:
                return split_s(b2, depth)
            return None, [{'b2': b2, 'cs': cs, 'opens': opens, 'sec': round(time.time() - t0_, 1), 'notes': notes, 'mids': mids,
                           'rf': rf, 'nT': 0}]
        cs, Tn, bT, okqu, notes = prep_sleaf(i, b2, plog)
        bad = static_checks(i, cs)
        if bad:
            return None, [{'b2': b2, 'static': bad[:10]}]
        if not okqu and can_s:
            return split_s(b2, depth)
        tr3, nl, opens, ne, dt, tsum, mids = t_tree(i, bT, cs, pool, getd(b2[1], KL) if can_s else None)
        if MODE3 and mids is not None:
            pz = [k_ for k_, v_ in mids['_S'].items() if v_ is None] + [k_ for d_ in mids['_L'].values() for k_, v_ in d_.items() if v_ is None]
            if pz:
                opens = list(opens) + [{'why': 'midS / midL poisoned (stage2A / stage2A3 would fail)', 'slots': pz[:5]}]
        if opens and can_s:
            return split_s(b2, depth)
        return None, [{'b2': b2, 'cs': cs, 'Tn': Tn, 'bT': bT, 't3': tr3, 'nT': nl, 'opens': opens, 'evals': ne,
                       'sec': round(dt, 1), 'cpu_eval_s': round(tsum, 1), 'notes': notes, 'mids': mids}]

    def split_s(b2, depth):
        l_, ls = srec(halfL(b2, KL), depth + 1)
        r_, rs = srec(halfR(b2, KL), depth + 1)
        return (KL, l_, r_), ls + rs
    t2, sl = srec((list(b1[0]), list(b1[1])), 0)
    rep['t2'] = t2
    rep['sleaves'] = sl
    rep['nS'] = len(sl)
    rep['nT'] = sum(x.get('nT', 0) for x in sl)
    rep['open'] = sum(len(x.get('opens', [])) for x in sl) + sum(1 for x in sl if 'static' in x)
    rep['sec'] = round(time.time() - t0, 1)
    return rep

def li(x):
    return '(%d)' % x if x < 0 else str(x)

def box_text(b):
    return '([%s], [%s])' % (', '.join(li(x) for x in b[0]), ', '.join(li(x) for x in b[1]))

def cs_text(cs):
    return '[%s]' % ', '.join('(%d, (%s, %s))' % (s_, li(v[0]), li(v[1])) for s_, v in cs)

def fun_text(mp_, ty, dflt='0'):
    if not mp_:
        return 'fun _ => %s' % dflt
    return 'fun i => ' + ' else '.join('if i = %d then %s' % (k, li(v)) for k, v in sorted(mp_.items())) + ' else %s' % dflt

HDR = ['set_option autoImplicit false', 'set_option maxRecDepth 100000', '']
OPENS = 'open HA1.GK HA1.GK.TM2 L8B.F1.Iv MinkALeaf MinkALeaf.Rcp2 MinkA.CoreK1 MinkA.CoreK1.R5 RCF2.EC E1D.EBC'

def lean_modules(reps):
    MOD = opt('mod')
    LD = opt('leandir')
    IMP = [x for x in opt('imp', '').split(',') if x]
    B1 = opt('b1', 'b1Of')
    OUTS = opt('outs', 'outsOf')
    TAILOF = opt('tailof', 'tailOf')
    FSOF = opt('fsof', 'fsOf')
    if not MOD or not LD:
        raise SystemExit('--mod and --leandir are required for Lean output')
    base = os.path.join(LD, *MOD.split('.'))
    files = {}

    D = ['import E1D.EBConsV3'] + ['import %s' % m for m in IMP] + [''] + HDR
    D += ['/-! # %s.Data (ebEng1 ebgt_emit_v2): data of E1D.EBC.restBoxKillAll_EBGT for %s, labels %s, kL %d. Generated. -/' % (
        MOD, os.path.basename(SIDE), LABELS, KL), '', 'namespace %s' % MOD, '', OPENS, '']
    D.append('noncomputable def SL : List Nat := [%s]' % ', '.join(str(c) for c in LABELS_SL))
    D.append('noncomputable def Wf : Nat → Int := %s' % fun_text(WMAP, 'Int'))
    D.append('noncomputable def Rf : Nat → Nat := %s' % fun_text(RMAP, 'Nat'))
    D.append('noncomputable def Cf : Nat → Int := %s' % fun_text(CMAP, 'Int'))
    D.append('noncomputable def tl (c : Nat) : List Step3 := %s c' % TAILOF)
    D.append('noncomputable def gT (c : Nat) : List Step3 := (E1D.Grade3C.gradeSteps3C 11 Rf (tl c) %d Wf Cf).1' % N0)
    D.append('noncomputable def fsE (c : Nat) : List (List (List Nat)) := %s c' % FSOF)
    D.append('noncomputable def t2L : List Tr := [%s]' % ', '.join(tr_text(r['t2']) for r in reps))
    D.append('noncomputable def t2Of (i : Nat) : Tr := t2L.getD i Tr.lf')
    D.append('noncomputable def csL : List (List (List (Nat × (Int × Int)))) := [%s]' % ', '.join(
        '[' + ', '.join(cs_text(x['cs']) for x in r['sleaves']) + ']' for r in reps))
    D.append('noncomputable def csOf (i j : Nat) : List (Nat × (Int × Int)) := (csL.getD i []).getD j []')
    D.append('noncomputable def TnL : List (List Int) := [%s]' % ', '.join('[' + ', '.join(li(x['Tn']) for x in r['sleaves']) + ']' for r in reps))
    D.append('noncomputable def TnOf (i j : Nat) : Int := (TnL.getD i []).getD j 0')
    D.append('noncomputable def bTL : List (List BoxL) := [%s]' % ', '.join('[' + ', '.join(box_text(x['bT']) for x in r['sleaves']) + ']' for r in reps))
    D.append('noncomputable def bTOf (i j : Nat) : BoxL := (bTL.getD i []).getD j ([], [])')
    D.append('noncomputable def t3L : List (List Tr) := [%s]' % ', '.join('[' + ', '.join(tr_text(x['t3']) for x in r['sleaves']) + ']' for r in reps))
    D.append('noncomputable def t3Of (i j : Nat) : Tr := (t3L.getD i []).getD j Tr.lf')
    D.append('')
    D.append('noncomputable def partsF (c : Nat) : List Nat := %s' % parts_text())
    D.append('theorem hgT : ∀ c ∈ SL, ∀ pk ∈ partsF c, gT pk = (E1D.Grade3C.gradeSteps3C 11 Rf (tl pk) %d Wf Cf).1 :=' % N0)
    D.append('  fun _ _ _ _ => rfl')
    D.append('theorem hchk : ∀ c ∈ SL, ∀ pk ∈ partsF c, E1D.Grade3C.chk3C 11 Rf (tl pk) %d Wf Cf = true := by' % N0)
    D.append('  decide +kernel')
    D += ['', 'end %s' % MOD]
    files[os.path.join(base, 'Data.lean')] = D

    items = []
    for i, r in enumerate(reps):
        G1 = '(%s %d)' % (B1, i)
        for j, x in enumerate(r['sleaves']):
            n3 = len(leaves_of(x['t3'], x['bT']))
            for k in range(n3):
                Tk = '((leafBoxes (t3Of %d %d) (bTOf %d %d)).getD %d ([], []))' % (i, j, i, j, k)
                items.append(['theorem sk_%d_%d_%d : sameK %d %s %s = true := by decide +kernel' % (i, j, k, KL, G1, Tk)])
                for c in LABELS_SL:
                    for pk in parts_of(c):
                        items.append(['set_option maxHeartbeats 0 in',
                                      'theorem st_%d_%d_%d_%d : stage2PK %d (%d + 2) (hbOf %s) (%s %d) (isRET (csOf %d %d))' % (i, j, k, pk, KL, KL, Tk, OUTS, i, i, j),
                                      '    (env2ET %d %s (csOf %d %d)) %d (gT %d) (fsE %d) 0 = true := by' % (KL, Tk, i, j, N0, pk, pk),
                                      '  decide +kernel'])
    chunks = []
    cur, ncur = [], 0
    for it in items:
        cur.append(it)
        if it[-1] == '  decide +kernel' and len(it) == 4:
            ncur += 1
        if ncur >= CHUNK:
            chunks.append(cur)
            cur, ncur = [], 0
    if cur:
        chunks.append(cur)
    for n, ch in enumerate(chunks):
        C = ['import %s.Data' % MOD, ''] + HDR + ['namespace %s' % MOD, '', OPENS, '']
        for it in ch:
            C += it
        C += ['', 'end %s' % MOD]
        files[os.path.join(base, 'C%d.lean' % n)] = C

    H = ['import %s.C%d' % (MOD, n) for n in range(len(chunks))] + [''] + HDR + ['namespace %s' % MOD, '', OPENS, '']
    nL = len(reps)
    for i, r in enumerate(reps):
        G1 = '(%s %d)' % (B1, i)
        H.append('theorem len2_%d : (leafBoxes (t2Of %d) %s).length = %d := by decide +kernel' % (i, i, G1, len(r['sleaves'])))
        for j, x in enumerate(r['sleaves']):
            n3 = len(leaves_of(x['t3'], x['bT']))
            S2 = '((leafBoxes (t2Of %d) %s).getD %d ([], []))' % (i, G1, j)
            H.append('theorem cs_%d_%d : csOK (csOf %d %d) (%s %d) = true := by decide +kernel' % (i, j, i, j, OUTS, i))
            H.append('theorem c12_%d_%d : ((csOf %d %d).lookup 12).isNone = true := by decide +kernel' % (i, j, i, j))
            H.append('theorem cov_%d_%d : coverTK %d %s (bTOf %d %d) 0 (TnOf %d %d) = true := by decide +kernel' % (i, j, KL, S2, i, j, i, j))
            H.append('theorem len3_%d_%d : (leafBoxes (t3Of %d %d) (bTOf %d %d)).length = %d := by decide +kernel' % (i, j, i, j, i, j, n3))
    G1 = '(%s i)' % B1
    S2 = '((leafBoxes (t2Of i) %s).getD j ([], []))' % G1
    T3 = '((leafBoxes (t3Of i j) (bTOf i j)).getD k ([], []))'
    H += ['', 'theorem hok2 : ∀ i < %d, ∀ j < (leafBoxes (t2Of i) %s).length,' % (nL, G1),
          '    csOK (csOf i j) (%s i) = true ∧ ((csOf i j).lookup 12).isNone = true ∧' % OUTS,
          '    coverTK %d %s (bTOf i j) 0 (TnOf i j) = true ∧' % (KL, S2),
          '    ∀ k < (leafBoxes (t3Of i j) (bTOf i j)).length,',
          '      sameK %d %s %s = true ∧ ∀ c ∈ SL, ∀ pk ∈ partsF c,' % (KL, G1, T3),
          '      stage2PK %d (%d + 2) (hbOf %s) (%s i) (isRET (csOf i j))' % (KL, KL, T3, OUTS),
          '        (env2ET %d %s (csOf i j)) %d (gT pk) (fsE pk) 0 = true := by' % (KL, T3, N0),
          '  intro i hi', '  interval_cases i']
    for i, r in enumerate(reps):
        H += ['  · intro j hj', '    rw [len2_%d] at hj' % i, '    interval_cases j']
        for j, x in enumerate(r['sleaves']):
            n3 = len(leaves_of(x['t3'], x['bT']))
            H += ['    · refine ⟨cs_%d_%d, c12_%d_%d, cov_%d_%d, ?_⟩' % (i, j, i, j, i, j), '      intro k hk',
                  '      rw [len3_%d_%d] at hk' % (i, j), '      interval_cases k']
            for k in range(n3):
                H += ['      · refine ⟨sk_%d_%d_%d, ?_⟩' % (i, j, k), '        intro c hc']
                for c in LABELS_SL:
                    H += ['        rcases List.mem_cons.mp hc with rfl | hc', '        · intro pk hpk']
                    for pk in parts_of(c):
                        H += ['          rcases List.mem_cons.mp hpk with rfl | hpk', '          · exact st_%d_%d_%d_%d' % (i, j, k, pk)]
                    H += ['          exact absurd hpk (by simp [partsF])']
                H += ['        exact absurd hc (by simp)']
    H += ['', 'end %s' % MOD, '', '#print axioms %s.hok2' % MOD]
    files[os.path.join(base, 'Hok2.lean')] = H
    for fp in files:
        if os.path.exists(fp):
            raise SystemExit('refusing to overwrite existing %s (KIT RULE 4: fresh module names)' % fp)
    os.makedirs(base, exist_ok=True)
    for fp, L in files.items():
        open(fp, 'w').write('\n'.join(L) + '\n')
    return sorted(files), len(items), len(chunks)

def ce_lean(t):
    op = t[0]
    if op == 'var':
        return '(CE.var %d)' % int(t[1])
    if op == 'cst':
        if len(t) != 3:
            raise SystemExit('integer cst form not supported in Lean output')
        return '(CE.cst %s %s)' % (li(int(t[1])), li(int(t[2])))
    if op in ('neg', 'conj'):
        return '(CE.%s %s)' % (op, ce_lean(t[1]))
    if op in ('mul', 'add', 'sub'):
        return '(CE.%s %s %s)' % (op, ce_lean(t[1]), ce_lean(t[2]))
    raise SystemExit('unsupported CE op %s' % op)

def steps_lean(steps):
    rows = []
    for (s_, kind, x, vs) in steps:
        if kind == 'ce':
            rows.append('  Step3.base (Step.ce %s)' % ce_lean(x))
        elif kind == 'rcp':
            rows.append('  Step3.base (Step.rcp %d)' % x)
        else:
            rows.append('  Step3.base (Step.sqrt %d)' % x)
    return '[\n' + ',\n'.join(rows) + ']'

def tm_lean_k(t, k):
    c, l, Q, e = t
    lin = (' else '.join('if t = %d then %s' % (d, li(l[d] if d < len(l) else 0)) for d in range(k)) + ' else 0') if k else '0'
    qd = [(s_, t_) for s_ in range(k) for t_ in range(s_, k)]
    quad = (' else '.join('if s = %d ∧ t = %d then %s' % (s_, t_, li(Q.get((s_, t_), 0))) for (s_, t_) in qd) + ' else 0') if qd else '0'
    return '(⟨%s, fun t => %s, fun s t => %s, %s⟩ : TM)' % (li(c), lin, quad, li(e))

def lean_modules_split(reps):
    MOD, LD = opt('mod'), opt('leandir')
    IMP = [x for x in opt('imp', '').split(',') if x]
    EXPL = '--explicit-s1' in ARGV
    B1 = 'b1Of' if EXPL else opt('b1', 'b1Of')
    OUTS = 'outsOf' if EXPL else opt('outs', 'outsOf')

    TAILOF = opt('tailof', 'tl')
    FSOF = opt('fsof', None)
    if not MOD or not LD:
        raise SystemExit('--mod and --leandir are required for Lean output')
    if not EXPL and [r['leaf'] for r in reps] != list(range(len(reps))):
        raise SystemExit('external --b1 / --outs: the run must cover every stage-1 leaf in order (hok2 is forall i < nL)')
    base = os.path.join(LD, *MOD.split('.'))
    files = {}
    pks = [t['part'] for t in TAILS]
    D = ['import E1D.EBConsV4'] + ['import %s' % m for m in IMP] + [''] + HDR
    D += ['/-! # %s.Data (ebEng1 ebgt_emit_v5 --split): data of E1D.EBC.restBoxKillAll_EBGTPS for %s, labels %s, parts %s, kL %d.' % (
        MOD, os.path.basename(SIDE), LABELS, pks, KL), 'Generated; every data def noncomputable (RULE N1). -/', '', 'namespace %s' % MOD, '', OPENS, '']
    if EXPL:
        D.append('noncomputable def b1L : List BoxL := [%s]' % ', '.join(box_text(LEAVES[r['leaf']][0]) for r in reps))
        D.append('noncomputable def b1Of (i : Nat) : BoxL := b1L.getD i ([], [])')
        D.append('noncomputable def outsL : List (List (Nat × CTM)) := [%s]' % ',\n  '.join(
            '[' + ', '.join('(%d, (%s, %s))' % (s_, tm_lean_k(v[0], KL), tm_lean_k(v[1], KL)) for s_, v in sorted(LEAVES[r['leaf']][1].items())) + ']'
            for r in reps))
        D.append('noncomputable def outsOf (i : Nat) : List (Nat × CTM) := outsL.getD i []')
    D.append('noncomputable def SL : List Nat := [%s]' % ', '.join(str(c) for c in LABELS))
    D.append('noncomputable def partsF (c : Nat) : List Nat := %s' % ('[2 * c, 2 * c + 1]' if PARTMODE == 'both' else '[2 * c]'))
    D.append('noncomputable def Wf : Nat → Int := %s' % fun_text(WMAP, 'Int'))
    D.append('noncomputable def Rf : Nat → Nat := %s' % fun_text(RMAP, 'Nat'))
    D.append('noncomputable def Cf : Nat → Int := %s' % fun_text(CMAP, 'Int'))
    for t in TAILS:
        D.append('noncomputable def gA%d : List Step3 := %s' % (t['part'], steps_lean(t['prefix'])))
        D.append('noncomputable def gB%d : List Step3 := %s' % (t['part'], steps_lean(t['suffix'])))
        D.append('noncomputable def fs%d : List (List (List Nat)) := [%s]' % (t['part'], ', '.join(
            '[' + ', '.join('[' + ', '.join(str(int(a)) for a in cl) + ']' for cl in f) + ']' for f in t['fs'])))
    sel = lambda nm, dflt: ' else '.join('if pk = %d then %s%d' % (p, nm, p) for p in pks) + ' else %s' % dflt
    D.append('noncomputable def gA (pk : Nat) : List Step3 := %s' % sel('gA', '[]'))
    D.append('noncomputable def gB (pk : Nat) : List Step3 := %s' % sel('gB', '[]'))
    if FSOF:
        D.append('noncomputable def fsE (pk : Nat) : List (List (List Nat)) := %s pk' % FSOF)
        D.append('theorem fsE_lit : ∀ c ∈ SL, ∀ pk ∈ partsF c, fsE pk = %s := by' % sel('fs', '[]'))
        D.append('  decide +kernel')
    else:
        D.append('noncomputable def fsE (pk : Nat) : List (List (List Nat)) := %s' % sel('fs', '[]'))
    D.append('noncomputable def tl (pk : Nat) : List Step3 := gA pk ++ gB pk')
    D.append('noncomputable def t2L : List Tr := [%s]' % ', '.join(tr_text(r['t2']) for r in reps))
    D.append('noncomputable def t2Of (i : Nat) : Tr := t2L.getD i Tr.lf')
    D.append('noncomputable def csL : List (List (List (Nat × (Int × Int)))) := [%s]' % ', '.join(
        '[' + ', '.join(cs_text(x['cs']) for x in r['sleaves']) + ']' for r in reps))
    D.append('noncomputable def csOf (i j : Nat) : List (Nat × (Int × Int)) := (csL.getD i []).getD j []')
    D.append('noncomputable def midL : List (List (List (Nat × List (Nat × CTM)))) := [%s]' % ',\n  '.join(
        '[' + ', '.join('[' + ', '.join('(%d, [%s])' % (pk, ', '.join('(%d, (%s, %s))' % (s_, tm_lean_k(z[0], KL + 1), tm_lean_k(z[1], KL + 1))
                                                                  for s_, z in sorted(x['mids'][pk].items())))
                                        for pk in pks) + ']' for x in r['sleaves']) + ']' for r in reps))
    D.append('noncomputable def midOf (i j pk : Nat) : List (Nat × CTM) := (((midL.getD i []).getD j []).lookup pk).getD []')
    D.append('noncomputable def TnL : List (List Int) := [%s]' % ', '.join('[' + ', '.join(li(x['Tn']) for x in r['sleaves']) + ']' for r in reps))
    D.append('noncomputable def TnOf (i j : Nat) : Int := (TnL.getD i []).getD j 0')
    D.append('noncomputable def bTL : List (List BoxL) := [%s]' % ', '.join('[' + ', '.join(box_text(x['bT']) for x in r['sleaves']) + ']' for r in reps))
    D.append('noncomputable def bTOf (i j : Nat) : BoxL := (bTL.getD i []).getD j ([], [])')
    D.append('noncomputable def t3L : List (List Tr) := [%s]' % ', '.join('[' + ', '.join(tr_text(x['t3']) for x in r['sleaves']) + ']' for r in reps))
    D.append('noncomputable def t3Of (i j : Nat) : Tr := (t3L.getD i []).getD j Tr.lf')
    D.append('')
    D.append('set_option maxHeartbeats 0 in')
    D.append('theorem hchk : ∀ c ∈ SL, ∀ pk ∈ partsF c, E1D.Grade3C.chk3C 11 Rf (%s pk) %d Wf Cf = true := by' % (TAILOF, N0))
    D.append('  decide +kernel')
    hg = ['set_option maxHeartbeats 0 in',
          'theorem hgT : ∀ c ∈ SL, ∀ pk ∈ partsF c, gA pk ++ gB pk = (E1D.Grade3C.gradeSteps3C 11 Rf (%s pk) %d Wf Cf).1 := by'
          % (TAILOF, N0),
          '  intro c hc']
    for c in LABELS:
        hg += ['  rcases List.mem_cons.mp hc with rfl | hc', '  · intro pk hpk']
        for pk in parts_of(c):
            hg += ['    rcases List.mem_cons.mp hpk with rfl | hpk', '    · rfl']
        hg += ['    exact absurd hpk (by simp)']
    hg += ['  exact absurd hc (by simp)']
    D += hg
    D += ['', 'end %s' % MOD]
    files[os.path.join(base, 'Data.lean')] = D
    items = []
    for i, r in enumerate(reps):
        G1 = '(%s %d)' % (B1, i)
        for j, x in enumerate(r['sleaves']):
            SJ = '((leafBoxes (t2Of %d) %s).getD %d ([], []))' % (i, G1, j)
            for pk in pks:
                items.append(['set_option maxHeartbeats 0 in',
                              'theorem sa_%d_%d_%d : E1D.StageGK.stage2AK 2 (hbOf %s) (%s %d) (isRE (csOf %d %d)) (env2E %d %s (csOf %d %d)) %d (gA %d) (midOf %d %d %d) = true := by'
                              % (i, j, pk, SJ, OUTS, i, i, j, KL, SJ, i, j, N0, pk, i, j, pk), '  decide +kernel'])
            n3 = len(leaves_of(x['t3'], x['bT']))
            for k in range(n3):
                Tk = '((leafBoxes (t3Of %d %d) (bTOf %d %d)).getD %d ([], []))' % (i, j, i, j, k)
                items.append(['theorem sk_%d_%d_%d : sameK %d %s %s = true ∧ sameK (%d + 1) %s %s = true := by decide +kernel'
                              % (i, j, k, KL, G1, Tk, KL, SJ, Tk)])
                for pk in pks:
                    items.append(['set_option maxHeartbeats 0 in',
                                  'theorem sb_%d_%d_%d_%d : E1D.StageGK2.stage2BqK 2 (hbOf %s) (%s %d) (midOf %d %d %d) (isRET (csOf %d %d)) (env2ET %d %s (csOf %d %d))'
                                  % (i, j, k, pk, Tk, OUTS, i, i, j, pk, i, j, KL, Tk, i, j),
                                  '    (%d + (gA %d).length) (gB %d) (fsE %d) = true := by' % (N0, pk, pk, pk), '  decide +kernel'])
    chunks, cur, ncur = [], [], 0
    for it in items:
        cur.append(it)
        if it[-1] == '  decide +kernel':
            ncur += 1
        if ncur >= CHUNK:
            chunks.append(cur)
            cur, ncur = [], 0
    if cur:
        chunks.append(cur)
    for n, ch in enumerate(chunks):
        C = ['import %s.Data' % MOD, ''] + HDR + ['namespace %s' % MOD, '', OPENS, '']
        for it in ch:
            C += it
        C += ['', 'end %s' % MOD]
        files[os.path.join(base, 'C%d.lean' % n)] = C
    H = ['import %s.C%d' % (MOD, n) for n in range(len(chunks))] + [''] + HDR + ['namespace %s' % MOD, '', OPENS, '']
    nL = len(reps)
    for i, r in enumerate(reps):
        G1 = '(%s %d)' % (B1, i)
        H.append('theorem len2_%d : (leafBoxes (t2Of %d) %s).length = %d := by decide +kernel' % (i, i, G1, len(r['sleaves'])))
        for j, x in enumerate(r['sleaves']):
            SJ = '((leafBoxes (t2Of %d) %s).getD %d ([], []))' % (i, G1, j)
            n3 = len(leaves_of(x['t3'], x['bT']))
            H.append('theorem s1_%d_%d : csOK (csOf %d %d) (%s %d) = true ∧ ((csOf %d %d).lookup 12).isNone = true ∧' % (i, j, i, j, OUTS, i, i, j))
            H.append('    (csOf %d %d).all (fun e => decide (e.1 < %d)) = true ∧ sameK %d %s %s = true ∧' % (i, j, N0, KL, G1, SJ))
            H.append('    coverTK %d %s (bTOf %d %d) 0 (TnOf %d %d) = true := by decide +kernel' % (KL, SJ, i, j, i, j))
            H.append('theorem len3_%d_%d : (leafBoxes (t3Of %d %d) (bTOf %d %d)).length = %d := by decide +kernel' % (i, j, i, j, i, j, n3))
    G1 = '(%s i)' % B1
    SJ = '((leafBoxes (t2Of i) %s).getD j ([], []))' % G1
    TK = '((leafBoxes (t3Of i j) (bTOf i j)).getD k ([], []))'
    H += ['', 'theorem hok2 : ∀ i < %d, ∀ j < (leafBoxes (t2Of i) %s).length,' % (nL, G1),
          '    csOK (csOf i j) (%s i) = true ∧ ((csOf i j).lookup 12).isNone = true ∧' % OUTS,
          '    (csOf i j).all (fun e => decide (e.1 < %d)) = true ∧' % N0,
          '    sameK %d %s %s = true ∧' % (KL, G1, SJ),
          '    coverTK %d %s (bTOf i j) 0 (TnOf i j) = true ∧' % (KL, SJ),
          '    (∀ c ∈ SL, ∀ pk ∈ partsF c,',
          '      E1D.StageGK.stage2AK 2 (hbOf %s) (%s i) (isRE (csOf i j))' % (SJ, OUTS),
          '        (env2E %d %s (csOf i j)) %d (gA pk) (midOf i j pk) = true) ∧' % (KL, SJ, N0),
          '    ∀ k < (leafBoxes (t3Of i j) (bTOf i j)).length,',
          '      sameK %d %s %s = true ∧' % (KL, G1, TK),
          '      sameK (%d + 1) %s' % (KL, SJ),
          '        %s = true ∧' % TK,
          '      ∀ c ∈ SL, ∀ pk ∈ partsF c,',
          '      E1D.StageGK2.stage2BqK 2 (hbOf %s) (%s i) (midOf i j pk)' % (TK, OUTS),
          '        (isRET (csOf i j)) (env2ET %d %s (csOf i j))' % (KL, TK),
          '        (%d + (gA pk).length) (gB pk) (fsE pk) = true := by' % N0,
          '  intro i hi', '  interval_cases i']

    def lab_part_split(indent, thm_of_pk):
        out = ['%sintro c hc' % indent]
        for c in LABELS:
            out += ['%srcases List.mem_cons.mp hc with rfl | hc' % indent, '%s· intro pk hpk' % indent]
            for pk in parts_of(c):
                out += ['%s  rcases List.mem_cons.mp hpk with rfl | hpk' % indent, '%s  · exact %s' % (indent, thm_of_pk(pk))]
            out += ['%s  exact absurd hpk (by simp)' % indent]
        out += ['%sexact absurd hc (by simp)' % indent]
        return out
    for i, r in enumerate(reps):
        H += ['  · intro j hj', '    rw [len2_%d] at hj' % i, '    interval_cases j']
        for j, x in enumerate(r['sleaves']):
            n3 = len(leaves_of(x['t3'], x['bT']))
            H += ['    · obtain ⟨h1, h2, h3, h4, h5⟩ := s1_%d_%d' % (i, j),
                  '      refine ⟨h1, h2, h3, h4, h5, ?_, ?_⟩']
            sa_lines = lab_part_split('', lambda pk, i=i, j=j: 'sa_%d_%d_%d' % (i, j, pk))
            H += ['      · ' + sa_lines[0]] + ['        ' + l_ for l_ in sa_lines[1:]]
            H += ['      · intro k hk', '        rw [len3_%d_%d] at hk' % (i, j), '        interval_cases k']
            for k in range(n3):
                H += ['        · refine ⟨(sk_%d_%d_%d).1, (sk_%d_%d_%d).2, ?_⟩' % (i, j, k, i, j, k)]
                H += ['          ' + l_ for l_ in lab_part_split('', lambda pk, i=i, j=j, k=k: 'sb_%d_%d_%d_%d' % (i, j, k, pk))]
    H += ['', 'end %s' % MOD, '', '#print axioms %s.hok2' % MOD]
    files[os.path.join(base, 'Hok2.lean')] = H
    for fp in files:
        if os.path.exists(fp):
            raise SystemExit('refusing to overwrite existing %s (KIT RULE 4: fresh module names)' % fp)
    os.makedirs(base, exist_ok=True)
    for fp, L in files.items():
        open(fp, 'w').write('\n'.join(L) + '\n')
    return sorted(files), len(items), len(chunks)

def lean_modules_v7(reps):
    MOD, LD = opt('mod'), opt('leandir')
    IMP = [x for x in opt('imp', '').split(',') if x]
    EXPL = '--explicit-s1' in ARGV

    B1 = 'b1Of' if EXPL else '(%s)' % opt('b1', 'b1Of')
    OUTS = 'outsOf' if EXPL else '(%s)' % opt('outs', 'outsOf')

    LBNS = opt('leafboxes-ns', None)
    if LBNS and not EXPL:
        B1 = 'b1P'
        OUTS = '%s.outsOf' % LBNS

    if opt('exprfile') and not EXPL:
        _ex = json.load(open(opt('exprfile')))
        if 'b1' in _ex:
            B1 = '(%s)' % _ex['b1']
        if 'outs' in _ex:
            OUTS = '(%s)' % _ex['outs']
    TAILOF = '(%s)' % opt('tailof', 'tl')
    FSOF = ('(%s)' % opt('fsof')) if opt('fsof') else None
    if not MOD or not LD:
        raise SystemExit('--mod and --leandir are required for Lean output')
    if not EXPL and [r['leaf'] for r in reps] != list(range(len(reps))):
        raise SystemExit('external --b1 / --outs: the run must cover every stage-1 leaf in order (hok2 is forall i < nL)')
    base = os.path.join(LD, *MOD.split('.'))
    files = {}
    pks = [t['part'] for t in TAILS]
    kind = 'restBoxKillAll_EBGTPS3' if MODE3 else 'restBoxKillAll_EBGPS'
    D = ['import E1D.EBConsV5'] + (['import E1GQ.K7DefsV1'] if K7DEFS else []) + ['import %s' % m for m in IMP] + [''] + HDR

    D += ['set_option maxHeartbeats 0', '']
    D += ['/-! # %s.Data (ebEng1 ebgt_emit_v7 %s): data of E1D.EBC.%s for %s, labels %s, parts %s, kL %d.' % (
        MOD, '--mode3' if MODE3 else '--rootfree', kind, os.path.basename(SIDE), LABELS, pks, KL),
          'Generated; every data def noncomputable (RULE N1). -/', '', 'namespace %s' % MOD, '', OPENS, '']

    if RCPO:
        D.insert(1, 'import E1D.HS1RcpOutV3')
    if EXPL:
        D.append('noncomputable def b1L : List BoxL := [%s]' % ', '.join(box_text(LEAVES[r['leaf']][0]) for r in reps))
        D.append('noncomputable def b1Of (i : Nat) : BoxL := b1L.getD i ([], [])')
        D.append('noncomputable def outsL : List (List (Nat × CTM)) := [%s]' % ',\n  '.join(
            '[' + ', '.join('(%d, (%s, %s))' % (s_, tm_lean_k(v[0], KL), tm_lean_k(v[1], KL)) for s_, v in sorted(LEAVES[r['leaf']][1].items())
                            if not (RCPO and s_ == RCPO[0])) + ']'
            for r in reps))
        if RCPO:
            D.append('noncomputable def outsOf0 (i : Nat) : List (Nat × CTM) := outsL.getD i []')
            D.append('noncomputable def outsOf (i : Nat) : List (Nat × CTM) := E1D.HS1X.outsRcpS1 %d b1Of outsOf0 %d %d zt i' % (KL, RCPO[1], RCPO[0]))
        else:
            D.append('noncomputable def outsOf (i : Nat) : List (Nat × CTM) := outsL.getD i []')
    else:
        if LBNS:
            D.append('noncomputable def b1P (i : Nat) : BoxL := (MinkALeaf.leafBoxes %s.t1 %s.B0).getD i ([], [])' % (LBNS, LBNS))
        if RCPO:
            OUTS = '(E1D.HS1X.outsRcpS1 %d %s %s %d %d zt)' % (KL, B1, OUTS, RCPO[1], RCPO[0])
    D.append('noncomputable def SL : List Nat := [%s]' % ', '.join(str(c) for c in LABELS_SL))
    D.append('noncomputable def partsF (c : Nat) : List Nat := %s' % parts_text())
    if K7DEFS:
        D.append('noncomputable def Wf : Nat → Int := E1GQ.K7.WStar')
    else:
        D.append('noncomputable def Wf : Nat → Int := %s' % fun_text(WMAP, 'Int'))
    D.append('noncomputable def Rf : Nat → Nat := %s' % fun_text(RMAP, 'Nat'))
    if K7DEFS:
        D.append('noncomputable def Cf : Nat → Int := E1GQ.K7.C6')
    else:
        D.append('noncomputable def Cf : Nat → Int := %s' % fun_text(CMAP, 'Int'))

    D.append('noncomputable def gS : List Step3 := %s' % steps_lean(GS))
    sel = lambda nm, dflt: ' else '.join('if pk = %d then %s%d' % (p, nm, p) for p in pks) + ' else %s' % dflt
    for t in TAILS:
        if MODE3:
            D.append('noncomputable def gL%d : List Step3 := %s' % (t['part'], steps_lean(t['gL'])))
            D.append('noncomputable def gB%d : List Step3 := %s' % (t['part'], steps_lean(t['suffix'])))
        else:
            D.append('noncomputable def gR%d : List Step3 := %s' % (t['part'], steps_lean(t['gR'])))
        D.append('noncomputable def fs%d : List (List (List Nat)) := [%s]' % (t['part'], ', '.join(
            '[' + ', '.join('[' + ', '.join(str(int(a)) for a in cl) + ']' for cl in f) + ']' for f in t['fs'])))
    if MODE3:
        D.append('noncomputable def gL (pk : Nat) : List Step3 := %s' % sel('gL', '[]'))
        D.append('noncomputable def gB (pk : Nat) : List Step3 := %s' % sel('gB', '[]'))
    else:
        D.append('noncomputable def gR (pk : Nat) : List Step3 := %s' % sel('gR', '[]'))
    if FSOF:
        D.append('noncomputable def fsE (pk : Nat) : List (List (List Nat)) := %s pk' % FSOF)
        D.append('theorem fsE_lit : ∀ c ∈ SL, ∀ pk ∈ partsF c, fsE pk = %s := by' % sel('fs', '[]'))
        D.append('  decide +kernel')
    else:
        D.append('noncomputable def fsE (pk : Nat) : List (List (List Nat)) := %s' % sel('fs', '[]'))
    D.append('noncomputable def tl (pk : Nat) : List Step3 := %s' % ('gS ++ (gL pk ++ gB pk)' if MODE3 else 'gS ++ gR pk'))
    D.append('noncomputable def t2L : List Tr := [%s]' % ', '.join(tr_text(r['t2']) for r in reps))
    D.append('noncomputable def t2Of (i : Nat) : Tr := t2L.getD i Tr.lf')

    for i_, r_ in enumerate(reps):
        for j_, x_ in enumerate(r_['sleaves']):
            D.append('noncomputable def cs_%d_%d : List (Nat × (Int × Int)) := %s' % (i_, j_, cs_text(x_['cs'])))
    D.append('noncomputable def csL : List (List (List (Nat × (Int × Int)))) := [%s]' % ', '.join(
        '[' + ', '.join('cs_%d_%d' % (i_, j_) for j_ in range(len(r_['sleaves']))) + ']' for i_, r_ in enumerate(reps)))

    _ck = set(k_ for r in reps for x in r['sleaves'] for (k_, v_) in x.get('cs', []))
    _dk = sorted(set(S5SLOTS) | set(SPDSLOTS) | ({12} if ROOTFREE and 12 in _ck else set()) | ({13} if 13 in _ck else set()))
    D.append('noncomputable def csDef : List (Nat × (Int × Int)) := [%s]' % ', '.join('(%d, (1, 0))' % k_ for k_ in _dk))
    D.append('noncomputable def csOf (i j : Nat) : List (Nat × (Int × Int)) := (csL.getD i []).getD j csDef')

    def tml(d_):
        return '[' + ', '.join('(%d, (%s, %s))' % (s_, tm_lean_k(z[0], KL + 1), tm_lean_k(z[1], KL + 1)) for s_, z in sorted(d_.items())) + ']'
    for i_, r_ in enumerate(reps):
        for j_, x_ in enumerate(r_['sleaves']):
            D.append('noncomputable def midS_%d_%d : List (Nat × CTM) := %s' % (i_, j_, tml(x_['mids']['_S'])))
    D.append('noncomputable def midSL : List (List (List (Nat × CTM))) := [%s]' % ', '.join(
        '[' + ', '.join('midS_%d_%d' % (i_, j_) for j_ in range(len(r_['sleaves']))) + ']' for i_, r_ in enumerate(reps)))
    D.append('noncomputable def midS (i j : Nat) : List (Nat × CTM) := (midSL.getD i []).getD j []')
    if MODE3:
        for i_, r_ in enumerate(reps):
            for j_, x_ in enumerate(r_['sleaves']):
                D.append('noncomputable def midL_%d_%d : List (Nat × List (Nat × CTM)) := [%s]' % (
                    i_, j_, ', '.join('(%d, %s)' % (pk, tml(x_['mids']['_L'][pk])) for pk in pks)))
        D.append('noncomputable def midLL : List (List (List (Nat × List (Nat × CTM)))) := [%s]' % ', '.join(
            '[' + ', '.join('midL_%d_%d' % (i_, j_) for j_ in range(len(r_['sleaves']))) + ']' for i_, r_ in enumerate(reps)))
        D.append('noncomputable def midL (i j pk : Nat) : List (Nat × CTM) := (((midLL.getD i []).getD j []).lookup pk).getD []')
        D.append('noncomputable def TnL : List (List Int) := [%s]' % ', '.join('[' + ', '.join(li(x['Tn']) for x in r['sleaves']) + ']' for r in reps))
        D.append('noncomputable def TnOf (i j : Nat) : Int := (TnL.getD i []).getD j 1')
        D.append('noncomputable def bTL : List (List BoxL) := [%s]' % ', '.join(
            '[' + ', '.join(box_text(x['bT']) for x in r['sleaves']) + ']' for r in reps))
        D.append('noncomputable def bTOf (i j : Nat) : BoxL := (bTL.getD i []).getD j ([], [])')
        D.append('noncomputable def t3L : List (List Tr) := [%s]' % ', '.join(
            '[' + ', '.join(tr_text(x['t3']) for x in r['sleaves']) + ']' for r in reps))
        D.append('noncomputable def t3Of (i j : Nat) : Tr := (t3L.getD i []).getD j Tr.lf')
    D.append('')
    D.append('set_option maxHeartbeats 0 in')
    D.append('theorem hchk : ∀ c ∈ SL, ∀ pk ∈ partsF c, E1D.Grade3C.chk3C 11 Rf (%s pk) %d Wf Cf = true := by' % (TAILOF, N0))
    D.append('  decide +kernel')
    lhs = 'gS ++ (gL pk ++ gB pk)' if MODE3 else 'gS ++ gR pk'
    hg = ['set_option maxHeartbeats 0 in',
          'theorem hgT : ∀ c ∈ SL, ∀ pk ∈ partsF c, %s = (E1D.Grade3C.gradeSteps3C 11 Rf (%s pk) %d Wf Cf).1 := by'
          % (lhs, TAILOF, N0), '  intro c hc']
    for c in LABELS_SL:
        hg += ['  rcases List.mem_cons.mp hc with rfl | hc', '  · intro pk hpk']
        for pk in parts_of(c):
            hg += ['    rcases List.mem_cons.mp hpk with rfl | hpk', '    · rfl']
        hg += ['    exact absurd hpk (by simp [partsF])']
    hg += ['  exact absurd hc (by simp)']
    D += hg
    D += ['', 'end %s' % MOD]
    files[os.path.join(base, 'Data.lean')] = D

    items = []
    for i, r in enumerate(reps):
        G1 = '(%s %d)' % (B1, i)
        for j, x in enumerate(r['sleaves']):
            SJ = '((leafBoxes (t2Of %d) %s).getD %d ([], []))' % (i, G1, j)
            ENV = '(isRE (csOf %d %d)) (env2E %d %s (csOf %d %d))' % (i, j, KL, SJ, i, j)
            items.append(['set_option maxHeartbeats 0 in',
                          'theorem sS_%d_%d : E1D.StageGK.stage2AK 2 (hbOf %s) (%s %d) %s %d gS (midS %d %d) = true := by' % (i, j, SJ, OUTS, i, ENV, N0, i, j),
                          '  decide +kernel'])
            for pk in pks:
                if MODE3:
                    items.append(['set_option maxHeartbeats 0 in',
                                  'theorem sL_%d_%d_%d : E1D.StageGK2.stage2A3K 2 (hbOf %s) (%s %d) (midS %d %d) %s' % (i, j, pk, SJ, OUTS, i, i, j, ENV),
                                  '    (%d + gS.length) (gL %d) (midL %d %d %d) = true := by' % (N0, pk, i, j, pk), '  decide +kernel'])
                else:
                    items.append(['set_option maxHeartbeats 0 in',
                                  'theorem sR_%d_%d_%d : E1D.StageG.stage2Bq3 (hbOf %s) (%s %d) (midS %d %d) %s' % (i, j, pk, SJ, OUTS, i, i, j, ENV),
                                  '    (%d + gS.length) (gR %d) (fsE %d) = true := by' % (N0, pk, pk), '  decide +kernel'])
            if MODE3:
                n3 = len(leaves_of(x['t3'], x['bT']))
                for k in range(n3):
                    Tk = '((leafBoxes (t3Of %d %d) (bTOf %d %d)).getD %d ([], []))' % (i, j, i, j, k)
                    items.append(['theorem sk_%d_%d_%d : sameK %d %s %s = true ∧ sameK (%d + 1) %s %s = true := by decide +kernel'
                                  % (i, j, k, KL, G1, Tk, KL, SJ, Tk)])
                    for pk in pks:
                        items.append(['set_option maxHeartbeats 0 in',
                                      'theorem sb_%d_%d_%d_%d : E1D.StageGK2.stage2BqK 2 (hbOf %s) (%s %d) (midS %d %d ++ midL %d %d %d) (isRET (csOf %d %d))'
                                      % (i, j, k, pk, Tk, OUTS, i, i, j, i, j, pk, i, j),
                                      '    (env2ET %d %s (csOf %d %d)) (%d + gS.length + (gL %d).length) (gB %d) (fsE %d) = true := by'
                                      % (KL, Tk, i, j, N0, pk, pk, pk), '  decide +kernel'])
    chunks, cur, ncur = [], [], 0
    for it in items:
        cur.append(it)
        if it[-1] == '  decide +kernel':
            ncur += 1
        if ncur >= CHUNK:
            chunks.append(cur)
            cur, ncur = [], 0
    if cur:
        chunks.append(cur)
    for n, ch in enumerate(chunks):
        C = ['import %s.Data' % MOD, ''] + HDR + ['namespace %s' % MOD, '', OPENS, '']
        for it in ch:
            C += it
        C += ['', 'end %s' % MOD]
        files[os.path.join(base, 'C%d.lean' % n)] = C

    H = ['import %s.C%d' % (MOD, n) for n in range(len(chunks))] + [''] + HDR + ['set_option maxHeartbeats 0', '', 'namespace %s' % MOD, '', OPENS, '']
    nL = len(reps)
    for i, r in enumerate(reps):
        G1 = '(%s %d)' % (B1, i)
        H.append('theorem len2_%d : (leafBoxes (t2Of %d) %s).length = %d := by decide +kernel' % (i, i, G1, len(r['sleaves'])))
        for j, x in enumerate(r['sleaves']):
            SJ = '((leafBoxes (t2Of %d) %s).getD %d ([], []))' % (i, G1, j)
            if MODE3:
                n3 = len(leaves_of(x['t3'], x['bT']))
                H.append('theorem s1_%d_%d : csOK (csOf %d %d) (%s %d) = true ∧ ((csOf %d %d).lookup 12).isNone = true ∧' % (i, j, i, j, OUTS, i, i, j))
                H.append('    (csOf %d %d).all (fun e => decide (e.1 < %d)) = true ∧ sameK %d %s %s = true ∧' % (i, j, N0, KL, G1, SJ))
                H.append('    coverTK %d %s (bTOf %d %d) 0 (TnOf %d %d) = true := by decide +kernel' % (KL, SJ, i, j, i, j))
                H.append('theorem len3_%d_%d : (leafBoxes (t3Of %d %d) (bTOf %d %d)).length = %d := by decide +kernel' % (i, j, i, j, i, j, n3))
            else:
                H.append('theorem s1_%d_%d : csOK (csOf %d %d) (%s %d) = true ∧' % (i, j, i, j, OUTS, i))
                H.append('    (csOf %d %d).all (fun e => decide (e.1 < %d)) = true ∧ sameK %d %s %s = true := by decide +kernel' % (i, j, N0, KL, G1, SJ))
    G1 = '(%s i)' % B1
    SJ = '((leafBoxes (t2Of i) %s).getD j ([], []))' % G1
    TK = '((leafBoxes (t3Of i j) (bTOf i j)).getD k ([], []))'
    ENVG = '(isRE (csOf i j)) (env2E %d %s (csOf i j))' % (KL, SJ)
    if MODE3:
        H += ['', 'theorem hok2 : ∀ i < %d, ∀ j < (leafBoxes (t2Of i) %s).length,' % (nL, G1),
              '    csOK (csOf i j) (%s i) = true ∧ ((csOf i j).lookup 12).isNone = true ∧' % OUTS,
              '    (csOf i j).all (fun e => decide (e.1 < %d)) = true ∧' % N0,
              '    sameK %d %s %s = true ∧' % (KL, G1, SJ),
              '    coverTK %d %s (bTOf i j) 0 (TnOf i j) = true ∧' % (KL, SJ),
              '    E1D.StageGK.stage2AK 2 (hbOf %s) (%s i) %s %d gS (midS i j) = true ∧' % (SJ, OUTS, ENVG, N0),
              '    (∀ c ∈ SL, ∀ pk ∈ partsF c,',
              '      E1D.StageGK2.stage2A3K 2 (hbOf %s) (%s i) (midS i j) %s' % (SJ, OUTS, ENVG),
              '        (%d + gS.length) (gL pk) (midL i j pk) = true) ∧' % N0,
              '    ∀ k < (leafBoxes (t3Of i j) (bTOf i j)).length,',
              '      sameK %d %s %s = true ∧' % (KL, G1, TK),
              '      sameK (%d + 1) %s' % (KL, SJ),
              '        %s = true ∧' % TK,
              '      ∀ c ∈ SL, ∀ pk ∈ partsF c,',
              '      E1D.StageGK2.stage2BqK 2 (hbOf %s) (%s i) (midS i j ++ midL i j pk)' % (TK, OUTS),
              '        (isRET (csOf i j)) (env2ET %d %s (csOf i j))' % (KL, TK),
              '        (%d + gS.length + (gL pk).length) (gB pk) (fsE pk) = true := by' % N0,
              '  intro i hi', '  interval_cases i']
    else:
        H += ['', 'theorem hok2 : ∀ i < %d, ∀ j < (leafBoxes (t2Of i) %s).length,' % (nL, G1),
              '    csOK (csOf i j) (%s i) = true ∧ (csOf i j).all (fun e => decide (e.1 < %d)) = true ∧' % (OUTS, N0),
              '    sameK %d %s %s = true ∧' % (KL, G1, SJ),
              '    E1D.StageGK.stage2AK 2 (hbOf %s) (%s i) %s %d gS (midS i j) = true ∧' % (SJ, OUTS, ENVG, N0),
              '    ∀ c ∈ SL, ∀ k ∈ partsF c,',
              '      E1D.StageG.stage2Bq3 (hbOf %s) (%s i) (midS i j) %s' % (SJ, OUTS, ENVG),
              '        (%d + gS.length) (gR k) (fsE k) = true := by' % N0,
              '  intro i hi', '  interval_cases i']

    def lab_part(indent, thm_of_pk):
        out = ['%sintro c hc' % indent]
        for c in LABELS_SL:
            out += ['%srcases List.mem_cons.mp hc with rfl | hc' % indent, '%s· intro pk hpk' % indent]
            for pk in parts_of(c):
                out += ['%s  rcases List.mem_cons.mp hpk with rfl | hpk' % indent, '%s  · exact %s' % (indent, thm_of_pk(pk))]
            out += ['%s  exact absurd hpk (by simp [partsF])' % indent]
        out += ['%sexact absurd hc (by simp)' % indent]
        return out
    for i, r in enumerate(reps):
        H += ['  · intro j hj', '    rw [len2_%d] at hj' % i, '    interval_cases j']
        for j, x in enumerate(r['sleaves']):
            if MODE3:
                n3 = len(leaves_of(x['t3'], x['bT']))
                H += ['    · obtain ⟨h1, h2, h3, h4, h5⟩ := s1_%d_%d' % (i, j),
                      '      refine ⟨h1, h2, h3, h4, h5, sS_%d_%d, ?_, ?_⟩' % (i, j)]
                ll = lab_part('', lambda pk, i=i, j=j: 'sL_%d_%d_%d' % (i, j, pk))
                H += ['      · ' + ll[0]] + ['        ' + l_ for l_ in ll[1:]]
                H += ['      · intro k hk', '        rw [len3_%d_%d] at hk' % (i, j), '        interval_cases k']
                for k in range(n3):
                    H += ['        · refine ⟨(sk_%d_%d_%d).1, (sk_%d_%d_%d).2, ?_⟩' % (i, j, k, i, j, k)]
                    H += ['          ' + l_ for l_ in lab_part('', lambda pk, i=i, j=j, k=k: 'sb_%d_%d_%d_%d' % (i, j, k, pk))]
            else:
                H += ['    · obtain ⟨h1, h2, h3⟩ := s1_%d_%d' % (i, j),
                      '      refine ⟨h1, h2, h3, sS_%d_%d, ?_⟩' % (i, j)]
                H += ['      ' + l_ for l_ in lab_part('', lambda pk, i=i, j=j: 'sR_%d_%d_%d' % (i, j, pk))]
    H += ['', 'end %s' % MOD, '', '#print axioms %s.hok2' % MOD]
    files[os.path.join(base, 'Hok2.lean')] = H
    for fp in files:
        if os.path.exists(fp):
            raise SystemExit('refusing to overwrite existing %s (KIT RULE 4: fresh module names)' % fp)
    os.makedirs(base, exist_ok=True)
    for fp, L in files.items():
        open(fp, 'w').write('\n'.join(L) + '\n')
    return sorted(files), len(items), len(chunks)

def jsonable(x):
    if isinstance(x, tuple):
        return [jsonable(y) for y in x]
    if isinstance(x, list):
        return [jsonable(y) for y in x]
    if isinstance(x, dict):
        return {str(k): jsonable(v) for k, v in x.items()}
    return x

def probe(spec):
    fs_ = spec.split(':')
    i, s, hs, Tv, hT = fs_[:5]
    f1 = float(fs_[5]) if len(fs_) > 5 else 1.0
    ze = len(fs_) > 6 and fs_[6] == '1'
    tr = len(fs_) > 7 and fs_[7] == '1'
    i = int(i)
    b1 = LEAVES[i][0]
    b2 = (list(b1[0][:KL]) + [int(float(s) * SC)], [int(h_ * f1) for h_ in b1[1][:KL]] + [int(float(hs) * SC)])
    plog = []
    cs, Tn, bT, okqu, notes = prep_sleaf(i, b2, plog)
    b = (list(b2[0]) + [int(float(Tv) * SC)], list(b2[1]) + [int(float(hT) * SC)])
    hb = [getd(b[1], t) for t in range(KX)]
    X = M.Ctx(KX, hb)
    env0 = base_env(i, b, cs)
    if ze:
        for s_ in lits_of(i):
            z_ = env0[s_]
            env0[s_] = tuple((p_[0], p_[1], p_[2], 0) for p_ in z_)
    print('PROBE leaf %d s %s +- %s T %s +- %s stage1-factor %s zero-e %s; notes %s' % (i, s, hs, Tv, hT, f1, ze, notes), flush=True)
    for tl in TAILS:
        env = run_tail(tl['steps'], dict(env0), X)
        fo = [fm_ok(env, f, hb) for f in tl['fs']]
        print(' label %d fs %s' % (tl['label'], fo), flush=True)
        for pi, part in enumerate(tl['regs']):
            row = []
            for nm in ('QZ', 'EB', 'G', 'det5sq', 'Pdensq', 'det5', 'P_den', 'b', 'M0', 'c3n', 'c0n', 'C30n', 'C21n'):
                sl = part.get(nm)
                if sl is None:
                    continue
                z = env.get(sl)
                if z is None:
                    row.append('%s=POISON' % nm)
                    continue
                cz = cnum(z)
                row.append('%s=(%.4g%+.4gi, rel %.3g)' % (nm, cz.real, cz.imag, rel_width(z, hb)))
            print('  part %d: %s' % (pi, '; '.join(row)), flush=True)
        pois = [s_ for (s_, kind, x, vs) in tl['steps'] if env.get(s_) is None]
        if pois:
            print('  poison first %d %s' % (pois[0], [k_ for k_, v_ in tl['names'].items() if v_ == pois[0]]), flush=True)
        amp = []
        inv = {v_: k_ for k_, v_ in tl['names'].items()}
        if tr:
            for (s_, kind, x, vs) in tl['steps']:
                z = env.get(s_)
                if z is None:
                    print('  TR %d %s POISON' % (s_, inv.get(s_, '')), flush=True)
                    continue
                mag = abs(z[0][0]) + abs(z[1][0])
                dev = M.tdev(z[0], hb) + M.tdev(z[1], hb)
                ee = z[0][3] + z[1][3]
                rin = [rel_width(env.get(v), hb) for v in vs if env.get(v) is not None]
                print('  TR %d %s mag2 %.1f dev2 %.1f e2 %.1f rel %.3g rin %.3g ins %s' % (
                    s_, inv.get(s_, ''), math.log2(mag) if mag > 0 else -1, math.log2(dev) if dev > 0 else -1,
                    math.log2(ee) if ee > 0 else -1, rel_width(z, hb), max([r_ for r_ in rin if r_ is not None] or [0.0]),
                    [str(inv.get(v, v)) for v in vs][:8]), flush=True)
        for (s_, kind, x, vs) in tl['steps']:
            z = env.get(s_)
            if z is None:
                continue
            rw = rel_width(z, hb)
            rin = [rel_width(env.get(v), hb) for v in vs if env.get(v) is not None
                   and not str(inv.get(v, '')).startswith(('dl', 'Dmin')) and (abs(env[v][0][0]) + abs(env[v][1][0])) > 0]
            rin = max([r_ for r_ in rin if r_ is not None] or [0.0])
            mag = abs(z[0][0]) + abs(z[1][0])
            nm_ = str(inv.get(s_, ''))
            if mag == 0 or nm_.startswith('dl') or nm_.startswith('Dmin'):
                continue
            if rw > 1e-3 and rw > 30 * max(rin, 1e-12):
                amp.append((rw / max(rin, 1e-12), s_, inv.get(s_), round(rw, 6), round(rin, 9),
                            round(math.log2(mag), 1) if mag > 0 else None, sorted(str(inv.get(v, v)) for v in vs)[:6]))
        amp.sort(key=lambda a_: -a_[0])
        print('  amplification steps (ratio, slot, name, rel out, max rel in, log2 |c| units, inputs): %s' % amp[:14], flush=True)

def tm_lean(t):
    c, l, Q, e = t
    lin = (' else '.join('if t = %d then %s' % (k_, li(l[k_])) for k_ in range(KL)) + ' else 0') if KL else '0'
    qd = [(s_, t_) for s_ in range(KL) for t_ in range(s_, KL)]
    quad = (' else '.join('if s = %d ∧ t = %d then %s' % (s_, t_, li(Q.get((s_, t_), 0))) for (s_, t_) in qd) + ' else 0') if qd else '0'
    return '(⟨%s, fun t => %s, fun s t => %s, %s⟩ : TM)' % (li(c), lin, quad, li(e))

def rf_probe(spec):
    fs_ = spec.split(':')
    i, s, hs = int(fs_[0]), float(fs_[1]), float(fs_[2])
    f1 = float(fs_[3]) if len(fs_) > 3 else 1.0
    b1 = LEAVES[i][0]
    b2 = (list(b1[0][:KL]) + [int(s * SC)], [int(h_ * f1) for h_ in b1[1][:KL]] + [int(hs * SC)])
    plog = []
    cs, notes = prep_sleaf_rf(i, b2, plog)
    env0, X3, hb3 = env3_base(i, b2, cs)
    print('RFPROBE leaf %d s %s +- %s stage1-factor %s; notes %s; cs keys %s' % (i, s, hs, f1, notes, [k_ for k_, v_ in cs][:12]), flush=True)
    for tl in TAILS:
        env = run_tail(tl['steps'], dict(env0), X3)
        fo = [fm_ok(env, f, hb3) for f in tl['fs']]
        inv = {v_: k_ for k_, v_ in tl['names'].items()}
        row = []
        for nm in ('det5', 'P_den', 'idet', 'iPden', 'Zc', 'ac', 'QL', 'DD', 'N2', 'U', 'tA', 'resI', 'aI2', 'b', 'rho', 'alpha'):
            sl = tl['regs'][0].get(nm, tl['names'].get(nm))
            if sl is None:
                continue
            z = env.get(sl)
            if z is None:
                row.append('%s=POISON' % nm)
                continue
            cz = cnum(z)
            row.append('%s=(%.4g%+.4gi, rel %.3g)' % (nm, cz.real, cz.imag, rel_width(z, hb3)))
        print(' label %d part %d fs %s: %s' % (tl['label'], tl['part'], fo, '; '.join(row)), flush=True)

        fsl = []
        for f in tl['fs']:
            for cl in f:
                for a in cl:
                    z = env.get(a // 4)
                    if z is None:
                        fsl.append('%d:%s k%d POISON' % (a // 4, inv.get(a // 4, ''), a % 4))
                        continue
                    cz = cnum(z)
                    fsl.append('%d:%s k%d (%.6g%+.6gi, rel %.3g) %s' % (a // 4, inv.get(a // 4, ''), a % 4, cz.real, cz.imag,
                                                                       rel_width(z, hb3), atom_ok(env, a, hb3)))
        print('  fsE atoms: %s' % ' | '.join(fsl[:12]), flush=True)
        for (s_, kind, x, vs) in tl['steps']:
            if env.get(s_) is None:
                ins = [(str(inv.get(v, v)), None if env.get(v) is None else round(rel_width(env.get(v), hb3), 6)) for v in sorted(vs)][:8]
                print('  first poison %d %s (%s): inputs %s' % (s_, inv.get(s_, ''), kind, ins), flush=True)
                break

def lean_probe(spec):
    out, ns, fam, i, s, hs, tl_ = spec.split(':')
    i = int(i)
    if os.path.exists(out):
        raise SystemExit('refusing to overwrite ' + out)
    b1 = LEAVES[i][0]
    b2 = (list(b1[0][:KL]) + [int(float(s) * SC)], list(b1[1][:KL]) + [int(float(hs) * SC)])
    cs, Tn, bT, okqu, notes = prep_sleaf(i, b2, [])
    picks = []
    for th in tl_.split('+'):
        Tv, hT = th.split('/')
        b = (list(b2[0]) + [int(float(Tv) * SC)], list(b2[1]) + [int(float(hT) * SC)])
        ok, info = eval_leaf(i, b, cs)
        print('leanprobe leaf T %s +- %s: %s %s' % (Tv, hT, ok, [(r['pk'], r['fs']) for r in info['labels']]), flush=True)
        if ok:
            picks.append(b)
    if not picks:
        raise SystemExit('no passing probe leaf')
    tail = opt('tailof') or ('MixEBQ.EBT8.%s.tailOf' % fam)
    fsof = opt('fsof') or ('MixEBQ.EBT8.%s.fsOf' % fam)
    lits = LEAVES[i][1]
    _imps = [x_ for x_ in opt('imp', '').split(',') if x_] or ['MixEBQ.EBT8.%s' % fam]
    L = ['import E1D.EBConsV3'] + ['import %s' % m_ for m_ in _imps] + ['', 'set_option autoImplicit false', 'set_option maxRecDepth 100000',
         'set_option profiler true', 'set_option profiler.threshold 100', '',
         '/-! # %s (ebEng1 ebgt_emit_v3 --leanprobe): kernel-cost probe of E1D.EBC.restBoxKillAll_EBGTP leaf checks; sidecar %s, stage-1 leaf %d,'
         % (ns, os.path.basename(SIDE), i),
         '  s %s +- %s, %d T-leaves, parts %s, family %s. Probe only, not a kill. -/' % (s, hs, len(picks), [t['part'] for t in TAILS], fam), '',
         'namespace %s' % ns, '',
         'open HA1.GK HA1.GK.TM2 L8B.F1.Iv MinkALeaf MinkALeaf.Rcp2 MinkA.CoreK1 MinkA.CoreK1.R5 RCF2.EC E1D.EBC', '',
         'noncomputable def outs : List (Nat × CTM) := [' + ',\n  '.join('(%d, (%s, %s))' % (s_, tm_lean(v[0]), tm_lean(v[1]))
                                                               for s_, v in sorted(lits.items())) + ']',
         'noncomputable def cs : List (Nat × (Int × Int)) := [%s]' % ', '.join('(%d, (%s, %s))' % (s_, li(v[0]), li(v[1])) for s_, v in cs)]
    for n, b in enumerate(picks):
        L.append('noncomputable def lf%d : BoxL := %s' % (n, box_text(b)))
    L.append('')
    for n, b in enumerate(picks):
        for t in TAILS:
            pk = t['part']
            L += ['set_option maxHeartbeats 0 in',
                  'theorem st_%d_%d : stage2PK %d (%d + 2) (hbOf lf%d) outs (isRET cs) (env2ET %d lf%d cs) %d (%s %d) (%s %d) 0 = true := by'
                  % (n, pk, KL, KL, n, KL, n, N0, tail, pk, fsof, pk), '  decide +kernel']
        pk = TAILS[0]['part']
        L += ['set_option maxHeartbeats 0 in',
              'theorem stG_%d_%d : stage2PK %d (%d + 2) (hbOf lf%d) outs (isRET cs) (env2ET %d lf%d cs) %d' % (n, pk, KL, KL, n, KL, n, N0),
              '    (E1D.Grade3C.gradeSteps3C 11 (fun _ => 0) (%s %d) %d (fun _ => 0) (fun _ => 0)).1 (%s %d) 0 = true := by' % (tail, pk, N0, fsof, pk),
              '  decide +kernel']
    L += ['', 'end %s' % ns, '', '#print axioms %s.st_0_%d' % (ns, TAILS[0]['part'])]
    os.makedirs(os.path.dirname(out), exist_ok=True)
    open(out, 'w').write('\n'.join(L) + '\n')
    print('wrote', out, 'leaves', len(picks), 'theorems', len(picks) * (len(TAILS) + 1), flush=True)

def _leaf_w(i):
    return run_stage1_leaf(i, None)

def main():
    if opt('leanprobe'):
        lean_probe(opt('leanprobe'))
        return
    if opt('probe'):
        for spec in opt('probe').split(','):
            probe(spec)
        return
    if opt('rfprobe'):
        for spec in opt('rfprobe').split(','):
            rf_probe(spec)
        return
    idx = ONLY if ONLY else list(range(len(LEAVES)))
    print('ebgt_emit_v2: kL %d, stage-1 leaves %d (running %d), labels %s, n0 %d, tail steps %s, graded %s, s5slots %s, DMS %d DMT %d MAXL %d, '
          'procs %d, patched %s' % (KL, len(LEAVES), len(idx), LABELS, N0, [len(t['steps']) for t in TAILS], GRADED, S5SLOTS, DMS, DMT, MAXL,
                                   PROCS, [t['patched'] is not None for t in TAILS]), flush=True)
    print('ebgt_emit_v4: SPLIT %s, parts %s, prefix / suffix steps %s, mids %s' % (
        SPLIT, [t['part'] for t in TAILS], [(len(t['prefix']), len(t['suffix'])) for t in TAILS][:2], [len(t['mids']) for t in TAILS][:2]),
        flush=True)
    if MODE3 or ROOTFREE:
        print('ebgt_emit_v7: %s, gS %d steps (n1 %d), midS %d slots, per part %s' % (
            'EBGTPS3' if MODE3 else 'EBGPS (root-free, Tm slot %s, --tm=%s)' % (TMSLOT_RF, TMOPT), len(GS), TAILS[0]['n1'], len(MIDS_ALL),
            [(t['part'], len(t['gL']), len(t['suffix']), len(t['midL'])) if MODE3 else (t['part'], len(t['gR'])) for t in TAILS][:4]),
            flush=True)
    pool = Pool(PROCS) if PROCS > 1 else None
    reps = []

    FAILFAST = not opt('mod') and not REPORT and '--no-failfast' not in ARGV
    ffat = None
    LEAFPAR = '--leafpar' in ARGV and pool is not None
    if LEAFPAR:
        print('v7k3: --leafpar: %d stage-1 leaves over %d workers (ordered imap, serial T-eval per worker)' % (len(idx), PROCS),
              flush=True)
    it_ = pool.imap(_leaf_w, idx) if LEAFPAR else (run_stage1_leaf(i_, pool) for i_ in idx)
    for i, r in zip(idx, it_):
        reps.append(r)
        print('stage-1 leaf %d: s-leaves %d, T-leaves %d, open %d, %.1f s (eval cpu %.0f s); Tmax %s; S5 %s' % (
            i, r['nS'], r['nT'], r['open'], r['sec'], sum(x.get('cpu_eval_s', 0) for x in r['sleaves']),
            [round(x.get('Tn', 0) / SC, 4) for x in r['sleaves']][:6], [x.get('notes', {}).get('S5') for x in r['sleaves']][:3]), flush=True)
        for x in r['sleaves']:
            for o in x.get('opens', [])[:4]:
                if 's' in o and 'T' in o:
                    print('   open s %s T %s %s' % (o['s'], o['T'], o['labels']), flush=True)
                else:
                    print('   open s-leaf s %s +- %s: %s' % (getd(x['b2'][0], KL) / SC, getd(x['b2'][1], KL) / SC,
                                                         {k_: v_ for k_, v_ in o.items() if k_ != 'labels'}), flush=True)
        if FAILFAST and r['open']:
            ffat = i
            print('FAILFAST: stage-1 leaf %d has %d open T-leaves: the split fails, stop (numeric-only run; --no-failfast for full counts)'
                  % (i, r['open']), flush=True)
            break
    if pool:
        pool.close()
    tot = {'stage1': len(reps), 'sleaves': sum(r['nS'] for r in reps), 'tleaves': sum(r['nT'] for r in reps),
           'open': sum(r['open'] for r in reps), 'checks_lean': sum(r['nT'] for r in reps) * len(LABELS)}
    if ffat is not None:
        tot['failfast'] = ffat
    print('TOTAL %s' % json.dumps(tot), flush=True)
    if REPORT:
        slim = []
        for r in reps:
            rr = dict(r)
            rr['t2'] = tr_text(r['t2'])
            rr['sleaves'] = [{k_: (tr_text(v) if k_ == 't3' else v) for k_, v in x.items()} for x in r['sleaves']]
            slim.append(rr)
        json.dump(jsonable({'args': ARGV[1:], 'kL': KL, 'labels': LABELS, 'meta': META, 'total': tot, 'leaves': slim}), open(REPORT, 'w'))
        print('wrote', REPORT, flush=True)
    if opt('mod'):
        if tot['open'] and '--force' not in ARGV:
            print('open leaves: no Lean output (use --force)', flush=True)
            sys.exit(2)
        if MODE3 or ROOTFREE:
            fl, nit, nch = lean_modules_v7(reps)
        else:
            fl, nit, nch = lean_modules_split(reps) if SPLIT else lean_modules(reps)
        print('wrote Lean modules: %d files, %d theorems, %d chunks: %s' % (len(fl), nit, nch, fl[:3]), flush=True)

if __name__ == '__main__':
    main()
