import gzip
import json
import os
import re
import sys
import time
from fractions import Fraction as Fr
S = os.environ['LEAF_TREE']
sys.set_int_max_str_digits(0)
for _p in (S + '/d3lean/ptm', S + '/d3mult/n3k', S + '/d3lean/d3bulk/kq', os.path.dirname(os.path.abspath(__file__))):
    if _p not in sys.path:
        sys.path.insert(0, _p)
import ptm_ref_v1 as R
import ptm_kill_v1 as KL
import ptm_diff_v1 as DF
import n3k_replay_mirror_v1 as NM
import n3b_prog_v1 as NP
LY = R.Lay(3, 6, 60, 184)
EO_MAX = 260
UPROG_LEAN = S + '/d3mult/n3k/D3PTMN3KUProg_v1.lean'

def lean_up(path=UPROG_LEAN):
    t = open(path).read()
    body = re.search('def UP : List Node := \\[(.*?)\\]\\n', t, re.S).group(1)
    nodes = []
    for m in re.finditer('\\.(fv|pv|mul|add|sub|cst|smul|neg) ([^,]*?)(?=, \\.|$)', body):
        op, args = (m.group(1), m.group(2))
        if op == 'cst':
            a = re.findall('nat_lit (\\d+)', args)
            assert len(a) == 2 and 'negSucc' not in args, args
            nodes.append(('cst', int(a[0]), int(a[1])))
        else:
            nodes.append(tuple([op] + [int(v) for v in args.split()]))
    uo = [int(v) for v in re.search('def UO : List ℕ := \\[(.*?)\\]', t).group(1).split(',')]
    return (nodes, uo)
_UP = {}

def root_prog():
    if not _UP:
        UP, UO = lean_up()
        Jp, ents = DF.diffp(LY.ONE, 2, UP)
        _UP.update(UP=UP, UO=UO, Jp=Jp, Jo=DF.jac_out(ents, UO, 2))
    return _UP
_SINGLE = {}

def single(eoR, eoC):
    key = (tuple(eoR), tuple(eoC))
    if key not in _SINGLE:
        rexp, cexp = ([e - 60 for e in eoR], [e - 60 for e in eoC])
        Fp, Fo = NP.single_prog(rexp, cexp)
        assert all((NP.k2(e) == 1 << e + 60 for e in rexp + cexp))
        Jp, Jo = NP.single_jac(rexp, cexp)
        _SINGLE[key] = (Fp, Fo, Jp, Jo)
    return _SINGLE[key]

def pair_of(c):
    return (LY.pack(dict(zip(LY.K, c['re']))), LY.pack(dict(zip(LY.K, c['im']))))

def box_ints(box):
    fr = {k: Fr(v) for k, v in box.items()}
    ok = fr['A0'] == fr['Ac'] - fr['rA'] and fr['A1'] == fr['Ac'] + fr['rA'] and (fr['Tau0'] == fr['Tauc'] - fr['rTau']) and (fr['Tau1'] == fr['Tauc'] + fr['rTau']) and (fr['rs'] > 0) and (fr['rA'] > 0) and (fr['rTau'] > 0)
    out = []
    for k in ('sc', 'rs', 'Ac', 'rA', 'Tauc', 'rTau'):
        v = fr[k] * LY.ONE
        ok = ok and v.denominator == 1
        out.append(int(v))
    return (ok, out)

def nz_ok(cen, rad, j):
    m, okm = R.cm_mk(LY, *cen[j])
    return okm and KL.lo_ok(LY, R.cm_adde(m, rad[j]), 1)

def disc_of(cen, rad, j):
    m, _ = R.cm_mk(LY, *cen[j])
    r0, i0 = (KL.dig0(LY, m[0]), KL.dig0(LY, m[1]))
    return (r0, i0, max(KL.l1n(LY, m[0]) + KL.l1n(LY, m[1]) - (abs(r0) + abs(i0)), 0) + rad[j])

def disc_sep(di, dk, a, b):
    dr = di[0] * 2 ** a - dk[0] * 2 ** b
    dm = di[1] * 2 ** a - dk[1] * 2 ** b
    T = di[2] * 2 ** a + dk[2] * 2 ** b
    return T * T < dr * dr + dm * dm

def diff_sep(ci, ri, ck, rk, a, b):
    mi, oki = R.cm_mk(LY, *ci)
    mk, okk = R.cm_mk(LY, *ck)
    x = R.cm_sub(R.cm_smul(2 ** a, R.cm_adde(mi, ri)), R.cm_smul(2 ** b, R.cm_adde(mk, rk)))
    return oki and okk and KL.lo_ok(LY, x, 1)

def pair_ok(Ci, Ck, w):
    if not 0 <= w < 10:
        return False
    j = w % 5
    a = max(Ci['eoC'][j] - Ck['eoC'][j], 0)
    b = max(Ck['eoC'][j] - Ci['eoC'][j], 0)
    if w < 5:
        return disc_sep(Ci['disc'][j], Ck['disc'][j], a, b)
    return diff_sep(Ci['cen'][j], Ci['rad'][j], Ck['cen'][j], Ck['rad'][j], a, b)

def first_witness(Ci, Ck):
    for w in range(10):
        if pair_ok(Ci, Ck, w):
            return w
    return -1

def root_ok(rt, pins):
    U = root_prog()
    cenU = [pair_of(c) for c in rt['cen']]
    YU = [[pair_of(c) for c in row] for row in rt['Y']]
    radU = list(rt['rad'])
    okT, _, _ = NM.tube_check(LY, U['UP'], U['UO'], U['Jp'], U['Jo'], cenU, radU, YU, pins)
    oknz = len(cenU) == 2 and nz_ok(cenU, radU, 0) and nz_ok(cenU, radU, 1)
    return (okT and oknz, dict(tube=okT, nz=oknz, cenU=cenU, radU=radU))

def class_pins(pins, cenU, radU):
    return pins + [R.cm_adde(R.cm_mk(LY, *cenU[j])[0], radU[j]) for j in range(2)]

def class_ok(cl, pinsC):
    eoR, eoC = ([e + 60 for e in cl['rexp']], [e + 60 for e in cl['cexp']])
    cen = [pair_of(c) for c in cl['cen']]
    Y = [[pair_of(c) for c in row] for row in cl['Y']]
    rad = list(cl['rad'])
    okE = len(eoR) == 5 and len(eoC) == 5 and all((0 <= e <= EO_MAX for e in eoR + eoC))
    info = dict(c=cl['c'], eoR=eoR, eoC=eoC, cen=cen, rad=rad)
    if not okE:
        return (False, dict(info, exp=False))
    Fp, Fo, Jp, Jo = single(eoR, eoC)
    okT, _, _ = NM.tube_check(LY, Fp, Fo, Jp, Jo, cen, rad, Y, pinsC)
    oknz = len(cen) == 5 and nz_ok(cen, rad, 0) and nz_ok(cen, rad, 1)
    info['disc'] = [disc_of(cen, rad, j) for j in range(5)] if len(cen) == 5 and len(rad) == 5 else None
    return (okE and okT and oknz, dict(info, exp=okE, tube=okT, nz=oknz))

def rec_ok(rec, witness=None, log=print):
    t0 = time.time()
    okB, ints = box_ints(rec['box'])
    pins = NM.n3pins(LY, *ints, 0, 0)
    okR, rinfo = root_ok(rec['root_tube'], pins)
    tR = time.time() - t0
    pinsC = class_pins(pins, rinfo['cenU'], rinfo['radU'])
    C, bad = ([], [])
    for cl in rec['classes']:
        ok, info = class_ok(cl, pinsC)
        C.append(info)
        if not ok:
            bad.append((cl['c'], {k: info.get(k) for k in ('exp', 'tube', 'nz')}))
    tC = time.time() - t0 - tR
    n = len(C)
    npairs = n * (n - 1) // 2
    wit = []
    okP = all((c.get('disc') is not None for c in C))
    p = 0
    if okP:
        for i in range(n):
            for k in range(i + 1, n):
                if witness is None:
                    w = first_witness(C[i], C[k])
                else:
                    w = witness[p] if p < len(witness) else -1
                    if not pair_ok(C[i], C[k], w):
                        w = -1
                wit.append(w)
                p += 1
        okP = -1 not in wit and (witness is None or len(witness) == npairs)
    tD = time.time() - t0 - tR - tC
    ok = okB and okR and (not bad) and okP
    log('box %s | root %s (tube %s, nz %s) %.2f s | classes %d, failing %s, %.2f s (%.3f s each) | pairs %d, unresolved %d, disc %d, diff %d, %.2f s | recOK %s' % (okB, okR, rinfo['tube'], rinfo['nz'], tR, n, bad, tC, tC / max(n, 1), npairs, wit.count(-1), sum((1 for w in wit if 0 <= w < 5)), sum((1 for w in wit if w >= 5)), tD, ok))
    return (ok, dict(box=okB, root=okR, bad=bad, wit=wit, C=C, pins=pins, rinfo=rinfo, ints=ints, t=dict(root=tR, classes=tC, pairs=tD)))

def load(rec_path, disj_path=None):
    rec = json.load(gzip.open(rec_path, 'rt')) if rec_path.endswith('.gz') else json.load(open(rec_path))
    dj = json.load(open(disj_path)) if disj_path else None
    if dj is not None:
        assert dj['tag'] == rec['tag'] and dj['root'] == rec['root'], 'DISJ file of another record'
        assert dj['classes'] == [c['c'] for c in rec['classes']], 'DISJ class order differs from the record'
    return (rec, dj)

def selftest(rec, dj):
    import copy
    ok, D = rec_ok(rec, dj['witness'] if dj else None)
    assert ok, 'record must pass'
    own = rec_ok(rec, None, log=lambda *a: None)[1]['wit']
    print('own first codes == b1b2 codes:', own == dj['witness'] if dj else None)
    muts = []
    m = copy.deepcopy(rec)
    m['classes'][0]['cen'][2]['re'][0] += 1 << 40
    muts.append(('class 0 centre digit + 2^40', m))
    m = copy.deepcopy(rec)
    m['classes'][1]['rexp'][0] = 201
    muts.append(('class 1 rexp 201', m))
    m = copy.deepcopy(rec)
    m['root_tube']['rad'][0] //= 4
    muts.append(('root radius / 4', m))
    m = copy.deepcopy(rec)
    m['box']['rs'] = str(Fr(m['box']['rs']) * 2)
    muts.append(('box rs doubled', m))
    m = copy.deepcopy(rec)
    m['classes'][3] = copy.deepcopy(m['classes'][2])
    m['classes'][3]['c'] = rec['classes'][3]['c']
    muts.append(('class 3 = copy of class 2', m))
    for name, mrec in muts:
        okm = rec_ok(mrec, None, log=lambda *a: None)[0]
        print('mutation %-28s recOK %s' % (name, okm))
        assert not okm, name
    if dj:
        C = D['C']
        codes = [w for w in range(10) if pair_ok(C[0], C[1], w)]
        print('pair (0, 1): passing codes', codes)
        bad_codes = [w for w in [-1, 10] + list(range(10)) if w not in codes][:3]
        for w in bad_codes:
            w2 = list(dj['witness'])
            w2[0] = w
            okw = rec_ok(rec, w2, log=lambda *a: None)[0]
            print('mutation %-28s recOK %s' % ('witness 0 = %d' % w, okw))
            assert not okw
    return True
