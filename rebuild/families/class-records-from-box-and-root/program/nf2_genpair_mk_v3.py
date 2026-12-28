"""the certificates of two pairs of solutions that come close to each other: one larger tube around each pair"""
import sys
import os
import json
import time
import math
import multiprocessing as mp
from fractions import Fraction as Fr
import numpy as np
sys.set_int_max_str_digits(0)
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import linear as LA
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ptm_gen_mm_v2 as G
import fastenc_v1 as FE
RB, B = G.RB, G.B
import ptmc1_rb_v2 as RB2
if os.environ.get('FASTMIRROR', '1') == '1':
    import ptmc1_fast_v1 as FAST
    FAST.install(B, RB)
if os.environ.get('EXACT_CHECKS'):
    import ptmc1_cfast_v3 as CF
    CF.install(B, RB, RB2)
SC = 60
ROUND_TRIPS = [2]
FAMIDX = {"L": 0, "X": 1, "B": 2, "VL": 3, "VB": 4, "LAM": 5, "VDB": 6, "VDL": 7, "VBD": 6, "VLD": 7,
          "NAs": 8, "NBs": 9}
FAMNZ = {"L": [0, 1, 2, 3], "X": [0, 1, 2, 3], "B": [0, 1, 2, 3], "VL": [0, 1, 2, 3], "VB": [0, 1, 2, 3], "LAM": [0, 1, 3, 4],
         "VDB": [0, 1, 2, 3], "VDL": [0, 1, 2, 3], "VLD": [0, 1, 2, 3], "VBD": [0, 1, 2, 3], "NAs": [0, 1], "NBs": [0, 1]}
KILLMENU = os.environ.get("KILLMENU", "T3re,T2,S,T3ab").split(",")


def fam_of(name):
    return name


class _KI(dict):
    def __missing__(self, name):
        return FAMIDX[fam_of(name)]


KIDX = _KI()
UIDX = 10
NZI = {}


def tup(prog):
    return [tuple(x) for x in prog]


A = sys.argv
ujson, seedp = A[1], A[2]
NB = int(A[3])
cq = [Fr(x) for x in A[4:4 + NB]]
hq = [Fr(x) for x in A[4 + NB:4 + 2 * NB]]
A = A[:3] + [None] * 6 + A[4 + 2 * NB:]
d, dY, N, NPROC, outp = int(A[9]), int(A[10]), int(A[11]), int(A[12]), A[13]
kspecs = [x.split(':') for x in A[14:]]
c_int = [int(q * (1 << SC)) for q in cq]
h_int = [int(q * (1 << SC)) for q in hq]
ly = B.Lay(NB, d, SC, 184)
UJ = json.load(open(ujson))
KU = RB.make_kind(ly, 1, tup(UJ['FP']), list(UJ['FO']), [], [], [('fv', 0)], [0], [0])
KINDS = []
for name, fam, kj in kspecs:
    J = json.load(open(kj))
    nz = list(J['nzI']) if J.get('nzI') else FAMNZ.get(fam_of(name), [0, 1])
    K = RB.make_kind(ly, J['m'], tup(J['FP']), list(J['FO']), tup(J['KP']), list(J['KO']), tup(J['YP']), list(J['YO']), nz)
    KINDS.append(dict(name=name, fam=fam, json=kj, K=K, kill=J.get("kill_test"), nko=len(J["KO"]), xd=J.get("xd") or [],
                      common=list(J.get("common", [0, 1, 2, 3, 4])), canon=list(J.get("canon", []))))
fsU = G.FSys(KU, SC)
FS = [G.FSys(k['K'], SC) for k in KINDS]
ps = RB.pins(ly, c_int, h_int)
c = [float(q) for q in cq]
h = [float(q) for q in hq]
pc = [np.array(complex(v)) for v in c]
Z = G.torus(NB, N)
S = json.load(open(seedp))


def fit_models(zarr, deg, keep):
    cos = [G.fft_coeffs(v, NB, N, deg) for v in zarr]
    return [G.model_pair(ly, co, keep) for co, _ in cos], [co for co, _ in cos], [t for _, t in cos]


def Yfit(fs, cos):
    cv = [G.peval(co, Z) for co in cos]
    Yv = LA.inv(fs.Jm(cv, G.base_arrays(c, h, Z, 1.0)))
    m = fs.m
    return [[G.model_pair(ly, G.fft_coeffs(Yv[:, i, j], NB, N, dY)[0], 32) for j in range(m)] for i in range(m)]


def lo_bound(y):
    r0, i0 = abs(B.dig0(ly, y[0])), abs(B.dig0(ly, y[1]))
    R = B.nsub(B.l1N(ly, y[0]) + B.l1N(ly, y[1]), r0 + i0) + y[3]
    l = math.isqrt(r0 * r0 + i0 * i0) - R
    while l > 0 and not B.loOk(ly, y, l):
        l -= 1
    return l


def atoms_for(kd, cenD, rad):
    K = kd['K']
    outs, g = RB.tubeOuts(ly, K['KP'], K['KO'], cenD, rad, ps, [])
    if not g:
        return None, 'kill guards'
    atoms = []
    l = lo_bound(outs[1])
    if l <= 0:
        return None, 'kill: |out1| not bounded below'
    a = ('lt', ('out', 0), ('out', 1), 9, l)
    if not RB.kaB(ly, outs, a):
        return None, 'kill: hiV(out0) %.3e >= 9 l %.3e' % (B.hiV(ly, outs[0]) / ly.ONE, 9 * l / ly.ONE)
    atoms.append(a)
    note = 'margin %.3e' % (B.hiV(ly, outs[0]) / (9.0 * l))
    for k in range(2, kd['nko']):
        lk = lo_bound(outs[k])
        if lk < 1:
            return None, 'kill: ge (out %d) has no l >= 1' % k
        ak = ('ge', ('out', k), lk)
        if not RB.kaB(ly, outs, ak):
            return None, 'kill: ge (out %d) fails' % k
        atoms.append(ak)
    return atoms, note


import killspec_v1 as KS
for kd in KINDS:
    JJ = json.load(open(kd['json']))
    menu = JJ.get('kill_menu') or {}
    kd['menu'] = [(nm, KS.parse(menu[nm])) for nm in KILLMENU if nm in menu]


def atoms_for(kd, cenD, rad):
    K = kd['K']
    outs, g = RB.tubeOuts(ly, K['KP'], K['KO'], cenD, rad, ps, [])
    if not g:
        return None, 'kill guards'
    tried = []
    for nm, tmpl in kd['menu']:
        atoms, note = KS.instantiate(ly, outs, tmpl)
        if atoms is not None:
            return atoms, '%s %s' % (nm, note)
        tried.append('%s: %s' % (nm, note))
    return None, 'menu failed: ' + ' | '.join(tried)


def utube(ri):
    U2 = complex(*S['roots'][str(ri)]['U2'])
    z, err = G.newton(fsU, [np.array(U2)], pc, iters=8)
    zt, okt, terr = G.track(fsU, [complex(z[0])], c, h, Z)
    cenD, cos, tails = fit_models(zt, d, 52)
    YD = Yfit(fsU, cos)
    ok, rad, its, why, hist = G.radii_loop(ly, KU, cenD, YD, ps, [1 << (SC - 40)])
    return dict(root=ri, ok=ok, track_ok=okt, cen=cenD, rad=rad, Y=YD, tails=tails, its=its, why=str(why))


def ctube(args):
    ki, s, cU = args
    kd, fs = KINDS[ki], FS[ki]
    K = kd['K']
    t1 = time.time()
    z0 = [np.array(complex(a, b)) for a, b in s['z']]
    z, perr = G.newton(fs, z0, pc, iters=8)
    zt, okt, terr = G.track(fs, [complex(v) for v in z], c, h, Z)
    cenD, cos, tails = fit_models(zt, d, 52)
    cenD[0] = cU
    YD = Yfit(fs, cos)
    ok, rad, its, why, hist = G.radii_loop(ly, K, cenD, YD, ps, [1 << (SC - 40)] * K['m'])
    rec = dict(kind=kd['name'], ki=ki, root=s['root'], cls=s['cls'], ok=ok, track_ok=okt, its=its, why=str(why), tails=tails,
               rad=rad)
    if ok:
        rec['nz'] = RB.nzB(ly, cenD, rad, K['nzI'])
        atoms, note = atoms_for(kd, cenD, rad)
        rec['atoms'], rec['kill_note'] = atoms, note
        keys, g = RB.tubeOuts(ly, K['YP'], K['YO'], cenD, rad, ps, [])
        rec['keys'] = keys if g else None
        if rec['nz'] and atoms is not None and rec['keys'] is not None:
            t = dict(kind=KIDX[kd['name']], cen=cenD, rad=rad, Y=YD, seed=[], atoms=atoms, keys=keys)
            rec['tubeB'] = bool(RB.tubeB(ly, K, ps, t))
            if rec['tubeB']:
                r = FE.enc_tube(ly, t)
                if ROUND_TRIPS[0] > 0:
                    ROUND_TRIPS[0] -= 1
                    dt = RB2.dec_tube(ly, r)
                    assert dt['cen'] == cenD and dt['Y'] == YD and [k[:2] for k in dt['keys']] == [k[:2] for k in keys], 'rt'
                rec['enc'] = r
    rec['secs'] = time.time() - t1
    return rec


FULLCHECK = os.environ.get('FULLCHECK', '0') == '1'


def Yfit2(fs, cos):
    cv = [G.peval(co, Z) for co in cos]
    Yv = LA.inv(fs.Jm(cv, G.base_arrays(c, h, Z, 1.0)))
    m = fs.m
    YD = [[G.model_pair(ly, G.fft_coeffs(Yv[:, i, j], NB, N, dY)[0], 32) for j in range(m)] for i in range(m)]
    return YD, Yv, cv


def rad_guess(fs, Yv, cv):
    Fm = fs.Fm(cv, G.base_arrays(c, h, Z, 1.0))
    YF = np.einsum('sij,sj->si', Yv, Fm)
    mx = np.max(np.abs(YF), axis=0)
    return [max(1 << (SC - 50), int(8.0 * float(v) * (1 << SC)) + 1) for v in mx]


FACTPROBE = os.environ.get('FACTPROBE', '') == '1'


def fact_nb(y):
    lo = lo_bound(y)
    return (max(lo, 0) / ly.ONE, B.hiV(ly, y) / ly.ONE)


def fact_probe(kd, cenD, rad, keys):
    K = kd['K']
    outs, g = RB.tubeOuts(ly, K['KP'], K['KO'], cenD, rad, ps, [])
    if not g:
        return dict(err='kill guards')
    Fq = {nm: fact_nb(outs[k]) for nm, k in (('Num', 2), ('L0nV', 3), ('L0d', 4), ('t6', 9), ('kq2', 10))}
    Fq['nu'] = fact_nb(keys[2])
    sysn = 'W' if 'LAMW' in os.path.basename(kd['json']) else 'C'
    tq = (1.0, 1.0) if sysn == 'W' else ((c[0] - h[0]) ** 4, (c[0] + h[0]) ** 4)
    l3 = Fq['Num'][1] ** 2 * Fq['L0d'][1] ** 2 * Fq['nu'][1] ** 3
    r3 = 81.0 * tq[0] ** 3 * Fq['L0nV'][0] ** 2
    l2 = tq[1] ** 3 * Fq['L0nV'][1] ** 2 * Fq['kq2'][1]
    r2 = Fq['Num'][0] ** 2 * Fq['L0d'][0] ** 2 * Fq['nu'][0] ** 3 * Fq['t6'][0]
    return dict(sys=sysn, F=Fq, tq=tq, T3ab2fn=bool(l3 < r3), KillK2fn=bool(l2 < r2),
                ratio_T3ab2fn=(l3 / r3 if r3 > 0 else float('inf')), ratio_KillK2fn=(l2 / r2 if r2 > 0 else float('inf')))


def ctube(args):
    ki, s, cU = args
    kd, fs = KINDS[ki], FS[ki]
    K = kd['K']
    t1 = time.time()
    z0 = [np.array(complex(a, b)) for a, b in s['z']]
    z, perr = G.newton(fs, z0, pc, iters=8)
    zt, okt, terr = G.track(fs, [complex(v) for v in z], c, h, Z)
    cenD, cos, tails = fit_models(zt, d, 52)
    cenD[0] = cU
    YD, Yv, cv = Yfit2(fs, cos)
    r0 = rad_guess(fs, Yv, cv)
    ok, rad, its, why, hist = G.radii_loop(ly, K, cenD, YD, ps, r0)
    rec = dict(kind=kd['name'], ki=ki, root=s['root'], cls=s['cls'], ok=ok, track_ok=okt, its=its, why=str(why), tails=tails,
               rad=rad)
    if ok:
        rec['nz'] = RB.nzB(ly, cenD, rad, K['nzI'])
        atoms, note = atoms_for(kd, cenD, rad)
        rec['atoms'], rec['kill_note'] = atoms, note
        keys, g = RB.tubeOuts(ly, K['YP'], K['YO'], cenD, rad, ps, [])
        rec['keys'] = keys if g else None
        if FACTPROBE and kd['name'] == 'LAM' and g:
            try:
                rec['fact'] = fact_probe(kd, cenD, rad, keys)
            except Exception as e:
                rec['fact'] = dict(err=repr(e)[:200])
        if rec['nz'] and atoms is not None and rec['keys'] is not None:
            t = dict(kind=KIDX[kd['name']], cen=cenD, rad=rad, Y=YD, seed=[], atoms=atoms, keys=keys)
            rec['tubeB'] = bool(RB.tubeB(ly, K, ps, t)) if FULLCHECK else True
            if rec['tubeB']:
                r = FE.enc_tube(ly, t)
                if ROUND_TRIPS[0] > 0:
                    ROUND_TRIPS[0] -= 1
                    dt = RB2.dec_tube(ly, r)
                    assert dt['cen'] == cenD and dt['Y'] == YD and [k[:2] for k in dt['keys']] == [k[:2] for k in keys], 'rt'
                rec['enc'] = r
        elif rec['nz'] and atoms is None and rec['keys'] is not None:
            t = dict(kind=KIDX[kd['name']], cen=cenD, rad=rad, Y=YD, seed=[], atoms=[], keys=keys)
            rec['enc_kf'] = FE.enc_tube(ly, t)
    rec['secs'] = time.time() - t1
    return rec


t0 = time.time()
PJ = json.load(open(os.environ['PAIRKIND']))
K2 = RB.make_kind(ly, PJ['m'], tup(PJ['FP']), list(PJ['FO']), [], [], [], [], [])
fs2 = G.FSys(K2, SC)
PROOT = int(os.environ.get('PAIRROOT', '2'))
PKIDX = int(os.environ.get('PAIRKIDX', '11'))
PAIRS = [p.split('-') for p in os.environ['PAIRS'].split(',') if p.strip()]
kdL = [k for k in KINDS if k['name'] == 'L'][0]
KL = kdL['K']
LAB = {s['fam'] + str(int(s['cls'])): s for s in S['seeds'] if int(s['root']) == PROOT}
MARG = ly.ONE >> 30


def build_prog(nodes):
    out = []
    for k, nd in enumerate(nodes):
        if nd[0] in ('add', 'sub', 'mul'):
            out.append((nd[0], k - nd[1], k - nd[2]))
        elif nd[0] == 'neg':
            out.append((nd[0], k - nd[1]))
        else:
            out.append(tuple(nd))
    return out


HP = build_prog([('fv', i) for i in range(12)] + [
    ('cst', ly.ONE >> 1, 0),
    ('mul', 1, 12),
    ('mul', 5, 13), ('add', 4, 14),
    ('mul', 7, 13), ('add', 6, 16),
    ('mul', 9, 13), ('add', 8, 18),
    ('mul', 11, 13), ('add', 10, 20),
    ('mul', 13, 13), ('add', 22, 0)])
PV = int(os.environ.get('PAIRVAR', '2'))
OT = [j for j in range(2, 7) if j != PV]
_pos = {PV: 13, OT[0]: 15, OT[1]: 17, OT[2]: 19, OT[3]: 21}
HO = [2, 3] + [_pos[j] for j in range(2, 7)] + [23, 5, 7, 9, 11]
_KL = json.load(open(os.environ['PAIRKPL']))
assert _KL['var'] == PV
KPL, KOL = [tuple(x) for x in _KL['KP']], list(_KL['KO'])
MPK = [('fv', 0), ('fv', 1), ('cst', 1 << 59, 0), ('mul', 2, 1), ('fv', 2), ('fv', 3), ('fv', 4), ('fv', 5), ('mul', 1, 5), ('add', 3, 1), ('fv', 6), ('fv', 7), ('mul', 1, 9), ('add', 3, 1),
       ('fv', 8), ('fv', 9), ('mul', 1, 13), ('add', 3, 1), ('fv', 10), ('fv', 11), ('mul', 1, 17), ('add', 3, 1), ('mul', 19, 19), ('add', 1, 23)]


def cov_ok(s, C):
    if any(c[0] == 0 and c[1] == 0 and s <= c[2] for c in C):
        return True

    def cov(d, x, y, h):
        ax, ay = max(0, abs(x) - h), max(0, abs(y) - h)
        if s * s < ax * ax + ay * ay or any((abs(x - c[0]) + h) ** 2 + (abs(y - c[1]) + h) ** 2 <= c[2] ** 2 for c in C):
            return True
        if d == 0:
            return False
        q = (h + 1) // 2
        return cov(d - 1, x - q, y - q, q) and cov(d - 1, x - q, y + q, q) and cov(d - 1, x + q, y - q, q) and cov(d - 1, x + q, y + q, q)
    return cov(7, 0, 0, s)


COVDEP, COVMAX = int(os.environ.get('COVDEP', '5')), int(os.environ.get('COVMAX', '60'))


def member_kill(cen, rad):
    a, g1 = RB.tubeOuts(ly, KPL, KOL, cen, rad, ps, [])
    m, g2 = RB.tubeOuts(ly, MPK, [3, 23], cen, rad, ps, [])
    Dh = B.hiV(ly, m[1])
    s = math.isqrt(Dh) + 1
    if not (g1 and g2 and m[1][2] < ly.HALF):
        return None, 'guards'
    an = [(B.norm(ly, a[2 * k]), B.norm(ly, a[2 * k + 1])) for k in range(9)]
    if not all(p[1] and q[1] for p, q in an):
        return None, 'guards'
    cells, names, last = [], {}, ['']

    def disc(cx, cy, rho):
        x, gx = B.norm(ly, B.adde(B.add(m[0], B.cst(cx << 30, cy << 30)), rho << 30))
        if not gx:
            return None
        outs = []
        for p, q in an:
            t, q3 = B.mul(ly, q[0], x)
            r, q4 = B.norm(ly, B.add(p[0], t))
            if not (q3 and q4):
                return None
            outs.append(r)
        tried = []
        for nm, tmpl in kdL['menu']:
            at, nt = KS.instantiate(ly, outs, tmpl)
            if at is not None and all(RB.kaB(ly, outs, z) for z in at):
                names[nm] = names.get(nm, 0) + 1
                return at
            tried.append('%s: %s' % (nm, nt))
        last[0] = ' | '.join(tried)
        return None

    def go(x, y, h, d):
        ax, ay = max(0, abs(x) - h), max(0, abs(y) - h)
        if s * s < ax * ax + ay * ay:
            return True
        rho = math.isqrt(2 * h * h) + 1
        at = disc(x, y, rho)
        if at is not None:
            cells.append([x, y, rho, at])
            return True
        if d >= COVDEP or len(cells) > COVMAX:
            return False
        q = (h + 1) // 2
        return go(x - q, y - q, q, d + 1) and go(x - q, y + q, q, d + 1) and go(x + q, y - q, q, d + 1) and go(x + q, y + q, q, d + 1)
    at = disc(0, 0, s)
    if at is not None:
        cells.append([0, 0, s, at])
    elif not go(0, 0, s, 0):
        return None, 'fails (%d discs so far): %s' % (len(cells), last[0])
    if not cov_ok(s, cells):
        return None, 'cover check fails'
    return cells, '%d discs %s' % (len(cells), ' '.join('%s %d' % z for z in sorted(names.items())))


def kbox(k):
    r0, i0 = B.dig0(ly, k[0]), B.dig0(ly, k[1])
    r = B.l1N(ly, k[0]) + B.l1N(ly, k[1]) + k[3] - abs(r0) - abs(i0)
    return k[2] < ly.HALF, r0 - r, r0 + r, i0 - r, i0 + r


def hulls_sep(K1, K2):
    for k in list(range(10)) + [13, 14, 15, 16]:
        if k < len(K1) and k < len(K2):
            a, b = kbox(K1[k]), kbox(K2[k])
            if a[0] and b[0] and (a[2] < b[1] or b[2] < a[1] or a[4] < b[3] or b[4] < a[3]):
                return k
    dj = lambda a, b: a[2] < b[1] or b[2] < a[1] or a[4] < b[3] or b[4] < a[3]
    o = [k for k in (10, 11, 12) if kbox(K1[k])[0] and kbox(K2[k])[0] and dj(kbox(K1[k]), kbox(K2[k]))]
    n = [k for k in (10, 11, 12) if kbox(K1[k])[0] and kbox(K2[k])[0] and dj(kbox(K1[k]), (True,) + tuple(-v for v in (kbox(K2[k])[2], kbox(K2[k])[1], kbox(K2[k])[4], kbox(K2[k])[3])))]
    return 's%d/%d' % (o[0], n[0]) if o and n else None

U0 = utube(PROOT)
cU = U0['cen'][0]
print('u-tube root %d ok %s r %.2e its %d' % (PROOT, U0['ok'], U0['rad'][0] / ly.ONE, U0['its']), flush=True)


HKEYS = []


def pair_record(A_, B_):
    sa, sb = LAB[A_], LAB[B_]
    assert sa['fam'] == 'L' and sb['fam'] == 'L', (A_, B_, sa['fam'], sb['fam'])
    za = np.array([complex(a, b) for a, b in sa['z']])
    zb = np.array([complex(a, b) for a, b in sb['z']])
    s = (za + zb) / 2
    dz = za - zb
    E = dz / dz[PV]
    x0 = [-za[PV] * zb[PV], za[PV] + zb[PV], s[0], s[1]]
    for j in OT:
        x0 += [s[j] - s[PV] * E[j], E[j]]
    rec = dict(pair=[A_, B_], root=PROOT, member_d=float(np.max(np.abs(dz))), x0=[[v.real, v.imag] for v in x0])
    z, perr = G.newton(fs2, [np.array(complex(v)) for v in x0], pc, iters=12)
    zt, okt, terr = G.track(fs2, [complex(v) for v in z], c, h, Z)
    cenD, cos, tails = fit_models(zt, d, 52)
    cenD[2] = cU
    YD, Yv, cv = Yfit2(fs2, cos)
    r0 = rad_guess(fs2, Yv, cv)
    ok, rad, its, why, hist = G.radii_loop(ly, K2, cenD, YD, ps, r0)
    rec.update(track_ok=bool(okt), defl_ok=bool(ok), its=its, why=str(why), tails=tails, rad=[x / ly.ONE for x in rad])
    if not ok:
        return rec, None, None
    t2 = dict(kind=PKIDX, cen=cenD, rad=rad, Y=YD, seed=[], atoms=[], keys=[])
    rec['defl_tubeB'] = bool(RB.tubeB(ly, K2, ps, t2))
    enc2 = FE.enc_tube(ly, t2)
    zq = {PV: zt[1] / 2}
    zq.update({OT[i]: zt[4 + 2 * i] + zt[5 + 2 * i] * zt[1] / 2 for i in range(4)})
    zth = [zt[2], zt[3]] + [zq[j] for j in range(2, 7)]
    cenH, cosH, tailsH = fit_models(zth, d, 52)
    cenH[0] = cU
    cenH[1] = cenD[3]
    outs, g = RB.tubeOuts(ly, HP, HO, cenD, rad, ps, [])
    cenHe, gH = B.mkAll(ly, cenH)
    errs = [B.hiV(ly, B.sub(outs[j], cenHe[j])) for j in range(7)]
    Dhi = B.hiV(ly, outs[7])
    sqD = math.isqrt(Dhi * ly.ONE) + 1
    sqL = math.isqrt(Dhi) + 1
    z1hi = [B.hiV(ly, outs[8 + i]) for i in range(4)]
    S30 = 1 << 30
    EJ = [0, 0, 0, 0, 0, 0, 0]
    EJ[PV] = ly.ONE
    for i in range(4):
        EJ[OT[i]] = z1hi[i]
    radH = [errs[0] + MARG, errs[1] + MARG] + [errs[j] + -((-EJ[j] * sqL) // S30) + MARG for j in range(2, 7)]
    lean_contain = [bool(errs[j] * S30 + EJ[j] * sqL <= radH[j] * S30) for j in range(7)]
    nzH = bool(RB.nzB(ly, cenH, radH, KL['nzI']))
    atomsM, noteH = member_kill(cenD, rad)
    keysH, gk = RB.tubeOuts(ly, KL['YP'], KL['YO'], cenH, radH, ps, [])
    negC = [bool(B.loOk(ly, cenHe[k], radH[k] + 1)) for k in (4, 5, 6)]
    tH = dict(kind=KIDX['L'], cen=cenH, rad=radH, Y=[], seed=[], atoms=[], keys=keysH if gk else [])
    encH = FE.enc_tube(ly, tH)
    HKEYS.append(keysH if gk else None)
    atomsH = atomsM
    rec['mem_cells'] = atomsM
    rec.update(hull_ok=bool(g and gH and gk and nzH and atomsH is not None and any(negC) and all(lean_contain)), hull_guards=bool(g and gH),
               hull_keys_ok=bool(gk), hull_nz=nzH, hull_kill=noteH, hull_negC=negC, sqrtD=sqD / ly.ONE,
               hull_rad=[x / ly.ONE for x in radH], hull_err=[x / ly.ONE for x in errs], hull_z1hi=[x / ly.ONE for x in z1hi],
               hull_tails=tailsH, lean_contain=lean_contain, hull_Dh=Dhi, hull_sqL=sqL,
               hull_rad_int=[str(x) for x in radH], hull_A_int=[str(x) for x in errs], hull_E_int=[str(x) for x in EJ])
    return rec, enc2, encH


recs = []
SEP = None
for A_, B_ in PAIRS:
    r, e2, eH = pair_record(A_, B_)
    r['secs'] = time.time() - t0
    recs.append((r, e2, eH))
    print('PAIR %s-%s root %d: defl ok %s tubeB %s its %s rmax %.2e | hull ok %s kill %s nz %s negC %s sqrtD %.3e hull rad %s (%.0fs)' % (
        A_, B_, PROOT, r.get('defl_ok'), r.get('defl_tubeB'), r.get('its'), max(r.get('rad') or [0]), r.get('hull_ok'),
        r.get('hull_kill'), r.get('hull_nz'), r.get('hull_negC'), r.get('sqrtD', 0), ['%.2e' % x for x in r.get('hull_rad', [])],
        r['secs']), flush=True)
if len(HKEYS) == 2 and all(HKEYS):
    SEP = hulls_sep(HKEYS[0], HKEYS[1])
print('SEPARATION of the two hulls: key %s' % SEP, flush=True)
R0 = max([U0['rad'][0], ly.ONE >> 27] + [int(round(r['rad'][2] * ly.ONE)) + 1 for r, e2, eH in recs if r.get('defl_ok')] +
         [int(round(r['hull_rad'][0] * ly.ONE)) + 1 for r, e2, eH in recs if r.get('hull_rad')])
keysU, gU = RB.tubeOuts(ly, KU['YP'], KU['YO'], U0['cen'], [R0], ps, [])
tU = dict(kind=UIDX, cen=U0['cen'], rad=[R0], Y=U0['Y'], seed=[], atoms=[], keys=keysU)
okU = bool(gU and RB.tubeB(ly, KU, ps, tU))
encU = FE.enc_tube(ly, tU)
print('u-tube root %d final radius %.2e tubeB %s' % (PROOT, R0 / ly.ONE, okU), flush=True)


def jenc(r):
    hx = lambda p: [hex(p[0]), hex(p[1])]
    return dict(kind=r['kind'], cen=[hx(p) for p in r['cen']], rad=[str(x) for x in r['rad']], Y=[[hx(p) for p in row] for row in r['Y']],
                seed=[], atoms=r['atoms'], keys=[[hex(k[0]), hex(k[1]), str(k[2]), str(k[3])] for k in r['keys']])


def sha16(p):
    import hashlib
    return hashlib.sha256(open(p, 'rb').read()).hexdigest()[:16]


summ = dict(box=dict(c=[str(q) for q in cq], h=[str(q) for q in hq]), lay=dict(n=NB, d=d, SC=SC, s=184), dY=dY, N=N, root=PROOT,
            u_ok=okU, npairs=len(recs), defl_ok=[r.get('defl_ok') for r, e2, eH in recs],
            defl_tubeB=[r.get('defl_tubeB') for r, e2, eH in recs], hull_ok=[r.get('hull_ok') for r, e2, eH in recs], sep_key=SEP, pair_var=PV,
            secs=time.time() - t0)
print('SUMMARY', json.dumps(summ), flush=True)
out = dict(record_kind='LP1 pair record, member kill cover, ring variable %s' % {2: 'xt', 4: 'c12t'}[PV], summary=summ,
           layout='LAY_n%dd%ds184' % (NB, d), box=dict(cs=c_int, hs=h_int), seeds=seedp,
           kinds=dict(pair=dict(json=os.environ['PAIRKIND'], sha16=sha16(os.environ['PAIRKIND']), index=PKIDX, name=PJ.get('kind')),
                      base=dict(json=kdL['json'], sha16=sha16(kdL['json']), index=KIDX['L'], name='L'),
                      u=dict(json=ujson, sha16=sha16(ujson), index=UIDX)),
           hull_rule='cen_j = fit of z_j_0 + z_j_1 r1/2 (u2t = u-tube centre, ring variable = r1/2); rad_j = hiV(s_j encl - cen_j) + hiV(z_j_1) '
                     'sqrt(hiV(r1^2/4 + r0)) + 2^-40 (z_2_1 = 1, z_0_1 = z_1_1 = 0); base-kind atoms / nzI / keys on (cen, rad); '
                     'negC = |cen_k| > rad_k for c12t / c13t / c23t',
           utube=jenc(encU),
           pairs=[dict(info=r, deflated=(jenc(e2) if e2 else None), hull=(jenc(eH) if eH else None)) for r, e2, eH in recs])
json.dump(out, open(outp, 'w'))
print('WROTE', outp, flush=True)
