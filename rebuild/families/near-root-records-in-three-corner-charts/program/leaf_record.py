"""leaf_record.py CHART DATA SEEDS OUT RADII DEGREE PROCESSES C0 C1 C2 H0 H1 H2: the 104 records of one leaf and the record of its u, as JSON

RADII = JSON {"u": radius of the u record, "corner": {class: seven radii}} out of data/leaves.tsv; everything else is computed here."""
import json, math, multiprocessing as mp, os, sys
from fractions import Fraction as Fr
import numpy as np
sys.set_int_max_str_digits(0)
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import tubes as G
import encoder as FE
RB, B = G.RB, G.B
import polynomials_fast as FAST
FAST.install(B, RB)
import exclusion_items as KS

chart, data, seeds, out, radii, d, NPROC = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4], json.loads(sys.argv[5]), int(sys.argv[6]), int(sys.argv[7])
cq, hq = [Fr(x) for x in sys.argv[8:11]], [Fr(x) for x in sys.argv[11:14]]
dY, N, SC = d // 2, 12, 60                                  # degree of the inverse, points on each circle, integers in units of 2^-60
MENU = os.environ['KILLMENU'].split(',')
KIDX = dict(L=0, X=1, B=2)
c_int, h_int = [int(q * (1 << SC)) for q in cq], [int(q * (1 << SC)) for q in hq]
c, h = [float(q) for q in cq], [float(q) for q in hq]
pc = [np.array(complex(v)) for v in c]
ly = B.Lay(3, d, SC, 184)
ps = RB.pins(ly, c_int, h_int)
Z = G.torus(3, N)
tup = lambda prog: [tuple(x) for x in prog]
read = lambda k: json.load(open(os.path.join(data, 'kind_%s_%s.json' % (chart, k))))


def kind(k):
    J = read(k)
    if k == 'U':
        return dict(K=RB.make_kind(ly, 1, tup(J['FP']), list(J['FO']), [], [], [('fv', 0)], [0], [0]))
    K = RB.make_kind(ly, J['m'], tup(J['FP']), list(J['FO']), tup(J['KP']), list(J['KO']), tup(J['YP']), list(J['YO']), list(J['nzI']))
    return dict(K=K, xd=J.get('xd') or [], menu=[(m, KS.parse(J['kill_menu'][m])) for m in MENU if m in J['kill_menu']])


KIND = {k: kind(k) for k in 'LXBU'}
FS = {k: G.FSys(KIND[k]['K'], SC) for k in KIND}
S = json.load(open(seeds))


def packed(t):
    """a record with its polynomials packed into single integers, written in hexadecimal"""
    r = FE.enc_tube(ly, t)
    pair = lambda p: ['%x' % p[0], '%x' % p[1]]
    return dict(kind=r['kind'], cen=[pair(p) for p in r['cen']], rad=[str(x) for x in r['rad']], Y=[[pair(p) for p in row] for row in r['Y']], atoms=r['atoms'],
                keys=[pair(k) + [str(k[2]), str(k[3])] for k in r['keys']])


def follow(fs, z0):
    """the solution on the torus of 12 x 12 x 12 complex points about the box, as polynomials of degree d"""
    z, _ = G.newton(fs, [np.array(v) for v in z0], pc, iters=8)
    zt, _, _ = G.track(fs, [complex(v) for v in z], c, h, Z)
    cos = [G.fft_coeffs(v, 3, N, d)[0] for v in zt]
    return [G.model_pair(ly, co, 52) for co in cos], cos


def inverse(fs, cos):
    """the inverse of the linear part, as polynomials of degree dY with 32 bits, and its values on the torus"""
    cv = [G.peval(co, Z) for co in cos]
    Yv = np.linalg.inv(fs.Jm(cv, G.base_arrays(c, h, Z, 1.0)))
    return [[G.model_pair(ly, G.fft_coeffs(Yv[:, i, j], 3, N, dY)[0], 32) for j in range(fs.m)] for i in range(fs.m)], Yv, cv


def urecord():
    fs, K = FS['U'], KIND['U']['K']
    cen, cos = follow(fs, [complex(*S['U2'])])
    Y = inverse(fs, cos)[0]
    rad = [int(radii['u'])]
    keys, g = RB.tubeOuts(ly, K['YP'], K['YO'], cen, rad, ps, [])
    t = dict(kind=10, cen=cen, rad=rad, Y=Y, seed=[], atoms=[], keys=keys)
    if not (g and RB.tubeB(ly, K, ps, t)):
        sys.exit('the record of u fails its test')
    return t


def record(a):
    s, cU = a
    k, fs = s['fam'], FS[s['fam']]
    K = KIND[k]['K']
    cen, cos = follow(fs, [complex(x, y) for x, y in s['z']])
    cen[0] = cU
    Y, Yv, cv = inverse(fs, cos)
    YF = np.einsum('sij,sj->si', Yv, fs.Fm(cv, G.base_arrays(c, h, Z, 1.0)))
    first = [max(1 << (SC - 50), int(8.0 * float(v) * (1 << SC)) + 1) for v in np.max(np.abs(YF), axis=0)]
    ok, rad, _, why, _ = G.radii_loop(ly, K, cen, Y, ps, first)
    if not ok or not RB.nzB(ly, cen, rad, K['nzI']):
        return dict(fail='class %d: %s' % (s['cls'], why))
    outs, g = RB.tubeOuts(ly, K['KP'], K['KO'], cen, rad, ps, [])
    atoms = None
    for _, item in KIND[k]['menu'] if g else ():
        atoms, _ = KS.instantiate(ly, outs, item)
        if atoms is not None:
            break
    if atoms is None and str(s['cls']) in radii['corner']:  # a class of the corner: no test of the menu closes it; its radii are wider
        rad, atoms = [int(x) for x in radii['corner'][str(s['cls'])]], []
        good, _, guards = G.check(ly, K, cen, rad, Y, ps)
        if not good or guards or not RB.nzB(ly, cen, rad, K['nzI']):
            return dict(fail='class %d fails with its wider radii' % s['cls'])
    elif atoms is None:
        return dict(fail='class %d: no test closes it' % s['cls'])
    keys, g = RB.tubeOuts(ly, K['YP'], K['YO'], cen, rad, ps, [])
    if not g:
        return dict(fail='class %d: keys' % s['cls'])
    t = dict(kind=KIDX[k], cen=cen, rad=rad, Y=Y, seed=[], atoms=atoms, keys=keys)
    return dict(fam=k, cls=s['cls'], corner=not atoms, keys=keys, enc=packed(t))


def separated(a, b):
    """the key that tells two records apart: (key, sign key or None)"""
    same, ki, kj = a['fam'] == b['fam'], a['keys'], b['keys']
    nk = min(len(ki), len(kj))
    da, db = KIND[a['fam']]['xd'], KIND[b['fam']]['xd']
    for k in (list(range(5, 10)) + list(range(5)) + list(range(13, nk))) if same else \
            (list(range(5)) + [k for k in range(13, nk) if k - 13 < len(da) and k - 13 < len(db) and da[k - 13] == db[k - 13]]):
        if k < nk and B.loGt(ly, B.sub(ki[k], kj[k]), 0):
            return k, None
    if same and nk >= 13:
        for kp in (11, 12, 10):
            if B.loGt(ly, B.sub(ki[kp], kj[kp]), 0):
                for kn in (10, 11, 12):
                    if kn != kp and B.loGt(ly, B.sub(ki[kn], B.neg(kj[kn])), 0):
                        return kp, kn
    sys.exit('classes %d and %d are not told apart' % (a['cls'], b['cls']))


U = urecord()
jobs = [(s, U['cen'][0]) for k in 'LXB' for s in S['seeds'] if s['fam'] == k]
with mp.get_context('fork').Pool(NPROC) as pool:
    recs = pool.map(record, jobs, chunksize=1)
bad = [r['fail'] for r in recs if 'fail' in r]
if bad:
    sys.exit('; '.join(bad))
recs = [r for r in recs if not r['corner']] + [r for r in recs if r['corner']]
pairs = []
for i in range(len(recs)):
    for j in range(i + 1, len(recs)):
        pairs.append((i, j) + separated(recs[i], recs[j]))
json.dump(dict(cs=c_int, hs=h_int, u=packed(U), tubes=[r['enc'] for r in recs], corner=[r['cls'] for r in recs if r['corner']], pairs=pairs),
          open(out, 'w'))
