#!/usr/bin/env python3
import gzip, json, math, os, sys, time
KP_ = os.environ.get('PAIR_TABLES', '')
if 'PBTAB' not in os.environ and os.path.exists(KP_ + '/pair/PB.tsv'):
    os.environ['PBTAB'] = KP_ + '/pair/PB.tsv'
    os.environ['PBINFO'] = KP_ + '/pair/PBINFO.json.gz'

def pbinfo(nm, _c={}):
    p = os.environ.get('PBINFO', '')
    if p.endswith('.gz'):
        if '' not in _c:
            _c[''] = json.load(gzip.open(p, 'rt'))
        return _c[''].get(nm)
    return json.load(open('%s/%s.json' % (p, nm))) if os.path.exists('%s/%s.json' % (p, nm)) else None
import npk_mr_v3 as MR
import ptmc1_rb_v2 as RB2
L = MR.L
B, RB, FE = (L.B, L.RB, L.FE)
SC = 60
ONE = 1 << SC
t0 = time.time()
print('library', os.path.dirname(MR.__file__), flush=True)
KROOT = sys.argv[3] if len(sys.argv) > 3 else None
iv = lambda x: int(x, 16) if isinstance(x, str) and x[:2] in ('0x', '0X') else int(x)

def stop(msg):
    print('PREP_NO', os.path.basename(FOLDER), msg)
    sys.exit(3)
FOLDER, OUT = (sys.argv[1].rstrip('/'), sys.argv[2])
tag = os.path.basename(FOLDER)
ix = json.load(open('%s/mr_%s.json' % (FOLDER, tag)))
rd = lambda f: json.load(open(os.path.join(FOLDER, os.path.basename(f))))
VCR = os.environ.get('VCREC')
OBLM = os.environ.get('OBL', 'auto')
OBLMIN = int(os.environ.get('OBLMIN', '300'))

def tstat(T):
    if T is None or T[0] == 'leaf':
        return (set(), 1)
    if T[0] in ('open', 'pair'):
        return ({T[1]} if T[0] == 'pair' else set(), 0)
    (a_, x_), (b_, y_) = (tstat(T[2]), tstat(T[3]))
    return (a_ | b_, x_ + y_)
OPEN_ = ix.get('open', [])
TRS = ix['trees']
if os.environ.get('SUB'):
    from fractions import Fraction as Fr_
    b_ = rd(ix['parent']['file'])['box']
    q_ = [int(Fr_(x) * ONE) for x in os.environ['SUB'].split()]
    lo_, hi_ = ([int(c) - int(h) for c, h in zip(b_['cs'], b_['hs'])], [int(c) + int(h) for c, h in zip(b_['cs'], b_['hs'])])
    sl_, sh_ = ([c - h for c, h in zip(q_[:3], q_[3:])], [c + h for c, h in zip(q_[:3], q_[3:])])

    def prune(T, lo, hi):
        if any((max(x, y) >= min(z, w) for x, y, z, w in zip(lo, sl_, hi, sh_))):
            return 0
        if T is None or T[0] != 'split':
            return T
        ax = T[1]
        m = (lo[ax] + hi[ax]) // 2
        h1 = list(hi)
        h1[ax] = m
        l2 = list(lo)
        l2[ax] = m
        l, r = (prune(T[2], lo, h1), prune(T[3], l2, hi))
        return r if l == 0 else l if r == 0 else ['split', ax, l, r]

    def opens(T):
        return set() if T is None or T[0] == 'leaf' else {T[1]} if T[0] == 'open' else set() if T[0] == 'pair' else opens(T[2]) | opens(T[3])
    TRS = {s_: prune(T_, lo_, hi_) for s_, T_ in ix['trees'].items()}
    mi_ = set().union(*[opens(T_) for T_ in TRS.values()])
    nm_ = {s_: tstat(T_)[0] for s_, T_ in TRS.items()}
    OPEN_ = [o_ for i_, o_ in enumerate(OPEN_) if i_ in mi_ or (o_.get('classes') and set.intersection(*[nm_.get(c_, set()) for c_ in o_['classes']]))]
    ix['open'] = OPEN_
TST = {s_: tstat(T_) for s_, T_ in TRS.items()}
PARTN = {}
NUM_ = lambda c: int(''.join((q for q in str(c) if q.isdigit())) or -1)
TABP = set()
if os.environ.get('PBTAB') and os.path.exists(os.environ['PBTAB']):
    for l_ in open(os.environ['PBTAB']):
        p_ = l_.split('\t')
        if len(p_) > 5 and p_[1] == ix['lab'] and (p_[2] == str(ix['root'])) and ('_x' not in p_[0]):
            TABP.add(frozenset((NUM_(p_[3]), NUM_(p_[4]))))
if os.path.exists(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'pair_curves.tsv')):
    for l_ in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'pair_curves.tsv')):
        p_ = l_.rstrip('\n').split('\t')
        if len(p_) > 4 and p_[0] == ix['lab'] and (p_[1] == str(ix['root'])):
            TABP.add(frozenset((NUM_(p_[3]), NUM_(p_[4]))))
for s_ in TST:
    if s_[0] == 'W':
        continue
    q_ = [t_ for t_ in TST if t_ != s_ and t_[0] == s_[0] and TST[t_][0] & TST[s_][0]] if TST[s_][0] else []
    if not q_:
        for o_ in ix.get('open', []):
            c_ = o_.get('classes') or []
            if s_ in c_ and len(c_) == 2:
                q_ += [t_ for t_ in c_ if t_ != s_ and t_ in TST]
    if not q_:
        q_ = [t_ for o_ in ix.get('open', []) if s_ in (o_.get('classes') or []) for t_ in o_['classes'] if t_ != s_ and t_[0] == s_[0] and (t_ in TST) and (frozenset((NUM_(s_), NUM_(t_))) in TABP)]
    if len(set(q_)) > 1:
        q_ = [t_ for t_ in q_ if frozenset((NUM_(s_), NUM_(t_))) in TABP]
    if len(set(q_)) == 1:
        PARTN[s_] = q_[0]
    elif len(set(q_)) > 1:
        print('TWO_PARTNERS', s_, sorted(set(q_)), '(the start box has to be cut, env SUB, until every class has one partner in every part)')
OPN2 = {c_ for o_ in ix.get('open', []) for c_ in o_.get('classes') or []}
OBLC = {s_ for s_, t_ in PARTN.items() if PARTN.get(t_) == s_ and s_[0] == 'L' and (OBLM != '0') and (not VCR) and (OBLM == 'all' or max(TST[s_][1], TST[t_][1]) > OBLMIN or {s_, t_} <= OPN2)}
RAW = {}
if OBLC:
    print('OBLIQUE', sorted(OBLC), 'tubes in their trees', {s_: TST[s_][1] for s_ in sorted(OBLC)}, flush=True)
opn_ = {c_ for o_ in ix.get('open', []) for c_ in o_.get('classes') or ['?']}
if not ix.get('complete') and os.environ.get('PREP_OPEN') != '1' and (not VCR) and (not (opn_ and opn_ <= OBLC)):
    stop('open classes: ' + str([o.get('classes') for o in ix.get('open', [])])[:300])
lay = ix['layout']
deg = int(lay.split('n3d')[1].split('s')[0])
L.ly = B.Lay(3, deg, SC, 184)
ly = L.ly
D = 2 * deg + 1
kept = RB2.kept_of(ly)
ly6 = None
if VCR:
    vj = json.load(gzip.open(VCR, 'rt') if VCR.endswith('.gz') else open(VCR))
    if vj['layout'] != lay and lay.startswith('LAY_n3d6') and vj['layout'].startswith('LAY_n3d8'):
        ly6, kept6 = (ly, kept)
        lay = vj['layout']
        deg = 8
        L.ly = B.Lay(3, deg, SC, 184)
        ly = L.ly
        D = 2 * deg + 1
        kept = RB2.kept_of(ly)
par = rd(ix['parent']['file'])
cs, hs = ([int(x) for x in par['box']['cs']], [int(x) for x in par['box']['hs']])
R = list(par['roots'].values())[0]
KN = {'L': 0, 'X': 1, 'B': 2, 'W': 3, 'V': 5}
kindfile = {k['name']: k['json'] for k in ix.get('kinds') or par['kinds']}

def kj(name):
    p = kindfile[name]
    return json.load(open(p))
KJ = {n: kj(n) for n in ('L', 'X', 'B')}
XD = {KN[n]: KJ[n].get('xd') or [] for n in KJ}
XD[5] = []
UJ = kj('LP1U') if 'LP1U' in kindfile else json.load(open(par['urow_json']))
from fractions import Fraction as Fr
cs0, hs0 = (cs, hs)
SUBB = os.environ.get('SUB')
if SUBB:
    q = [Fr(x) * ONE for x in SUBB.split()]
    assert len(q) == 6 and all((x.denominator == 1 for x in q)), 'SUB'
    cs, hs = ([int(x) for x in q[:3]], [int(x) for x in q[3:]])
    if any((c - h < c0 - h0 or c + h > c0 + h0 for c, h, c0, h0 in zip(cs, hs, cs0, hs0))):
        stop('SUB is not inside the start box')
    f2 = lambda x: str(x).replace('/', 'o')
    fr = [Fr(x) for x in SUBB.split()]
    tag = 'b_' + '_'.join((f2(x) for x in fr)) + '_r%s' % ix['root']
dc = lambda p: (RB2.dec_comp(ly, kept, iv(p[0])), RB2.dec_comp(ly, kept, iv(p[1])))
UR = R['utube']
cenU = [dc(p) for p in UR['cen']]
YU = [[dc(p) for p in row] for row in UR['Y']]
seedU = [dc(p) for p in UR.get('seed', [])]
rU0 = iv(UR['rad'][0])
mkk = lambda J: RB.make_kind(ly, int(J['m']), L.tup(J['FP']), list(J['FO']), L.tup(J['KP']), list(J['KO']), L.tup(J['YP']), list(J['YO']), list(J.get('nzI') or []))
KK = {}

def affine(x, A, B2):
    dg = FE.digits_of(ly, x)
    a = [(Fr(B2[0][i]) - A[0][i]) / A[1][i] for i in range(3)]
    b = [Fr(B2[1][i], A[1][i]) for i in range(3)]
    P = {(j % D, j // D % D, j // (D * D)): Fr(v) for j, v in dg.items()}
    for i in range(3):
        if a[i] == 0 and b[i] == 1:
            continue
        Q = {}
        for k, v in P.items():
            for p in range(k[i] + 1):
                kk = list(k)
                kk[i] = p
                kk = tuple(kk)
                Q[kk] = Q.get(kk, 0) + v * math.comb(k[i], p) * a[i] ** (k[i] - p) * b[i] ** p
        P = Q
    out = 0
    for k, v in P.items():
        r = round(v)
        if r:
            out += r << ly.s * (k[0] + D * k[1] + D * D * k[2])
    return out

def rebox(kn, rec, A, B2, soft=False):
    if kn not in KK:
        KK[kn] = mkk(kj(kn) if kn != 'U' else UJ)
    K = KK[kn]
    af = lambda p: (affine(p[0], A, B2), affine(p[1], A, B2))
    cen = [af(dc(p)) for p in rec['cen']]
    Y = [[af(dc(p)) for p in row] for row in rec['Y']]
    seed = [af(dc(p)) for p in rec.get('seed') or []]
    pp = RB.pins(ly, *B2)
    tua = lambda a: tuple((tua(x) for x in a)) if isinstance(a, (list, tuple)) else a
    at = [tua(a) for a in rec.get('atoms') or []]
    for up in (64, 16, 4, 1) if soft else (0, -(1 << 12), -(1 << 20), -(1 << 30)):
        rad = [iv(x) // up + 1 for x in rec['rad']] if up > 0 else [iv(x) - up for x in rec['rad']]
        keys, g = RB.tubeOuts(ly, K['YP'], K['YO'], cen, rad, pp, seed)
        t = dict(kind=int(rec['kind']), cen=cen, rad=rad, Y=Y, seed=seed, atoms=at, keys=keys)
        if g and RB2.tubeBT(ly, K, pp, t):
            return dict(FE.enc_tube(ly, t), atoms=rec.get('atoms') or [])
    if soft:
        return None
    stop('rebox of a %s tube failed' % kn)

def relay(kn, rec, box):
    if kn not in KK:
        KK[kn] = mkk(kj(kn) if kn != 'U' else UJ)
    K = KK[kn]
    pp = RB.pins(ly, *box)

    def up(p):
        return sum((v << ly.s * (j % 13 + D * (j // 13 % 13) + D * D * (j // 169)) for j, v in FE.digits_of(ly6, RB2.dec_comp(ly6, kept6, iv(p))).items()))
    uu = lambda p: (up(p[0]), up(p[1]))
    cen = [uu(p) for p in rec['cen']]
    Y = [[uu(p) for p in row] for row in rec['Y']]
    seed = [uu(p) for p in rec.get('seed') or []]
    tua = lambda a: tuple((tua(x) for x in a)) if isinstance(a, (list, tuple)) else a
    at = [tua(a) for a in rec.get('atoms') or []]
    for r in (0, 1 << 12, 1 << 20, 1 << 30):
        rad = [iv(x) + r for x in rec['rad']]
        keys, g = RB.tubeOuts(ly, K['YP'], K['YO'], cen, rad, pp, seed)
        t = dict(kind=int(rec['kind']), cen=cen, rad=rad, Y=Y, seed=seed, atoms=at, keys=keys)
        if g and RB2.tubeBT(ly, K, pp, t):
            return dict(FE.enc_tube(ly, t), atoms=rec.get('atoms') or [])
    stop('a %s tube does not pass in degree 8' % kn)
if ly6:
    R['utube'] = relay('U', R['utube'], (cs0, hs0))
    UR = R['utube']
    cenU = [dc(p) for p in UR['cen']]
    YU = [[dc(p) for p in row] for row in UR['Y']]
    seedU = [dc(p) for p in UR.get('seed', [])]
    rU0 = iv(UR['rad'][0])
if SUBB:
    R['utube'] = rebox('U', R['utube'], (cs0, hs0), (cs, hs))
    UR = R['utube']
    cenU = [dc(p) for p in UR['cen']]
    YU = [[dc(p) for p in row] for row in UR['Y']]
    seedU = [dc(p) for p in UR.get('seed', [])]
    rU0 = iv(UR['rad'][0])
KU = RB.make_kind(ly, int(UJ['m']), L.tup(UJ['FP']), list(UJ['FO']), L.tup(UJ['KP']), list(UJ['KO']), L.tup(UJ['YP']), list(UJ['YO']), list(UJ['nzI']))
ps = RB.pins(ly, cs, hs)
a, b = (FE.digits_of(ly, cenU[0][0]), FE.digits_of(ly, cenU[0][1]))
co = {}
for j in set(a) | set(b):
    co[j % D, j // D % D, j // (D * D)] = complex(a.get(j, 0), b.get(j, 0)) / ONE
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import fit_model as UF
best = UF.best(MR, B, co, cs, [x for x in hs], B.mk(ly, *cenU[0])[0])
if best is None:
    stop('no polynomial model')
MR.UQ = best[2]
MR.UQ['d'] = best[0]

def conv(rec, ci, hh):
    c0 = dc(rec['cen'][0])
    Q = MR.uq_mod(ci, hh)
    wd = MR.near(B.mk(ly, *c0)[0], Q, iv(rec['rad'][0]) + MR.UQ['d'])
    ks = []
    for k in rec['keys']:
        x, y = (RB2.dec_comp(ly, kept, iv(k[0])), RB2.dec_comp(ly, kept, iv(k[1])))
        p, q = (B.dig0(ly, x), B.dig0(ly, y))
        ks.append((p, q, B.l1N(ly, x) - abs(p) + B.l1N(ly, y) - abs(q) + iv(k[3])))
    return dict(cs=list(ci), hs=list(hh), rec=rec, wd=wd, ks=ks)
lab = lambda t: t['kind'] + str(t['cls'])
NOVX = lambda t: not VCR or t['kind'] in 'LB'
PT = {lab(t): relay(t['kind'], t['rec'], (cs0, hs0)) if ly6 and NOVX(t) else t['rec'] for t in R['tubes']}
CH = []
for c in ix['children']:
    r = rd(c['file'])
    bb = ([int(x) for x in r['box']['cs']], [int(x) for x in r['box']['hs']])
    if ly6 and r['layout'] == lay:
        stop('child %s has degree 8 in a degree 6 start box' % c['file'])
    CH.append((r['box']['cs'], r['box']['hs'], {lab(t): relay(t['kind'], t['rec'], bb) if ly6 and NOVX(t) else t['rec'] for t in list(r['roots'].values())[0]['tubes']}))
order = [lab(t) for t in R['tubes'] if lab(t) in set(ix['parent']['classes'])] + sorted(ix['trees'], key=lambda s: (KN[s[0]], int(s[1:])))
order.sort(key=lambda s: (KN[s[0]], int(s[1:])))
if VCR:
    order = [s for s in order if s[0] not in 'XW']
OPENC = {}
rows, wrows = ([], [])
for s in order:
    leaves = []

    def walk(T, lo, hi):
        lc, hc = ([max(a, b) for a, b in zip(lo, S0)], [min(a, b) for a, b in zip(hi, S1)])
        if any((a >= b for a, b in zip(lc, hc))):
            return None
        if T is None or T[0] == 'leaf':
            if T is None:
                ci, hh, rec = (cs0, hs0, PT[s])
            else:
                ci, hh, rec = (CH[T[1]][0], CH[T[1]][1], CH[T[1]][2].get(s))
            if rec is None:
                stop('class %s has no tube in child %s' % (s, T))
            ci, hh = ([int(x) for x in ci], [int(x) for x in hh])
            if [2 * x for x in ci] != [x + y for x, y in zip(lo, hi)] or [2 * x for x in hh] != [y - x for x, y in zip(lo, hi)]:
                stop('class %s: box of child %s is not the half' % (s, T))
            if s in OBLC:
                RAW.setdefault(s, []).append((ci, hh, rec))
                return ['L', len(RAW[s]) - 1]
            if lc != lo or hc != hi:
                b2 = ([(x + y) // 2 for x, y in zip(lc, hc)], [(y - x) // 2 for x, y in zip(lc, hc)])
            else:
                b2 = None
            leaves.append((s[0], rec, ci, hh, b2))
            return ['L', len(leaves) - 1]
        if T[0] in ('open', 'pair'):
            OPENC.setdefault(s, []).append((T[0], T[1], lc, hc))
            return ['O', T[0], T[1]]
        if T[0] != 'split':
            stop('class %s: tree entry %s' % (s, T[:2]))
        ax = T[1]
        m = (lo[ax] + hi[ax]) // 2
        h1 = list(hi)
        h1[ax] = m
        l2 = list(lo)
        l2[ax] = m
        l = walk(T[2], lo, h1)
        r = walk(T[3], l2, hi)
        return r if l is None else l if r is None else ['N', ax, m, l, r]
    lo, hi = ([c - h for c, h in zip(cs0, hs0)], [c + h for c, h in zip(cs0, hs0)])
    S0, S1 = ([c - h for c, h in zip(cs, hs)], [c + h for c, h in zip(cs, hs)])
    T = walk(ix['trees'].get(s) if s not in ix['parent']['classes'] else None, lo, hi)
    if s in OBLC:
        OPENC.setdefault(s, [])
    (wrows if s[0] == 'W' else rows).append(dict(kind=s[0], cls=int(s[1:]), census=s, tree=T, leaves=leaves))
if any((s[0] == 'W' for s in OPENC)):
    stop('open entries in a chart W class')

def job(q):
    c_, rec, ci, hh, b2 = q
    try:
        if b2 is not None:
            rec = rebox(c_, rec, (ci, hh), b2)
            ci, hh = b2
        return conv(rec, ci, hh)
    except SystemExit as e:
        return ('STOP', str(e))
Q_ = []

def _job_i(i):
    return job(Q_[i])
print('T read %.0f s' % (time.time() - t0), flush=True)
TODO = [(c, i) for c in rows + wrows for i in range(len(c['leaves']))]
NPP = int(os.environ.get('PREP_NP') or min(24, max(1, int(os.environ.get('OBL_NP', '1')))))
if NPP > 1 and len(TODO) > 40:
    import multiprocessing as mp_
    Q_ = [c['leaves'][i] for c, i in TODO]
    with mp_.get_context('fork').Pool(NPP) as pool_:
        RES = pool_.map(_job_i, range(len(Q_)), chunksize=max(1, min(16, len(Q_) // (4 * NPP) or 1)))
else:
    RES = [job(c['leaves'][i]) for c, i in TODO]
for (c, i), v in zip(TODO, RES):
    if isinstance(v, tuple):
        stop('tube %d of class %s: %s' % (i, c['census'], v[1]))
    c['leaves'][i] = v
print('T tubes %d %.0f s' % (len(TODO), time.time() - t0), flush=True)

def wsort(W):

    def sg(x):
        z = [tuple((B.dig0(ly, v) for v in dc(x['rec']['cen'][k]))) for k in (4, 5)]
        return ''.join(('+' if (q[0] if abs(q[0]) > abs(q[1]) else q[1]) > 0 else '-' for q in z))

    def signs(c, T):
        return {sg(W[c]['leaves'][T[1]])} if T[0] == 'L' else signs(c, T[3]) | signs(c, T[4])
    if len(W) != 4 or all((len(signs(c, W[c]['tree'])) == 1 for c in range(4))):
        return

    def go(Ts):
        S = [signs(c, T) for c, T in Ts]
        if all((len(q) == 1 for q in S)):
            if len(set.union(*S)) < 4:
                return None
            by = {next(iter(q)): t for q, t in zip(S, Ts)}
            return [by[k] for k in ORD]
        if any((T[0] == 'L' for _, T in Ts)) or len({(T[1], T[2]) for _, T in Ts}) > 1:
            return None
        l, r = (go([(c, T[3]) for c, T in Ts]), go([(c, T[4]) for c, T in Ts]))
        return None if l is None or r is None else [('N', Ts[0][1][1], Ts[0][1][2], x, y) for x, y in zip(l, r)]
    ORD = []
    for c in range(4):
        T = W[c]['tree']
        while T[0] != 'L':
            T = T[3]
        ORD.append(sg(W[c]['leaves'][T[1]]))
    R = go([(c, W[c]['tree']) for c in range(4)]) if len(set(ORD)) == 4 else None
    if R is None:
        print('WSORT not possible: signs', [sorted(signs(c, W[c]['tree'])) for c in range(4)])
        return
    new = []
    for q in R:
        L_ = []

        def cp(t):
            if t[0] == 'N':
                return ['N', t[1], t[2], cp(t[3]), cp(t[4])]
            c, T = t
            if T[0] == 'L':
                L_.append(W[c]['leaves'][T[1]])
                return ['L', len(L_) - 1]
            return ['N', T[1], T[2], cp((c, T[3])), cp((c, T[4]))]
        new.append((cp(q), L_))
    for c, (T, L_) in zip(W, new):
        c['tree'], c['leaves'] = (T, L_)
    print('WSORT names of the chart W classes put in order by signs', ORD)
wsort(wrows)
if VCR:
    if vj['layout'] != lay:
        stop('layout of the V+c record: %s, start box %s' % (vj['layout'], lay))
    if [int(x) for x in vj['box']['cs']] != list(cs) or [int(x) for x in vj['box']['hs']] != list(hs):
        stop('box of the V+c record is not the start box')
    if str(ix['root']) not in vj['roots']:
        stop('root of the V+c record')
    vt = sorted((t for t in vj['roots'][str(ix['root'])]['tubes'] if t['kind'] == 'X'), key=lambda t: int(t['cls']))
    if len(vt) != 12:
        stop('V+c record has %d of 12 chart X classes' % len(vt))
    for t in vt:
        rec = dict(t['rec'])
        rec['kind'] = 5
        rows.append(dict(kind='V', cls=int(t['cls']), census='V%d' % int(t['cls']), tree=['L', 0], leaves=[conv(rec, list(cs), list(hs))]))
need = max((x['wd'] for c in rows + wrows for x in c['leaves']))
UT = {}
for k in range(40, 2, -1):
    if 1 << SC - k < need:
        continue
    rf = [1 << SC - k]
    keysU, g = RB.tubeOuts(ly, KU['YP'], KU['YO'], cenU, rf, ps, seedU)
    t = dict(kind=int(UR['kind']), cen=cenU, rad=rf, Y=YU, seed=seedU, atoms=list(UR.get('atoms', [])), keys=keysU)
    if g and RB.nzB(ly, cenU, rf, list(KU['nzI'])) and RB2.tubeBT(ly, KU, ps, t):
        UT[k] = t
    if len(UT) == (12 if OBLC else 2):
        break
if not UT:
    stop('no u-tube with radius >= %.3g (record radius %.3g)' % (need / ONE, rU0 / ONE))
ku = max(UT)
need0 = need
print('T u-tubes %.0f s' % (time.time() - t0), flush=True)

def hullof(X):
    Hc = []
    for k in range(min((len(x['ks']) for x in X))):
        r0 = max((x['ks'][k][0] + x['ks'][k][2] for x in X))
        r1 = min((x['ks'][k][0] - x['ks'][k][2] for x in X))
        i0 = max((x['ks'][k][1] + x['ks'][k][2] for x in X))
        i1 = min((x['ks'][k][1] - x['ks'][k][2] for x in X))
        p = ((r0 + r1) // 2, (i0 + i1) // 2) if len(X) > 1 else X[0]['ks'][k][:2]
        Hc.append((p[0], p[1], max((abs(x['ks'][k][0] - p[0]) + abs(x['ks'][k][1] - p[1]) + x['ks'][k][2] for x in X))))
    return Hc
hull = []
for c in rows:
    if c['census'] in OPENC and (not c['leaves']):
        hull.append(None)
        continue
    nk = min((len(x['ks']) for x in c['leaves']))
    Hc = []
    for k in range(nk):
        r0 = max((x['ks'][k][0] + x['ks'][k][2] for x in c['leaves']))
        r1 = min((x['ks'][k][0] - x['ks'][k][2] for x in c['leaves']))
        i0 = max((x['ks'][k][1] + x['ks'][k][2] for x in c['leaves']))
        i1 = min((x['ks'][k][1] - x['ks'][k][2] for x in c['leaves']))
        p = ((r0 + r1) // 2, (i0 + i1) // 2) if len(c['leaves']) > 1 else c['leaves'][0]['ks'][k][:2]
        Hc.append((p[0], p[1], max((abs(x['ks'][k][0] - p[0]) + abs(x['ks'][k][1] - p[1]) + x['ks'][k][2] for x in c['leaves']))))
    hull.append(Hc)

def far(a, b, sg=1):
    dx, dy, r = (a[0] - sg * b[0], a[1] - sg * b[1], a[2] + b[2])
    return dx * dx + dy * dy > r * r

def rule(ki, Hi, kj_, Hj):
    nk = min(len(Hi), len(Hj))
    same = ki == kj_
    xs = [13 + t for t in range(min(len(XD[ki]), len(XD[kj_]))) if XD[ki][t] == XD[kj_][t]]
    f = next((k for k in (list(range(5, 10)) + list(range(5)) if same else list(range(5))) + xs if k < nk and far(Hi[k], Hj[k])), None)
    if f is not None:
        return (f, 0, False)
    if same and nk >= 13:
        return next(((kp, kn, True) for kp in (11, 12, 10) if far(Hi[kp], Hj[kp]) for kn in (10, 11, 12) if far(Hi[kn], Hj[kn], -1)), None)
    return None
pairs, quads, nosep = ([], [], [])
n = len(rows)
OP = {i for i, c in enumerate(rows) if c['census'] in OPENC}
for i in range(n):
    for j in range(i + 1, n):
        if i in OP or j in OP:
            continue
        ki, kj_ = (KN[rows[i]['kind']], KN[rows[j]['kind']])
        nk = min(len(hull[i]), len(hull[j]))
        same = ki == kj_
        xs = [13 + t for t in range(min(len(XD[ki]), len(XD[kj_]))) if XD[ki][t] == XD[kj_][t]]
        f = next((k for k in (list(range(5, 10)) + list(range(5)) if same else list(range(5))) + xs if k < nk and far(hull[i][k], hull[j][k])), None)
        if f is not None:
            pairs.append([i, j, f])
            continue
        hit = None
        if same and nk >= 13:
            hit = next(((kp, kn) for kp in (11, 12, 10) if far(hull[i][kp], hull[j][kp]) for kn in (10, 11, 12) if far(hull[i][kn], hull[j][kn], -1)), None)
        if hit:
            pairs.append([i, j, hit[0]])
            quads.append([i, j, hit[1], True])
        else:
            nosep.append([i, j, rows[i]['census'], rows[j]['census']])

def kmod(x, k):
    q = x['rec']['keys'][k]
    return (RB2.dec_comp(ly, kept, iv(q[0])), RB2.dec_comp(ly, kept, iv(q[1])), iv(q[2]), iv(q[3]))

def cross(t1, L1, t2, L2, k, lo, st, hi, bad):
    if any((h < l or (s and h <= l) for l, s, h in zip(lo, st, hi))):
        return True
    for t, first in ((t1, True), (t2, False)):
        if t[0] == 'N':
            _, a, m, l, r = t
            h1 = list(hi)
            h1[a] = min(hi[a], m)
            l2 = list(lo)
            l2[a] = max(lo[a], m)
            s2 = list(st)
            s2[a] = st[a] or lo[a] <= m
            if first:
                x = cross(l, L1, t2, L2, k, lo, st, h1, bad)
                y = cross(r, L1, t2, L2, k, l2, s2, hi, bad)
            else:
                x = cross(t1, L1, l, L2, k, lo, st, h1, bad)
                y = cross(t1, L1, r, L2, k, l2, s2, hi, bad)
            return x and y
    x1, x2 = (L1[t1[1]], L2[t2[1]])
    if far(x1['ks'][k], x2['ks'][k]):
        return True
    if x1['cs'] == x2['cs'] and x1['hs'] == x2['hs'] and B.loGt(ly, B.sub(kmod(x1, k), kmod(x2, k)), 0):
        return True
    bad.append([x1['cs'] == x2['cs'] and x1['hs'] == x2['hs'], [round(v / ONE, 6) for v in lo], [round(v / ONE, 6) for v in hi]])
    return False
xpairs, xbad = ([], [])
lo0, hi0 = ([c - h for c, h in zip(cs, hs)], [c + h for c, h in zip(cs, hs)])
for i, j, si, sj in nosep:
    ki, kj_ = (KN[rows[i]['kind']], KN[rows[j]['kind']])
    nk = min(len(hull[i]), len(hull[j]))
    bst = None
    hit = None
    xs = [13 + t for t in range(min(len(XD[ki]), len(XD[kj_]))) if XD[ki][t] == XD[kj_][t]]
    for k in (list(range(5, 10)) + list(range(5)) if ki == kj_ else list(range(5))) + xs:
        if k >= nk:
            continue
        b = []
        if cross(rows[i]['tree'], rows[i]['leaves'], rows[j]['tree'], rows[j]['leaves'], k, lo0, [False] * 3, hi0, b):
            hit = k
            break
        if bst is None or len(b) < bst[1]:
            bst = (k, len(b), b[0])
    if hit is None:
        xbad.append([i, j, si, sj, bst])
    else:
        xpairs.append([i, j, hit])
pairc = []
popen = []
GR = {}
for i, c in enumerate(rows):
    if i in OP and c['census'] in PARTN and (PARTN.get(PARTN[c['census']]) == c['census']):
        for j, e in enumerate(rows):
            if e['census'] == PARTN[c['census']] and j in OP:
                GR[i] = j
                GR[j] = i
SEED2 = {}

def seedpts(sa, sb, m=40):
    A_, B_ = (RAW.get(sa, []), RAW.get(sb, []))
    out = []
    A2 = sorted(A_, key=lambda x: -x[1][0] * x[1][1] * x[1][2])
    h_ = m // 2
    pick = A2[:h_] + A2[h_::max(1, (len(A2) - h_) // h_)] if len(A2) > m else A2

    def val_(x, p):
        u = [float(p[q] - x[0][q]) / x[1][q] for q in range(3)]
        o = []
        for a_, b_ in (dc(p_) for p_ in x[2]['cen']):
            P_, Q_ = (FE.digits_of(ly, a_), FE.digits_of(ly, b_))
            o.append(sum((complex(P_.get(q, 0), Q_.get(q, 0)) / ONE * u[0] ** (q % D) * u[1] ** (q // D % D) * u[2] ** (q // (D * D)) for q in set(P_) | set(Q_))))
        return [[z.real, z.imag] for z in o]
    for x in pick:
        p = x[0]
        y = next((y for y in B_ if all((abs(a_ - b_) <= c_ for a_, b_, c_ in zip(p, y[0], y[1])))), None)
        if y is not None and all((a_ <= b_ <= c_ for a_, b_, c_ in zip(S0, p, S1))):
            out.append([[float(Fr(q, ONE)) for q in p], val_(x, p), val_(y, p)])
    if out:
        return out
    SEED2[sa, sb] = []
    for x in pick[:24]:
        for y in sorted(B_, key=lambda y: max((abs(float(p_ - q_) / float(h1_)) for p_, q_, h1_ in zip(x[0], y[0], hs))))[:2]:
            SEED2[sa, sb].append([[float(Fr(q, ONE)) for q in x[0]], val_(x, x[0]), [float(Fr(q, ONE)) for q in y[0]], val_(y, y[0])])
    return out
for o in ix.get('open', []) + [dict(classes=p['classes']) for p in ix.get('pairs_used', [])]:
    if len(o['classes']) == 2 and set(o['classes']) <= OBLC and (PARTN.get(o['classes'][0]) != o['classes'][1]):
        continue
    q = [i for i, c in enumerate(rows) if c['census'] in o['classes'] and i in OP]
    if len(q) == 2:
        for a_, b_ in ((q[0], q[1]), (q[1], q[0])):
            if GR.setdefault(a_, b_) != b_:
                stop('class %s has two partners' % rows[a_]['census'])
for p in list(xbad):
    if rows[p[0]]['kind'] == rows[p[1]]['kind'] and p[0] not in GR and (p[1] not in GR):
        GR[p[0]] = p[1]
        GR[p[1]] = p[0]
        xbad.remove(p)
if OP - set(GR):
    stop('open classes without a partner: %s' % [rows[i]['census'] for i in sorted(OP - set(GR))])
if GR:
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    import pair_box as IB
    TB = IB.load(os.environ['PBTAB']) if os.environ.get('PBTAB') else None
    PBI = {}
    RBX = {}

    def uneed(qx, K_, cl, hl):
        C0, S1, S2 = K_
        pn = RB.pins(ly, cl, hl)
        d0 = B.sub(pn[0], B.cst(C0, 0))
        sh = [None] + [B.mul(ly, B.cst(S, 0), d0) for S in (S1, S2)]
        fl = sh[1][1] and sh[2][1]
        xm = [B.smul(1 << qx['e'][0], B.sub(pn[0], B.cst(qx['g'][0], 0)))] + [B.smul(1 << qx['e'][x], B.sub(B.sub(pn[x], sh[x][0]), B.cst(qx['g'][x], 0))) for x in (1, 2)]

        def go(q):
            if q[0] == 'c':
                return (B.cst(q[1], q[2]), True)
            if q[0] == 'a':
                (a_, f_), (b_, g_) = (go(q[1]), go(q[2]))
                return (B.add(a_, b_), f_ and g_)
            p_, f_ = go(q[2])
            r_, g_ = B.mul(ly, xm[q[1]], p_)
            return (r_, f_ and g_)
        m_, f_ = go(qx['q'])
        assert f_ and fl, 'flags of the pair box model'
        return MR.near(m_, MR.uq_mod(cl, hl), qx['d'] + MR.UQ['d'])
    PR = sorted({tuple(sorted(p)) for p in GR.items()})
    gone = {i for p in PR for i in p}
    pairs = [p for p in pairs if p[0] not in gone and p[1] not in gone]
    quads = [p for p in quads if p[0] not in gone and p[1] not in gone]
    xpairs = [p for p in xpairs if p[0] not in gone and p[1] not in gone]
    nosep = [p for p in nosep if p[0] not in gone and p[1] not in gone]
    if any((p[0] in gone or p[1] in gone for p in xbad)):
        stop('a third class is not apart from a pair: %s' % xbad)
    MAXJ = int(os.environ.get('PAIR_DEPTH', '24'))

    def subt(T, lo, hi):
        while T[0] == 'N':
            _, a_, m, l, r = T
            if hi[a_] <= m:
                T = l
            elif lo[a_] >= m:
                T = r
            else:
                h1 = list(hi)
                h1[a_] = m
                l2 = list(lo)
                l2[a_] = m
                return ['N', a_, m, subt(l, lo, h1), subt(r, l2, hi)]
        return T

    def full(T):
        return T[0] == 'L' or (T[0] == 'N' and full(T[3]) and full(T[4]))

    def pnames(T):
        return pnames(T[3]) | pnames(T[4]) if T[0] == 'N' else {T[2]} if T[0] == 'O' and T[1] == 'pair' else set()
    CURVE = {r['name']: (r['a'], r['b']) for r in TB.rows} if TB else {}

    def used(T, S):
        S.add(T[1]) if T[0] == 'L' else (used(T[3], S), used(T[4], S))
    z0 = lambda x: [complex(B.dig0(ly, a_), B.dig0(ly, b_)) / ONE for a_, b_ in (dc(p) for p in x['rec']['cen'])]

    def val(x, p):
        u = [float(p[q] - x['cs'][q]) / x['hs'][q] for q in range(3)]
        out = []
        for a_, b_ in (dc(p_) for p_ in x['rec']['cen']):
            A_, B_ = (FE.digits_of(ly, a_), FE.digits_of(ly, b_))
            out.append(sum((complex(A_.get(q, 0), B_.get(q, 0)) / ONE * u[0] ** (q % D) * u[1] ** (q // D % D) * u[2] ** (q // (D * D)) for q in set(A_) | set(B_))))
        return out

    def same_zero(x, y, p):
        a_, b_ = (val(x, p), val(y, p))
        f_ = lambda v: v[:4] + ([v[4] * v[5], v[4] * v[6], v[5] * v[6]] if len(v) > 6 else v[4:])
        return max((abs(q - r) / max(1e-09, abs(q), abs(r)) for q, r in zip(f_(a_), f_(b_)))) < 1e-05
    for i, j in PR:
        kd = rows[i]['kind']
        if kd != rows[j]['kind']:
            stop('pair %s %s in two charts' % (rows[i]['census'], rows[j]['census']))
        if rows[i]['census'] in OBLC and rows[j]['census'] in OBLC:
            nm_ = sorted(TST[rows[i]['census']][0] | TST[rows[j]['census']][0])
            sd_ = seedpts(rows[i]['census'], rows[j]['census'])
            pairc.append(dict(kind=KN[kd], a=i, b=j, tree=None, boxes=[q for q in nm_ if pbinfo(q)], Ha=None, Hb=None, rules={}, use=[[], []], keys=[], seeds=sd_, seeds2=SEED2.get((rows[i]['census'], rows[j]['census'])) or [], todo=1))
            rows[i]['tree'] = rows[j]['tree'] = ['OBL']
            if not sd_:
                print('no common start point of', rows[i]['census'], rows[j]['census'], 'in the record: the search takes them from the pair boxes')
            continue
        ok = list(range(5, 10)) + list(range(5)) + [13 + t for t in range(len(XD[KN[kd]]))]
        LI, LJ = (rows[i]['leaves'], rows[j]['leaves'])
        boxes = []
        bad = []
        use = (set(), set())
        kuse = set()

        def mean_at(lo, hi):
            c_ = [(a_ + b_) / 2 for a_, b_ in zip(lo, hi)]
            near_ = lambda X: min(X, key=lambda x: max((abs(p - q) / (hh or 1) for p, q, hh in zip(x['cs'], c_, x['hs'])))) if X else None
            a_, b_ = (near_(LI), near_(LJ))
            return [(p + q) / 2 for p, q in zip(z0(a_), z0(b_))] if a_ and b_ else None

        def J(lo, hi, dep):
            ti, tj = (subt(rows[i]['tree'], lo, hi), subt(rows[j]['tree'], lo, hi))
            if full(ti) and full(tj):
                for k in ok:
                    if cross(ti, LI, tj, LJ, k, lo, [False] * 3, hi, []):
                        used(ti, use[0])
                        used(tj, use[1])
                        kuse.add(k)
                        return ['R', k, ti, tj]
            if ti[0] == 'L' and tj[0] == 'L' and same_zero(LI[ti[1]], LJ[tj[1]], [(a_ + b_) // 2 for a_, b_ in zip(lo, hi)]):
                bad.append([lo, hi, 'the same zero twice', ''])
                return ['X']
            if ti[0] == 'L' and tj[0] == 'L':
                b2 = ([(a_ + b_) // 2 for a_, b_ in zip(lo, hi)], [(b_ - a_) // 2 for a_, b_ in zip(lo, hi)])
                ys = []
                for i_, LL, t in ((i, LI, ti), (j, LJ, tj)):
                    x = LL[t[1]]
                    if x['cs'] == b2[0] and x['hs'] == b2[1]:
                        ys.append(t[1])
                        continue
                    q = (i_, t[1], tuple(lo), tuple(hi))
                    if q not in RBX:
                        r_ = rebox(kd, x['rec'], (x['cs'], x['hs']), b2, True)
                        if r_ is None:
                            RBX[q] = None
                        else:
                            LL.append(conv(r_, *b2))
                            RBX[q] = len(LL) - 1
                    ys.append(RBX[q])
                if None not in ys:
                    for k in ok:
                        if k < min(len(LI[ys[0]]['ks']), len(LJ[ys[1]]['ks'])) and (far(LI[ys[0]]['ks'][k], LJ[ys[1]]['ks'][k]) or B.loGt(ly, B.sub(kmod(LI[ys[0]], k), kmod(LJ[ys[1]], k)), 0)):
                            use[0].add(ys[0])
                            use[1].add(ys[1])
                            kuse.add(k)
                            return ['R', k, ['L', ys[0]], ['L', ys[1]]]
            c_, h_ = ([Fr(a_ + b_, 2 * ONE) for a_, b_ in zip(lo, hi)], [Fr(b_ - a_, 2 * ONE) for a_, b_ in zip(lo, hi)])
            z = mean_at(lo, hi)
            if ti[0] == 'O' and ti[1] == 'pair':
                nm = ti[2]
            else:
                q = [] if TB is None or kd != 'L' else [r for r in TB.at(ix['lab'], ix['root'], c_, h_) if (z is None or TB.same(r, z) < 0.2) and pbinfo(r['name'])]
                cv = {CURVE[u] for u in pnames(ti) | pnames(tj) if u in CURVE}
                q = [r for r in q if not cv or (r['a'], r['b']) in cv]
                nm = q[0]['name'] if q else None
            if nm:
                if nm not in boxes:
                    boxes.append(nm)
                return ['P', nm, lo, hi]
            if dep >= MAXJ or (ti[0] != 'N' and tj[0] != 'N' and (dep >= 3 * int(os.environ.get('PAIR_EXTRA', '2')) + dep0[0])):
                bad.append([lo, hi, ti[0], tj[0]])
                return ['X']
            for t in (ti, tj):
                if t[0] == 'N':
                    a_, m = (t[1], t[2])
                    break
            else:
                w_ = [(hi[x] - lo[x]) / hs[x] for x in range(3)]
                a_ = max(range(3), key=lambda x: w_[x])
                m = (lo[a_] + hi[a_]) // 2
            if ti[0] == 'N' or tj[0] == 'N':
                dep0[0] = max(dep0[0], dep + 1)
            h1 = list(hi)
            h1[a_] = m
            l2 = list(lo)
            l2[a_] = m
            l, r = (J(lo, h1, dep + 1), J(l2, hi, dep + 1))
            return ['N', a_, m, l, r]
        dep0 = [0]
        t1 = time.time()
        T = J(lo0, hi0, 0)
        if os.environ.get('PAIR_LOG'):
            print('PAIR %s %s: %.0f s, rewritten tubes %d, nodes not closed %d, first %s' % (rows[i]['census'], rows[j]['census'], time.time() - t1, len(RBX), len(bad), bad[:1]), flush=True)
        if bad:
            popen.append([rows[i]['census'], rows[j]['census'], len(bad), [[x / ONE for x in bad[0][0]], [x / ONE for x in bad[0][1]], bad[0][2:]]])
            continue
        for nm in boxes:
            if nm not in PBI:
                q = pbinfo(nm)
                if not q:
                    stop('pair box %s is not in the pair kit' % nm)
                kl = mkk(KJ['L'])
                out, g = RB.tubeOuts(ly, kl['YP'], kl['YO'], [tuple(p) for p in q['c7']], q['r7'], ps, [])
                if not g:
                    stop('keys of the ball of %s' % nm)
                HX = []
                for m in out:
                    p, r = (B.dig0(ly, m[0]), B.dig0(ly, m[1]))
                    HX.append((p, r, B.hiV(ly, B.sub(m, B.cst(p, r)))))
                PBI[nm] = dict(HX=HX, qx=q['qx'], module=q['module'])
        hi_, hj_ = (hullof([LI[k] for k in sorted(use[0])]) if use[0] else None, hullof([LJ[k] for k in sorted(use[1])]) if use[1] else None)
        sg = [k for k in range(n) if k not in gone]
        rl = {}
        bd = []
        for nm_, H_ in [('a', hi_), ('b', hj_)] + [(nm, PBI[nm]['HX']) for nm in boxes]:
            if H_ is None:
                continue
            rl[nm_] = [rule(KN[rows[k]['kind']], hull[k], KN[kd], H_) for k in sg]
            if any((x is None for x in rl[nm_])):
                bd.append([nm_, [rows[k]['census'] for k, x in zip(sg, rl[nm_]) if x is None]])
        if bd:
            popen.append([rows[i]['census'], rows[j]['census'], 'hull meets single classes', bd])
            continue
        rowt = {r['name']: r for r in TB.rows if r['name'] in boxes} if boxes else {}

        def lv(T):
            if T[0] == 'N':
                return max(lv(T[3]), lv(T[4]))
            if T[0] != 'P':
                return 0
            lo, hi = (T[2], T[3])
            return uneed(PBI[T[1]]['qx'], rowt[T[1]]['K'], [(x + y) // 2 for x, y in zip(lo, hi)], [(y - x) // 2 for x, y in zip(lo, hi)])
        need = max(need, lv(T))
        pairc.append(dict(kind=KN[kd], a=i, b=j, tree=T, boxes=boxes, Ha=hi_, Hb=hj_, rules=rl, use=[sorted(use[0]), sorted(use[1])], keys=sorted(kuse)))
if need > UT[ku]['rad'][0]:
    UT = {}
    for k in range(40, 2, -1):
        if 1 << SC - k < need:
            continue
        rf = [1 << SC - k]
        keysU, g = RB.tubeOuts(ly, KU['YP'], KU['YO'], cenU, rf, ps, seedU)
        t = dict(kind=int(UR['kind']), cen=cenU, rad=rf, Y=YU, seed=seedU, atoms=list(UR.get('atoms', [])), keys=keysU)
        if g and RB.nzB(ly, cenU, rf, list(KU['nzI'])) and RB2.tubeBT(ly, KU, ps, t):
            UT[k] = t
        if len(UT) == 2:
            break
    if not UT:
        stop('no u-tube with radius >= %.3g, which the pair leaves need' % (need / ONE))
    ku = max(UT)
for x in range(len(pairc)):
    for y in range(x + 1, len(pairc)):
        p, q = (pairc[x], pairc[y])
        if any((z_.get('todo') for z_ in (p, q))):
            continue
        bd = [(u, v) for u, H1 in [('Ha', p['Ha']), ('Hb', p['Hb'])] + [(b, PBI[b]['HX']) for b in p['boxes']] for v, H2 in [('Ha', q['Ha']), ('Hb', q['Hb'])] + [(b, PBI[b]['HX']) for b in q['boxes']] if H1 and H2 and (rule(p['kind'], H1, q['kind'], H2) is None)]
        if bd:
            popen.append([rows[p['a']]['census'], rows[q['a']]['census'], 'two pairs not apart', bd[:4]])
whull = []
for c in wrows:
    for x in c['leaves']:
        c2 = dc(x['rec']['cen'][2])
        M, g2 = B.mk(ly, *c2)
        p, q = (B.dig0(ly, c2[0]), B.dig0(ly, c2[1]))
        if not g2:
            stop('centre 2 of class %s' % c['census'])
        x['xi'] = (p, q, MR.near(M, (B.cst(p, q), True), iv(x['rec']['rad'][2])))
    X = [x['xi'] for x in c['leaves']]
    if len(X) == 1:
        whull.append(X[0])
        continue
    r0, r1, i0, i1 = (max((h[0] + h[2] for h in X)), min((h[0] - h[2] for h in X)), max((h[1] + h[2] for h in X)), min((h[1] - h[2] for h in X)))
    p = ((r0 + r1) // 2, (i0 + i1) // 2)
    whull.append((p[0], p[1], max((MR.near(B.mk(ly, *dc(x['rec']['cen'][2]))[0], (B.cst(*p), True), iv(x['rec']['rad'][2])) for x in c['leaves']))))
wbad = [[rows_w1['census'], rows_w2['census']] for i, rows_w1 in enumerate(wrows) for j, rows_w2 in enumerate(wrows) if i < j and (not far(whull[i], whull[j]))]
wold = []
if wbad and all((len(c['leaves']) == 1 and c['leaves'][0]['cs'] == list(cs) and (c['leaves'][0]['hs'] == list(hs)) for c in wrows)):
    for i in range(len(wrows)):
        for j in range(i + 1, len(wrows)):
            x1, x2 = (wrows[i]['leaves'][0], wrows[j]['leaves'][0])
            k = next((k for k in (5, 7, 8, 9) if far(x1['ks'][k], x2['ks'][k]) or B.loGt(ly, B.sub(kmod(x1, k), kmod(x2, k)), 0)), None)
            if k is not None:
                wold.append([i, j, k])
    if len(wold) == len(wrows) * (len(wrows) - 1) // 2:
        wbad = []
    else:
        wold = []
wW = max([abs(h[0]) + abs(h[1]) + h[2] for h in whull], default=0)
mk = max((abs(h[0][0]) + abs(h[0][1]) + h[0][2] for h in hull if h))
out = dict(mr=2, src=tag, lab=ix['lab'], root=ix['root'], mode='NPG_' + ix['lab'], layout=dict(n=3, d=deg, SC=SC, nbits=184, name=lay), box=dict(cs=cs, hs=hs, c=[str(Fr(x, ONE)) for x in cs], h=[str(Fr(x, ONE)) for x in hs], lo=[str(Fr(x, ONE)) for x in cs], hi=[str(Fr(x, ONE)) for x in hs]), uq=MR.UQ, uq_deg=best[1], rW=need, u_k=ku, utubes={str(k): dict(rad=UT[k]['rad'], rec=FE.enc_tube(ly, UT[k])) for k in UT}, hull=hull, pairs=pairs, quads=quads, nosep=nosep, xpairs=xpairs, xbad=xbad, classes=rows, wclasses=wrows, wW=wW, whull=whull, pairc=pairc, popen=popen, PBI=PBI if GR else {}, wbad=wbad, wold=wold)
op = gzip.open(OUT + '.tmp', 'wt', compresslevel=5) if OUT.endswith('.gz') else open(OUT + '.tmp', 'w')
print('T pairs %.0f s' % (time.time() - t0), flush=True)
with op as f:
    f.write(json.dumps(out))
print('T written %.0f s' % (time.time() - t0), flush=True)
os.rename(OUT + '.tmp', OUT)
print('PREP_OK %s classes %d + %d W, tubes %d, trees %d, model degree %s error 2^%.1f, record u radius 2^%.1f, need 2^%.1f, new u radius 2^-%d, pairs %d quads %d hulls meet %d %s, apart tube by tube %s, open %s, W tubes %d, W pairs open %s, W pairs by polynomials %s, W cross max %.3f, %.1f s' % (tag, len(rows), len(wrows), sum((len(c['leaves']) for c in rows)), sum((len(c['leaves']) > 1 for c in rows)), best[1], math.log2(best[0] / ONE), math.log2(rU0 / ONE), math.log2(need / ONE), ku, len(pairs), len(quads), len(nosep), nosep[:6], xpairs[:6], xbad[:6], sum((len(c['leaves']) for c in wrows)), wbad, wold, mk / ONE * wW / ONE, time.time() - t0))

def cnt(T, k):
    return cnt(T[3], k) + cnt(T[4], k) if T[0] == 'N' else int(T[0] == k)
for p in pairc:
    if p.get('todo'):
        print('PAIRC %s %s oblique, start points %d + %d apart, pair boxes %s' % (rows[p['a']]['census'], rows[p['b']]['census'], len(p['seeds']), len(p.get('seeds2') or []), p['boxes']))
        continue
    print('PAIRC %s %s regular leaves %d pair leaves %d pair boxes %s keys %s' % (rows[p['a']]['census'], rows[p['b']]['census'], cnt(p['tree'], 'R'), cnt(p['tree'], 'P'), p['boxes'], p['keys']))
if popen:
    print('PAIR_OPEN', json.dumps(popen)[:1500])
if OBLC and (not xbad) and (not popen) and any((p.get('todo') for p in pairc)):
    import subprocess
    sys.stdout.flush()
    GO = OUT + '.obl.json.gz'
    r = subprocess.run([sys.executable, '-B', os.path.join(os.path.dirname(os.path.abspath(__file__)), 'pair_tree.py'), OUT, GO, os.environ.get('OBL_NP', '1')])
    if r.returncode == 0:
        os.replace(GO, OUT)
        print('OBLIQUE_OK %.1f s' % (time.time() - t0))
    elif ix.get('complete'):
        print('OBLIQUE not possible (code %d): axis-parallel trees as in v12' % r.returncode, flush=True)
        os.environ['OBL'] = '0'
        os.execv(sys.executable, [sys.executable, '-B'] + sys.argv)
    else:
        print('PREP_NO', tag, 'oblique pair trees failed (code %d) and the class trees of the pair are open' % r.returncode)
        sys.exit(6)
sys.exit(4 if xbad else 5 if wbad else 6 if popen else 0)
