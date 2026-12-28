#!/usr/bin/env python3
import gzip, json, math, os, sys, time
import npk_mr_v3 as MR
import ptmc1_rb_v2 as RB2
L = MR.L
B, RB, FE = (L.B, L.RB, L.FE)
SC = 60
ONE = 1 << SC
t0 = time.time()
KROOT = sys.argv[3] if len(sys.argv) > 3 else None
iv = lambda x: int(x, 16) if isinstance(x, str) and x[:2] in ('0x', '0X') else int(x)

def stop(msg):
    print('PREP_NO', os.path.basename(FOLDER), msg)
    sys.exit(3)
FOLDER, OUT = (sys.argv[1].rstrip('/'), sys.argv[2])
tag = os.path.basename(FOLDER)
ix = json.load(open('%s/mr_%s.json' % (FOLDER, tag)))
rd = lambda f: json.load(open(os.path.join(FOLDER, os.path.basename(f))))
if not ix.get('complete') and os.environ.get('PREP_OPEN') != '1':
    stop('open classes: ' + str([o.get('classes') for o in ix.get('open', [])])[:300])
lay = ix['layout']
deg = int(lay.split('n3d')[1].split('s')[0])
L.ly = B.Lay(3, deg, SC, 184)
ly = L.ly
D = 2 * deg + 1
kept = RB2.kept_of(ly)
par = rd(ix['parent']['file'])
cs, hs = ([int(x) for x in par['box']['cs']], [int(x) for x in par['box']['hs']])
R = list(par['roots'].values())[0]
KN = {'L': 0, 'X': 1, 'B': 2, 'W': 3}
kindfile = {k['name']: k['json'] for k in ix.get('kinds') or par['kinds']}

def kj(name):
    p = kindfile[name]
    return json.load(open(p))
KJ = {n: kj(n) for n in ('L', 'X', 'B')}
XD = {KN[n]: KJ[n].get('xd') or [] for n in KJ}
UJ = kj('LP1U') if 'LP1U' in kindfile else json.load(open(par['urow_json']))
dc = lambda p: (RB2.dec_comp(ly, kept, iv(p[0])), RB2.dec_comp(ly, kept, iv(p[1])))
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
best = None
for dg in (2, 3, 4, 5):
    q = MR.uq_build(co, cs, [x / ONE for x in hs], dg)
    MR.UQ = q
    try:
        w = MR.near(B.mk(ly, *cenU[0])[0], MR.uq_mod(cs, hs), 0)
    except AssertionError:
        continue
    if best is None or w * 4 < best[0]:
        best = (w, dg, q)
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
PT = {lab(t): t['rec'] for t in R['tubes']}
CH = []
for c in ix['children']:
    r = rd(c['file'])
    CH.append((r['box']['cs'], r['box']['hs'], {lab(t): t['rec'] for t in list(r['roots'].values())[0]['tubes']}))
order = [lab(t) for t in R['tubes'] if lab(t) in set(ix['parent']['classes'])] + sorted(ix['trees'], key=lambda s: (KN[s[0]], int(s[1:])))
order.sort(key=lambda s: (KN[s[0]], int(s[1:])))
rows, wrows = ([], [])
for s in order:
    leaves = []

    def walk(T, lo, hi):
        if T is None or T[0] == 'leaf':
            if T is None:
                ci, hh, rec = (cs, hs, PT[s])
            else:
                ci, hh, rec = (CH[T[1]][0], CH[T[1]][1], CH[T[1]][2].get(s))
            if rec is None:
                stop('class %s has no tube in child %s' % (s, T))
            if [2 * int(x) for x in ci] != [x + y for x, y in zip(lo, hi)] or [2 * int(x) for x in hh] != [y - x for x, y in zip(lo, hi)]:
                stop('class %s: box of child %s is not the half' % (s, T))
            leaves.append(conv(rec, [int(x) for x in ci], [int(x) for x in hh]))
            return ['L', len(leaves) - 1]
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
        return ['N', ax, m, l, r]
    lo, hi = ([c - h for c, h in zip(cs, hs)], [c + h for c, h in zip(cs, hs)])
    T = walk(ix['trees'].get(s) if s not in ix['parent']['classes'] else None, lo, hi)
    (wrows if s[0] == 'W' else rows).append(dict(kind=s[0], cls=int(s[1:]), census=s, tree=T, leaves=leaves))
need = max((x['wd'] for c in rows + wrows for x in c['leaves']))
UT = {}
for k in range(40, 4, -1):
    if 1 << SC - k < need:
        continue
    rf = [1 << SC - k]
    keysU, g = RB.tubeOuts(ly, KU['YP'], KU['YO'], cenU, rf, ps, seedU)
    t = dict(kind=int(UR['kind']), cen=cenU, rad=rf, Y=YU, seed=seedU, atoms=list(UR.get('atoms', [])), keys=keysU)
    if g and RB.nzB(ly, cenU, rf, list(KU['nzI'])) and RB2.tubeBT(ly, KU, ps, t):
        UT[k] = t
    if len(UT) == 2 or (not UT and k < 6):
        break
if not UT:
    stop('no u-tube with radius >= %.3g (record radius %.3g)' % (need / ONE, rU0 / ONE))
ku = max(UT)
hull = []
for c in rows:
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
pairs, quads, nosep = ([], [], [])
n = len(rows)
for i in range(n):
    for j in range(i + 1, n):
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
mk = max((abs(h[0][0]) + abs(h[0][1]) + h[0][2] for h in hull))
out = dict(mr=2, src=tag, lab=ix['lab'], root=ix['root'], mode='NPG_' + ix['lab'], layout=dict(n=3, d=deg, SC=SC, nbits=184, name=lay), box=dict(cs=cs, hs=hs, c=ix['box']['c'], h=ix['box']['h'], lo=ix['box']['c'], hi=ix['box']['h']), uq=MR.UQ, uq_deg=best[1], rW=need, u_k=ku, utubes={str(k): dict(rad=UT[k]['rad'], rec=FE.enc_tube(ly, UT[k])) for k in UT}, hull=hull, pairs=pairs, quads=quads, nosep=nosep, xpairs=xpairs, xbad=xbad, classes=rows, wclasses=wrows, wW=wW, whull=whull, wbad=wbad, wold=wold)
op = gzip.open(OUT + '.tmp', 'wt', compresslevel=5) if OUT.endswith('.gz') else open(OUT + '.tmp', 'w')
with op as f:
    json.dump(out, f)
os.rename(OUT + '.tmp', OUT)
print('PREP_OK %s classes %d + %d W, tubes %d, trees %d, model degree %d error 2^%.1f, record u radius 2^%.1f, need 2^%.1f, new u radius 2^-%d, pairs %d quads %d hulls meet %d %s, apart tube by tube %s, open %s, W tubes %d, W pairs open %s, W pairs by polynomials %s, W cross max %.3f, %.1f s' % (tag, len(rows), len(wrows), sum((len(c['leaves']) for c in rows)), sum((len(c['leaves']) > 1 for c in rows)), best[1], math.log2(best[0] / ONE), math.log2(rU0 / ONE), math.log2(need / ONE), ku, len(pairs), len(quads), len(nosep), nosep[:6], xpairs[:6], xbad[:6], sum((len(c['leaves']) for c in wrows)), wbad, wold, mk / ONE * wW / ONE, time.time() - t0))
sys.exit(4 if xbad else 5 if wbad else 0)
