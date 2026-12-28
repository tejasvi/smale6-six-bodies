"""one of the programs behind write_sides.py; README.md says what they do"""
import ctypes, json, os, sys, time, collections
sys.argv = sys.argv + ['0'] if len(sys.argv) == 5 else sys.argv; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from dp14_v1 import *
lib = ctypes.CDLL(HERE + '/dpk_v1.so'); I32 = lambda v: (ctypes.c_int * len(v))(*v); DBL = lambda v: (ctypes.c_double * len(v))(*v); OPN = dict(add=0, sub=1, mul=2, neg=3, k=4, c=5, inv=6); NFO = [b for _, b, _ in P8.NF]; KNN, MAXD, MAXN, MD = (int(os.environ.get(k, d)) for k, d in (('KN', '3'), ('MAXD', '9'), ('MAXN', '1500'), ('MODE', '0'))) if os.environ.get('MODE', '0').isdigit() else (3, 9, 1500, 0)
def order(p):

    D_ = {r[0]: r for r in p.L}; need = lambda roots: (lambda S: S)(set())
    def clos(roots):
        S, st = set(), [r for r in roots if r in D_]
        while st:
            x = st.pop()
            if x in S: continue
            S.add(x); st += [y for y in D_[x][2:] if isinstance(y, str) and y in D_]
        return S
    A = p.A; outs = [A['Ab'], A['Y'], A['H']] + [A[b] for b in NFO] + [A['t'], A['En']]; S1 = clos([A['m']]); S2 = clos(outs + [A['m']] + [A[q] for q in A if q in ()]); L1 = [r for r in p.L if r[0] in S1]; L1 = [r for r in L1 if r[0] != A['m']] + [D_[A['m']]]; L2 = [r for r in p.L if r[0] in S2 and r[0] not in S1]; L = L1 + L2; reg = {n: i for i, n in enumerate(('s', 'c3', 'x') + tuple('X%d' % j for j in range(6)))}
    for k, r in enumerate(L): reg[r[0]] = 9 + k
    op, a, b, kr, ki = [], [], [], [], []
    for r in L:
        o = r[1]; op.append(OPN[o]); a.append(reg[r[2]] if o != 'c' else 0); b.append(reg[r[3]] if o in ('add', 'sub', 'mul') else 0); kr.append(float(r[3]) if o == 'k' else r[2] / 2. ** r[4] if o == 'c' else 0.); ki.append(r[3] / 2. ** r[4] if o == 'c' else 0.)
    return dict(n=len(L), op=op, a=a, b=b, kr=kr, ki=ki, rm=reg[A['m']], ro=[reg[o] for o in outs], L=L, reg=reg, n1=len(L1), w=[reg[A[q]] for q in ('D1', 'D2', 'D3', 'be', 'e1', 'f', 'm', 'H', 'v2', 'V5') if A[q] in reg])
def names(p, od): return {od['reg'][v]: k for k, v in p.A.items() if v in od['reg']}
def tree(P, rad12, box, ods, deg, mode, dp, maxd=None, maxn=None):
    ms = M.monos(dp); cf = [float(P[l][q].get(t, 0)) / U for l in range(6) for q in (0, 1) for t in ms]; off, o = [], 0
    for d in ods: off.append(o); o += d['n']
    cat = lambda k: [v for d in ods for v in d[k]]; tr = (ctypes.c_int * 20000)(); inf = (ctypes.c_int * 16)(); di = (ctypes.c_double * 32)(); ok = lib.dpk_tree(deg, dp, DBL(cf), DBL([r / U * 1.0000001 for r in rad12]), DBL([float(v) / U for b in box for v in b]), len(ods), I32([d['n'] for d in ods]), I32(off), I32(cat('op')), I32(cat('a')), I32(cat('b')), DBL(cat('kr')), DBL(cat('ki')), I32([d['rm'] for d in ods]), I32(cat('ro')), I32([len(d['w']) for d in ods]), I32([v for d in ods for v in d['w'] + [0] * (16 - len(d['w']))]), KNN, maxd or MAXD, maxn or MAXN, mode, tr, 20000, inf, di); return ok, list(tr[:inf[4]]), list(inf), list(di)
def cert12(ch, box, z):
    Q = cert(ch, box, z)
    return Q
def side15(j):
    tb, sd, ch, seg = j; t0 = time.time(); pol, rin, box = G.parse(open(seg).read()); c = dict(TW.chart(ch), ch=ch); x = [complex(pol[l][0][(0, 0, 0)], pol[l][1][(0, 0, 0)]) / U for l in range(6)]; box = [tuple(b) for b in box]; key = ch[ch.index('E', 7):].replace('V1', '') if 'E2' in ch or 'Em' in ch else ch; fl = os.environ['FLG'].split(',') if os.environ.get('FLG') else FL.get(key, ('6M', '7M', '2M', '4M'))
    r = dict(tube=tb, side=sd, chart=ch, fl=fl); r['s'] = [float(box[0][0]) / U, float(box[0][1]) / U]; Q = cert(ch, box, x); r['tc'] = round(time.time() - t0, 2)
    if not Q['ok']: return dict(r, ok=0, why='NOCERT ' + Q['why'], inf=[0] * 16, sec=0)
    r['prm'] = str(Q['prm']); r['rel'] = ['%.0e' % (Q['rin'][l] / U / max(1e-30, abs(Q['x0'][l]))) for l in range(6)]; ps = [build13(c, sd == 'B', f) for f in fl]; ods = [order(p) for p in ps]; t1 = time.time(); rr = Q['rin12'] if 'rin12' in Q else [v / 2 for v in Q['rin']] * 2; ok, tr, inf, di = tree(Q['P'], rr, box, ods, DEG, MD, Q['prm'][0]); r.update(ok=ok, inf=inf, lost=di[0], room=di[1], sec=round(time.time() - t1, 3), n=ods[0]['n'], n1=ods[0]['n1'])
    if not ok: r['why'] = names(ps[0], ods[0]).get(inf[9], str(inf[9])) + ' x%d' % inf[10]
    return r
if __name__ == '__main__':
    import multiprocessing as mp
    SG, SF, OUT, NP = sys.argv[1:5]; J = [(w[0], w[1], w[2], '%s/%s.lean' % (SG, w[0])) for w in (l.rstrip('\n').split('\t') for l in open(SF)) if os.path.exists('%s/%s.lean' % (SG, w[0]))]; g = collections.defaultdict(list)
    with mp.get_context('fork').Pool(int(NP)) as p, open(OUT, 'w') as o:
        for r in p.imap_unordered(side15, J, 1): g[r['chart']].append(r); o.write(json.dumps(r) + '\n')
    tot = [0] * 5; q_ = lambda v, a: sorted(v)[min(len(v) - 1, int(a * len(v)))] if v else 0
    for c, L in sorted(g.items(), key=lambda x: -len(x[1])):
        cl = [r for r in L if r['ok']]; nS, nE = [r['inf'][1] for r in cl], [r['inf'][2] for r in cl]; tot = [tot[0] + len(cl), tot[1] + len(L), tot[2] + sum(nS), tot[3] + sum(nE), tot[4] + sum(r['sec'] for r in L)]
        print('%-34s %3d closed %3d | sign leaves med %d 90%% %d max %d, full leaves med %d 90%% %d max %d | room %.1f | open: %s | n %s/%s cert %.1f tree %.2f' % (c, len(L), len(cl), q_(nS, .5), q_(nS, .9), max(nS, default=0), q_(nE, .5), q_(nE, .9), max(nE, default=0), min([r['room'] for r in cl], default=0), [(r['tube'][3:], r['side'], r['why'], 'lost %.2g' % r.get('lost', 1), r['inf'][11:14]) for r in L if not r['ok']][:4], L[0].get('n1'), L[0].get('n'), sum(r['tc'] for r in L) / len(L), sum(r['sec'] for r in L) / len(L)))
    print('ALL closed %d of %d, sign leaves %d, full leaves %d, tree seconds %.0f' % tuple(tot))
