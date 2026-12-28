import json, math, os, sys
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__)); A = '@ROOT@/'; sys.path[:0] = [HERE] + [p for p in (A + 'p17/szb/hl', A + 'p17/szb/er', A + 'p17/szb/ev') if os.path.isdir(p)]
import er_twin_v1 as ER, irb_v2 as IB, jal_src2 as JS
Z, E7, E8, X1, EM, EB, T, q, zz, il, no0 = ER.Z, ER.E7, ER.E8, ER.X1, ER.EM, ER.EB, ER.T, ER.q, ER.zz, ER.il, ER.no0; m, sub, neg, reB, sqB, addB, dy = ER.m, ER.sub, ER.neg, ER.reB, ER.sqB, ER.addB, ER.dy
JH = json.load(open(next(p for p in (os.path.join(HERE, 'prog_PrgHL2.json'), A + 'p17/szb/hl/prog_PrgHL2.json') if os.path.exists(p)))); PH = {sg: [dict(slot=s['slot'], kind=s['kind'], x=s['x'] if s['kind'] == 'rcp' else EB.tr(s['x'], sg)) for s in JH['steps']] for sg in (1, -1)}; NH = JH['names']; ROWS = (0, 1, 2, 65, 67, 68, 69, 70, 4, 5, 17, 18, 27, 28, 29, 30, 31)
cj = lambda a: (a[0], a[1], -a[3], -a[2]); mx0 = lambda t: max(Fr(0), t); loSq = lambda a: mx0(max(a[0], -a[1])) ** 2 + mx0(max(a[2], -a[3])) ** 2
up = lambda x, b=20: dy(float(x) * (1 + 1e-9) + 1e-300, b, True)


def f0L(D, m0): K1 = D['uh'] / (3 * m0 ** 2); d0 = D['S3l'] - K1; return D['s3l'] - K1 * (D['S3h'] + 2 * m0 ** 3) + min(D['n0'] * d0, D['n1'] * d0)
def aL(D, L): return (1 + D['r0']) - D['rh1'] * L ** 2 / 3
def f1L(D, m0, L, g): K1 = D['uh'] / (3 * m0 ** 2); a = aL(D, L); e = a - 2 * max(D['rh0'] * g, D['rh1'] * g) / (3 * L); return D['S3l'] * a - K1 * (1 + D['r1']) + min(D['n0'] * e, D['n1'] * e)


def okH(D, Y, X1_, h, mp, L, mm):
    r0, r1 = D['r0'], D['r1']
    if not (X1_ >= 0 and h >= 0 and mp > 0 and sqB(addB(reB((1 + r0) * X1_, (1 + r1) * X1_), Y)) <= h ** 2): return False
    F1 = f1L(D, mp, Fr(1), h - (1 + r0) * X1_)
    if not (aL(D, Fr(1)) >= 0 and F1 >= 0 and f0L(D, mp) + F1 * (D['n0'] * X1_) > 0): return False
    if X1_ == 0: return True
    if not (mm > 0 and L > 0 and aL(D, L) >= 0): return False
    f0, G1, c = f0L(D, mm), f1L(D, mm, L, h + (1 + r1) * X1_), 1 - (L ** 2 - 2 / L) / 3
    return f0 > 0 and c >= 0 and (G1 >= 0 or G1 ** 2 < 4 * f0 * (r0 * c))


def okN0(D, m0): K1 = D['uh'] / (3 * m0 ** 2); return m0 > 0 and f0L(D, m0) > 0 and (1 + D['r0']) * (D['S3l'] + D['n0']) - K1 * (1 + D['r1']) >= 0
def okN(D, m0): I = D['I']; return okN0(D, m0) and (I[2] > 0 or I[3] < 0)


def rcq(S):
    c = complex((float(S[0]) + float(S[1])) / 2, (float(S[2]) + float(S[3])) / 2); lq = loSq(S)
    if lq <= 0 or c == 0: return None
    c = 1 / c; cr, ci = dy(c.real, 60), dy(c.imag, 60); E = sub(ER.one, m((cr, cr, ci, ci), S)); e = up(math.sqrt(float(sqB(E)) / float(lq)) * (1 + 1e-9), 30)
    return (cr, ci, e) if sqB(E) <= e ** 2 * lq else None


def jtest(R, n0, n1):
    P_, Q_, R_ = R[29], R[30], R[31]; S = addB(P_, cj(Q_)); c = rcq(S)
    if c is None or not (R_[0] > 0 or R_[1] < 0): return False, 'J: P + conj Q or Re R'
    A_, B_ = R[0], R[1]; iP = (c[0] - c[2], c[0] + c[2], c[1] - c[2], c[1] + c[2]); iR = (1 / (2 * R_[1]), 1 / (2 * R_[0]), Fr(0), Fr(0)); iS = (1 / (A_[1] + B_[1]), 1 / (A_[0] + B_[0]), Fr(0), Fr(0)); z = Fr(0)
    D = dict(A=(A_[0], A_[1], z, z), B=(B_[0], B_[1], z, z), n=(n0, n1, z, z), X=R[17], Z=R[18], e=R[4], f=R[5], P=P_, Q=Q_, R=R_, Y2=R[27], Y3=R[28], la=R[68], J=R[70], iP=iP, iR=iR, iS=iS); D = {k: IB.toP(v) for k, v in D.items()}; cI = IB.cI
    D.update(Xq=cI(D['Z']), Zq=cI(D['X']), eq=cI(D['f']), fq=cI(D['e']), Pq=cI(D['Q']), Qq=cI(D['P']), Rq=cI(D['R']), Y2q=cI(D['Y3']), Y3q=cI(D['Y2']), iQ=cI(D['iP']), Jq=cI(D['J']), laq=cI(D['la']))
    d = JS.evaluate(D, (IB.ad, IB.sb, IB.ml, IB.ng, IB.ON))['det4']; ok = d[0] > 0 or d[1] < 0 or d[2] > 0 or d[3] < 0
    return ok, (c if ok else 'J det %.3g..%.3g %.3g..%.3g' % tuple(x / IB.PP for x in d))


def findH(D, Y):
    S4 = float(D['S3l'] + D['n1']); y = math.sqrt(float(sqB(Y))); r = float(D['r1']); cs = lambda S: dy(S ** (1 / 3), 8) or Fr(1)
    for X_ in [0.] + [t * y / (1 + r) for t in (1., .5, .25, 2., .125, 4., .7, 1.4, .06, 8.)]:
        X_ = Fr(0) if X_ == 0 else dy(X_, 10); h = up(math.sqrt(float(sqB(addB(reB((1 + D['r0']) * X_, (1 + D['r1']) * X_), Y)))), 14); sc = S4 + (1 + r) * float(D['n1'] * X_)
        for mp in (cs(sc), cs(sc * 3)):
            if X_ == 0:
                if okH(D, Y, X_, h, mp, Fr(1), Fr(1)): return ('H', X_, h, mp, Fr(1), Fr(1))
                continue
            for L in (Fr(1), Fr(5, 4), Fr(3, 2), Fr(3, 4), Fr(2), Fr(9, 8)):
                for mm in (cs(S4), cs(sc)):
                    if okH(D, Y, X_, h, mp, L, mm): return ('H', X_, h, mp, L, mm)
    return None


def run(K, O, e9, sg):
    st = PH[sg]; ref = {i: Z.cen(K, z) for i, z in enumerate(e9)}
    try: Z.EL.run_pt(st, ref); gr = Z.GR.grade_lean(st, 9, ref, ix={i: 0 for i in range(9)}); kins, regof = Z.KC.compile_prog(gr['gsteps'], 9); rg, f, ff = Z.TW.run_kins(K, O, list(e9), [tuple(x) for x in kins])
    except Exception as ex: return 'run %r' % ex, None, None
    wt = lambda i: (lambda r: [abs(x) / max(1e-300, abs(r[0])) for x in r[1:]])(E7.lin3(K, O, rg, i))
    if not f: inv = {v: k for k, v in (regof.items() if isinstance(regof, dict) else enumerate(regof))}; return 'division %s' % next((n for n, k in NH.items() if k == inv.get(ff[2])), '?'), wt(ff[2]), None
    R, H = {}, {}
    for k in ROWS: r, H[k] = E8.rect(K, O, gr, regof, rg, k); R[k] = tuple(Fr(x) for x in r)
    return None, wt(regof[70]), dict(exl=[int(v) for v in gr['exlist']], shs=[int(x) for x in gr['shs']], rows=[(int(regof[k]),) + tuple(int(x) for x in H[k]) for k in ROWS], R=R)


def test(R):
    s = R[2]; n = R[67]
    if not (no0(R[65]) and no0(R[69])): return 'division nD / D53', None
    sl, sh = dy(float(s[0]) * (1 - 1e-12), 40), up(float(s[1]), 40)
    if s[1] <= 1 < sh: sh = Fr(1)
    if not (0 < sl <= s[0] and s[1] <= sh): return 's', None
    zr = dict(yl=0, yh=0, xl=0, xh=0, wl=0, wh=0)
    if n[2] > 0 or n[3] < 0 or n[1] <= 0: return None, dict(sl=sl, sh=sh, uh=Fr(0), T=zr, d=[], how='no real n')
    r0, r1 = sl ** 2, sh ** 2; T1 = X1.rootsT(r0, r1)
    if not X1.rtOK(T1, r0, r1): return 'roots', None
    J_, la = R[70], R[68]; q6 = sqB(la) ** 2 * sqB(J_) ** 3; uh = up(float(q6) ** (1 / 6), 24)
    if not q6 <= uh ** 6: uh = up(float(uh) * (1 + 1e-6), 24)
    if not q6 <= uh ** 6: return 'uh', None
    a, b = R[0], R[1]; D = dict(uh=uh, r0=r0, r1=r1, rh0=r0 / (1 + r0), rh1=r1 / (1 + r1), S3l=1 + a[0] + b[0], S3h=1 + a[1] + b[1], s3l=a[0] + b[0] + a[0] * b[0], n0=max(Fr(0), n[0]), n1=n[1], I=m(m(la, la), m(m(J_, J_), J_)))
    if a[0] < 0 or b[0] < 0: return 'masses', None
    o = []; jw = None
    for k in range(6):
        Y = X1.YOf(T1, r0, r1, k); w = None
        if k < 2:
            for m0 in (dy(float(D['S3l'] + D['n1']) ** (1 / 3), 8), dy((3 * float(D['S3l'] + D['n1'])) ** (1 / 3), 8)):
                if okN(D, m0): w = ('N', m0); break
        w = w or findH(D, Y); wj = ''
        if w is None and k < 2:
            jw = jw or jtest(R, D['n0'], D['n1'])
            for m0 in (dy(float(D['S3l'] + D['n1']) ** (1 / 3), 8), dy((3 * float(D['S3l'] + D['n1'])) ** (1 / 3), 8)):
                if jw[0] and okN0(D, m0): w = ('J', m0) + jw[1]; break
            wj = '' if jw[0] else jw[1]
        if w is None: return 'label %d u %.4g N %.2g..%.2g %s' % (k, float(uh), float(D['I'][2]), float(D['I'][3]), wj), None
        o.append(w)
    return None, dict(sl=sl, sh=sh, uh=uh, T=T1, d=o, how=''.join(w[0] for w in o))


def leaf(KM, K, O, env, path, sg):
    e9 = [T.ccast(KM, K, z) for z in env[:9]]; why, w, D = run(K, O, e9, sg)
    if why: return None, why, w
    why, t = test(D['R'])
    if why: return None, why, w
    rows = '[%s]' % ', '.join('(%s)' % ', '.join(zz(int(v)) for v in r) for r in D['rows'])
    return ['HL', '{ path := [%s], sl := %s, sh := %s, exL := %s, shs := %s, rows := %s, uh := %s, T := { %s }, d := [%s] }' % (', '.join('(%d, %s)' % (a, 'true' if u else 'false') for a, u in path), q(t['sl']), q(t['sh']), il(D['exl']), il(D['shs']), rows, q(t['uh']), ', '.join('%s := %s' % (k, q(Fr(t['T'][k]))) for k in ('yl', 'yh', 'xl', 'xh', 'wl', 'wh')),
        ', '.join('.%s %s' % (w_[0], ' '.join('(%s)' % q(x) for x in w_[1:])) for w_ in t['d']))], t['how'], w
