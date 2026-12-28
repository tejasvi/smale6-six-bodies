import sys, os
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H); sys.dont_write_bytecode = True
from c0_w3 import *
import importlib.util
LC = TF.LC; _sp = importlib.util.spec_from_file_location('hg1', os.path.join(LC, 'corner_hg_v1.py')); HG = importlib.util.module_from_spec(_sp); _sp.loader.exec_module(HG)
CH = dict(R2=dict(p0=(1, 0, 0), p1=(0, 3, 0), th=(2, 8, 1)), R2p=dict(p0=(1, 0, 0), p1=(0, 1, 0), th=(2, 0, 1)), R1e=dict(p0=(1, 0, 1), p1=(0, 1, 0), th=(0, 0, 2)), R1q=dict(p0=(1, 0, 1), p1=(0, 3, 0), th=(0, 0, 2)), R1w=dict(p0=(1, 0, 0), p1=(0, 3, 3), th=(0, 0, 8)), P=dict(p0=(1, 0, 0), p1=(0, 1, 0), th=(0, 0, 1)), A3=dict(p0=(1, 0, 0), p1=(0, 3, 9), th=(0, 8, 4)), B3=dict(p0=(1, 0, 0), p1=(0, 9, 3), th=(0, 4, 0)))
class Fm:
    pass
def conv(m): x = m.x if isinstance(m, M) else m; return HG.MQ(x.e, HG.XG.GQ(x.g.o, x.g.a, x.g.b, x.g.r))
def convG(g): return HG.XG.GQ(g.o, g.a, g.b, g.r)
_kK = HG.kKr
def energy(E, O, U, Cd, td, sd, cls, Ts, kf=None):

    E2 = HG.KT.EV(E.l, E.h, convG(E.F1), convG(E.F2), convG(E.F3), convG(E.G3)); o = [conv(z) for z in O]; u, c, t = conv(U), conv(Cd), conv(td)
    try: n = HG.base_nodes(E2, o, u, c, t, sd, cls)
    except HG.Fail as e: return (None, 'block ' + str(e))
    HG.kKr = _kK if kf is None else (lambda *a: conv(kf))
    why = ''
    for T0 in Ts:
        try: r = HG.piece(E2, o, u, n, T0)
        except HG.Fail as e: why = str(e); continue
        if r[1]['md'] == 'S': return ('S', None, r)
        return ('H', T0, r)
    return (None, why)
DIRS = [(1024, 0)] + [(round(1024 * math.cos(2 * math.pi * k / 48)), round(1024 * math.sin(2 * math.pi * k / 48))) for k in range(1, 48)]
def hp(g, d):

    c = [(d[0] * x - d[1] * y) for x, y in zip(g.a, g.b)]; return (c[0] - sum(abs(z) for z in c[1:]) - math.hypot(*d) * g.r) / (math.hypot(*d) * (g.U() + g.r))
def cubeprep(Z, A, E, td):

    M.E = E; one = W(1); it = M(KT.IQ) * td; U = W(2) * inv(one - it); a2j = Z['al2'] * A['j']; R0 = (W(9) * (Z['Yr'] * U)) * a2j; R1 = (W(9) * (Z['fY'] * Z['Wt'])) * a2j; V3, T2 = Z['V3'], Z['T2']; c3 = lambda z: (z * z) * z
    Ps = [V3 * c3(R0), (V3 * (R0 * R0)) * R1, (V3 * R0) * (R1 * R1), V3 * c3(R1), c3(T2)]; return [[hp(P.x.g, d) for P in Ps] for d in DIRS]
def rules(Z, A, E, td):

    h = [z / 2 ** 30 for z in E.h]; l = [z / 2 ** 30 for z in E.l]; up = {}; lo = {}; ex = {}
    M.E = E; one = W(1); it_ = M(KT.IQ) * td; U_ = W(2) * inv(one - it_); a2j_ = Z['al2'] * A['j']; Z = dict(Z); Z['T0'] = Z['b'] * ((W(9) * (Z['Yr'] * U_)) * a2j_); T1b = Z['b'] * ((W(9) * (Z['fY'] * Z['Wt'])) * a2j_)
    if sum(rad(T1b)) < sum(rad(Z['T1'])): Z['T1'] = T1b
    for k in ('b', 'V3', 'V4', 'T0', 'T1', 'T2', 'T3'):
        g = Z[k].x.g; c = math.hypot(g.a[0], g.b[0]) / Dn; r = (g.linL() + g.linQ() + g.r) / Dn; up[k] = c + r; lo[k] = c - r; ex[k] = Z[k].x.e
    def sup(e):
        r = 1.
        for q in range(3):
            if e[q] > 0: r *= h[q] ** e[q]
            elif e[q] < 0:
                if l[q] <= 0: return math.inf
                r *= l[q] ** e[q]
        return r
    A_ = lambda *v: tuple(sum(c * z[q] for c, z in v) for q in range(3)); HPS = cubeprep(Z, A, E, td)
    def dom(big, n, small, X):

        if lo[big] <= 0: return 0.
        s_ = 0.
        for k, m, p in small:
            s_ += up[k] ** p * X[1] ** (m - n) * sup(A_((p, ex[k]), (m - n, X[0]), (-1, ex[big])))
        return lo[big] / s_ if s_ else 1e9
    def start(X):
        r = []
        if lo['b'] > 0:
            s_ = up['V3'] * X[1] ** 3 * sup(A_((1, ex['V3']), (3, X[0]), (-3, ex['b']))) + up['V4'] * X[1] ** 4 * sup(A_((1, ex['V4']), (4, X[0]), (-3, ex['b']))); r.append((lo['b'] ** 3 / s_ if s_ else 1e9, 'b'))
        if lo['V3'] > 0 and lo['T2'] > 0:
            e0 = up['V4'] * X[1] / lo['V3'] * sup(A_((1, ex['V4']), (1, X[0]), (-1, ex['V3']))); tau = up['T3'] * X[1] / lo['T2'] * sup(A_((1, ex['T3']), (1, X[0]), (-1, ex['T2'])))
            if e0 < 1 and tau < .5: er = [e0] * 4 + [(1 + tau) ** 3 - 1]; m = max(min(a - b for a, b in zip(v, er)) for v in HPS); r.append((1 + m, 'c'))
        return max(r) if r else (0., '-')
    def end(X): return max((dom('V4', 4, (('V3', 3, 1), ('b', 0, 3)), X), 'V4'), (dom('T3', 3, (('T2', 2, 1), ('T1', 1, 1), ('T0', 0, 1)), X), 'T3'))

    def mid(X, Y):
        if lo['T2'] <= 0: return 0.
        s_ = up['T0'] * X[1] ** -2 * sup(A_((1, ex['T0']), (-2, X[0]), (-1, ex['T2']))) + up['T1'] / X[1] * sup(A_((1, ex['T1']), (-1, X[0]), (-1, ex['T2']))) + up['T3'] * Y[1] * sup(A_((1, ex['T3']), (1, Y[0]), (-1, ex['T2']))); return lo['T2'] / s_ if s_ else 1e9
    cand = [A_((1, ex['V3']), (-1, ex['V4'])), A_((1, ex['T2']), (-1, ex['T3']))]; q4 = A_((3, ex['b']), (-1, ex['V4'])); q3 = A_((3, ex['b']), (-1, ex['V3']))
    rdv = lambda q, n: tuple(z // n if z % n == 0 else round(z / n) if l[i] > 0 else None for i, z in enumerate(q))
    for q, n in ((q4, 4), (q3, 3)):
        r_ = rdv(q, n)
        if None not in r_: cand.append(r_)
    q2 = A_((1, ex['T1']), (-1, ex['T3']))
    r_ = rdv(q2, 2)
    if None not in r_: cand.append(r_)
    best = (0., 'none'); grid = [2. ** (k / 2) for k in range(-16, 17)]; base = {}
    for e in set(cand):

        c0 = [lo['V3'] / up['V4'] if lo['V3'] > 0 else 1., (max(up['b'], 1e-300) ** 3 / max(up['V4'], 1e-300)) ** .25, up['T2'] / max(up['T3'], 1e-300)]
        for cc in c0:
            for g in grid:
                X = (e, cc * g); a = start(X)
                if a[0] < 1.01: continue
                b = end(X); m = min(a[0], b[0])
                if m > best[0]: best = (m, 'X1 %s %.3g %s/%s' % (e, X[1], a[1], b[1]))
                for e2 in set(cand):
                    for c2 in c0:
                        for g2 in grid[::2]:
                            Y = (e2, c2 * g2)
                            mm = mid(X, Y)
                            if mm < max(best[0], 1.01): continue
                            b2 = end(Y); m = min(a[0], mm, b2[0])
                            if m > best[0]: best = (m, 'X1 %s %.3g X2 %s %.3g %s/T2/%s' % (e, X[1], e2, Y[1], a[1], b2[1]))
        if best[0] > 1.05: break
    return best
def cubetest(Z, A, E, td, Th, T0):

    M.E = E; one = W(1); it = M(KT.IQ) * td; U = W(2) * inv(one - it); a2j = Z['al2'] * A['j']; R0 = (W(9) * (Z['Yr'] * U)) * a2j; R1 = (W(9) * (Z['fY'] * Z['Wt'])) * a2j; V3, V4, T2, T3 = Z['V3'], Z['V4'], Z['T2'], Z['T3']; h = [z / 2 ** 30 for z in E.h]; l = [z / 2 ** 30 for z in E.l]
    def sup(e):
        r = 1.
        for q in range(3):
            if e[q] > 0: r *= h[q] ** e[q]
            elif e[q] < 0:
                if l[q] <= 0: return math.inf
                r *= l[q] ** e[q]
        return r
    up = lambda m: (m.x.g.U() + m.x.g.r) / Dn; lo = lambda m: XG.lQ(m.x.g); eX = tuple(2 * z for z in Th.x.e); cX = float(T0) * up(Th) ** 2; sb_ = lambda *v: tuple(sum(c * z[q] for c, z in v) for q in range(3)); l3, l2 = float(lo(V3)), float(lo(T2)); l3, l2 = (z if z < 1e6 else z / Dn for z in (l3, l2))
    if l3 <= 0 or l2 <= 0: return -9., 'lower V3 %.2g T2 %.2g' % (l3, l2)
    e0 = up(V4) * cX / l3 * sup(sb_((1, V4.x.e), (1, eX), (-1, V3.x.e))); tau = up(T3) * cX / l2 * sup(sb_((1, T3.x.e), (1, eX), (-1, T2.x.e))); et = (1 + tau) ** 3 - 1; c3 = lambda z: (z * z) * z; Ps = [V3 * c3(R0), (V3 * (R0 * R0)) * R1, (V3 * R0) * (R1 * R1), V3 * c3(R1), c3(T2)]; er = [e0] * 4 + [et]; best = None
    for d in DIRS:
        v = [hp(P.x.g, d) - e for P, e in zip(Ps, er)]; m = min(v)
        if best is None or m > best[0]: best = (m, d, v)
    rr = lambda m: '%.2g' % (sum(rad(m))); return best[0], 'e0 %.2g tau %.2g hp %s | R0 %s R1 %s V3 %s T2 %s' % (e0, tau, ' '.join('%.2f' % z for z in best[2]), rr(R0), rr(R1), rr(V3), rr(T2))
def capways(J, Th, T0):

    E, F = J['E'], J['forms']; lo = {k: float(P3.M.lowA(F[k]['g'])) for k in F}; up = {k: float(P3.M.upA(F[k]['g'])) for k in F}; ex = {k: (F[k]['i'], F[k]['j'], F[k]['k']) for k in F}; h = [E['h%d' % q] / 2 ** 30 for q in (1, 2, 3)]; l = [E['l%d' % q] / 2 ** 30 for q in (1, 2, 3)]
    def sup(e):
        r = 1.
        for q in range(3):
            if e[q] > 0: r *= h[q] ** e[q]
            elif e[q] < 0:
                if l[q] <= 0: return math.inf
                r *= l[q] ** e[q]
        return r
    A = lambda *v: tuple(sum(c * z[q] for c, z in v) for q in range(3)); eX = tuple(2 * z for z in Th.x.e); cX = float(T0) * ((Th.x.g.linL() + Th.x.g.linQ() + Th.x.g.r + abs(Th.x.g.a[0])) / Dn) ** 2; b, V3, V4, T0f, T1, T2, T3 = (ex[k] for k in ('bF', 'V3F', 'V4F', 'T0F', 'T1F', 'T2F', 'T3F')); R0, R1 = ex['R0F'], ex['R1F']; res = []
    if lo['bF'] > 0:
        d = up['V3F'] * cX ** 3 * sup(A((1, V3), (3, eX), (-3, b))) + up['V4F'] * cX ** 4 * sup(A((1, V4), (4, eX), (-3, b))); res.append(('B', lo['bF'] ** 3 / d if d else 1e9))
    if lo['T0F'] > 0:
        d = up['T1F'] * cX * sup(A((1, T1), (1, eX), (-1, T0f))) + up['T2F'] * cX ** 2 * sup(A((1, T2), (2, eX), (-1, T0f))) + up['T3F'] * cX ** 3 * sup(A((1, T3), (3, eX), (-1, T0f))); res.append(('T', lo['T0F'] / d if d else 1e9))
    if res and max(res, key=lambda r: r[1])[1] > 1.02: return max(res, key=lambda r: r[1])
    g4 = up['V4F'] * cX * sup(A((1, V4), (1, eX), (-1, V3))); gap = lo['V3F'] - g4
    if gap > 0:
        for d in itertools.product((0, 1), repeat=3):
            if lo['T0F'] > 0:
                e3 = A((3, b), (-1, V3)); e2 = tuple(e3[q] // 3 + d[q] for q in range(3)); s1 = sup(A((1, e3), (-3, e2)))
                if not math.isinf(s1):
                    z = (up['bF'] ** 3 * s1 / gap) ** (1 / 3) * 1.01; dd = up['T1F'] * z * sup(A((1, T1), (1, e2), (-1, T0f))) + up['T2F'] * z * z * sup(A((1, T2), (2, e2), (-1, T0f))) + up['T3F'] * z ** 3 * sup(A((1, T3), (3, e2), (-1, T0f))); res.append(('D', lo['T0F'] / dd if dd else 1e9))
            if lo['R0F'] > 0:
                ek = tuple(-(V3[q] // 3) - d[q] for q in range(3)); s1 = sup(A((-1, V3), (-3, ek)))
                if not math.isinf(s1):
                    z = (s1 / gap) ** (1 / 3) * 1.01; bb = up['bF']; dd = bb * (up['R1F'] * z * sup(A((1, R1), (1, ek), (1, b), (-1, R0))) + up['T2F'] * z * z * sup(A((1, T2), (2, ek), (1, b), (-1, R0))) + up['T3F'] * z ** 3 * bb * sup(A((1, T3), (3, ek), (2, b), (-1, R0)))); res.append(('V', lo['R0F'] / dd if dd else 1e9))

                    dw = up['R1F'] * cX * sup(A((1, R1), (1, eX), (-1, R0))) + up['T2F'] * z * cX * sup(A((1, T2), (1, ek), (1, eX), (-1, R0))) + up['T3F'] * z * cX ** 2 * sup(A((1, T3), (1, ek), (2, eX), (-1, R0))); res.append(('W', lo['R0F'] / dw if dw else 1e9))
    if not res: return (None, 0., 'no lower bound b %.2f T0 %.2f R0 %.2f gap %.2g' % tuple([1 - lo[k] / up[k] if up[k] else 9 for k in ('bF', 'T0F', 'R0F')] + [gap]))
    r = max(res, key=lambda r: r[1]); return r if r[1] > 1.02 else (None, r[1], ' '.join('%s %.2g' % z for z in sorted(res, key=lambda r: -r[1])[:4]))
def test4(st, sp, S, ref=0, Ts=None, gen=True, full=True, allz=False):
    try: r0 = own0(st, sp, S, 0)
    except EN.Fail as e: return dict(ok=False, kind='-', why='block %.3g' % getattr(e, 'rel', -1), meas=9.)
    if r0 is None: return dict(ok=True, kind='empty', why='', meas=0.)
    X, U, O0, Cd, td, E, rho2, rho3, R5, Jm = r0; Ow = own0.O; ph = mrange(sp['p0'], S)[1]
    if Ts is None: Ts = [Fr(max(1, round(float(ph) * k * 64)), 64) for k in (4, 5, 6, 8, 12, 20)]
    en = energy(E, Ow, U, Cd, td, st[4], st[5], [])
    g5 = [m.x.g for m in (R5,)]
    if any(HG.reNeg(a, c, convG(g)) for g in g5 for a, c in ((0, 1), (0, -1), (1, 0))): return dict(ok=True, kind='S', why='', meas=0.)
    E00, U00, Cd00, td00 = E, U, Cd, td
    if ref:
        try: X, U, O0, Cd, td, E, rho2, rho3, R5, Jm = own0(st, sp, S, ref)
        except EN.Fail as e: return dict(ok=False, kind='-', why='ref block', meas=9.)
    env = C.block2(X, rho2, rho3, R5, Jm); best = None; wb = None
    for f, b in ('31', '32', '21', '12'):
        try: n, P_ = C.netw(env, f, b)
        except EN.Fail as e: r_ = getattr(e, 'rel', 50.); wb = r_ if wb is None else min(wb, r_); continue
        s = max(rad(n['Q'])[0], rad(n['C0'])[0])
        if best is None or s < best[0]: best = (s, f, b, n, P_)
    if best is None: return dict(ok=False, kind='-', why='no network %.3g' % (wb or -1), meas=8.)
    _, f, b, n, P_ = best
    if any(HG.reNeg(a, c, convG(env['r5'].x.g)) for a, c in ((0, 1), (0, -1), (1, 0))): return dict(ok=True, kind='S2', why='', meas=0.)
    en = energy(E00, Ow, U00, Cd00, td00, st[4], st[5], Ts, W(3) * n['Q'])
    A = dict({k: env[k] for k in D2.FA if k in env}, C0=n['C0'], Q=n['Q'], **P_); ep, ep3, chs = C.CL['mix2']; M.E = E
    if not mok(A['r5'].x): return dict(ok=False, kind='-', why='m5 %.3g' % sum(rad(A['r5'])), meas=7., en=en[:2])
    ways = []; why = []; meas = 0.; FO = {}
    for sb, sc in chs:
        try: LB = LL.Lab(E, td)
        except EN.Fail as e: return dict(ok=False, kind='-', why='theta', meas=7.)
        for zi in range(3):
            for pos in (True, False):
                nm = 'z%d%s' % (zi, '+' if pos else '-')
                try: L = dict(R3=LB.R3, ep=W(ep), ep3=W(ep3), sb=W(sb), sc=W(sc), al=LB.al(zi, pos), ze=LB.ze(zi), rK=LB.rK); Z = C.ev(D2.DA, dict(A, **L)); Z['R'] = -(Z['m1'] * ((Z['r5'] * Z['cc']) * ((Z['om'] * (Z['GA'] - Z['GB'])) * (Z['Wt2'] * inv(W(1) + Z['rK'])))))
                except EN.Fail as e: ways.append('x'); why.append(nm + ' inverse %.3g' % getattr(e, 'rel', -1)); meas = max(meas, 6.); continue
                a2j = Z['al2'] * A['j']; J = dict(E=dict(l1=E.l[0], h1=E.h[0], l2=E.l[1], h2=E.h[1], l3=E.l[2], h3=E.h[2]), forms=dict(bF=js(Z['b']), V3F=js(Z['V3']), V4F=js(Z['V4']), T0F=js(Z['T0']), T1F=js(Z['T1']), T2F=js(Z['T2']), T3F=js(Z['T3']), RF=js(Z['R']), R0F=js((9 * (Z['Yr'] * Z['U'])) * a2j), R1F=js((9 * (Z['fY'] * Z['Wt'])) * a2j)))
                if allz: FO[nm] = {k: (tuple(Z[k].x.e), abs(complex(Z[k].x.g.a[0], Z[k].x.g.b[0])) / Dn, (Z[k].x.g.linL() + Z[k].x.g.linQ()) / Dn, Z[k].x.g.r / Dn) for k in ('b', 'V3', 'V4', 'T0', 'T1', 'T2', 'T3', 'R', 'V', 'U', 'Yr', 'fY', 'S', 'GA', 'GB')}
                cw = (None, 0., 'no energy ' + str(en[1]))
                if en[0] == 'H':
                    ct = cubetest(Z, A, E, td, LB.Th, en[1])
                    if ct[0] > .01: ways.append('c'); mn = min(globals().get('MN', 9), ct[0]); continue
                    cw = capways(J, LB.Th, en[1])
                    if not cw[0]: cw = (None, cw[1], 'CUBE %.2g %s' % ct)
                if cw[0]: ways.append(cw[0].lower()); continue
                if full:
                    ru = rules(Z, A, E, td)
                    if ru[0] > 1.01: ways.append('r'); FO.setdefault('rules', []).append(nm + ' ' + ru[1] + ' %.3g' % ru[0]); continue
                    cw = (cw[0], cw[1], 'rule %.2g ' % ru[0] + ru[1] + ' ' + cw[2])
                    r_ = choose3(J)
                    if r_['ok']: ways.append('E'); continue
                    if gen:
                        try: g_ = GT.general(J)
                        except Exception as e_: g_ = dict(ok=False, why='exc')
                        if g_['ok']: ways.append('G'); continue
                ways.append('x'); why.append(nm + ' cap ' + cw[2] + (' | ' + r_['why'] if full else '')); meas = max(meas, 1 / max(cw[1], 1e-3) if cw[1] else 5.)
    ok = 'x' not in ways; return dict(ok=ok, kind='L', T0=en[1] if en[0] == 'H' else None, ways=''.join(ways), why='; '.join(why), meas=0. if ok else min(meas, 6.), fb=f + b, forms=FO)
