"""low.py: the certificate of a box near the lower edge n1 = 0 of the end chart: 72 solutions in the chart A (x0 = t, x1 = g), 18 solutions Mm in the chart tt, 18 solutions Mp in the charts st and tr.
Box: x0 = c0 + h0 X, x1 = c1 + h1 Y, |X|, |Y| <= 1.  The values that depend on the parameters only are computed in stages (certified steps, then named values).
Chart tr has a test of first order for Mp: at t = 0 the quantity N5 conj(N3) is real; the test asks for the imaginary part of its slope in t^2."""
import end_kit as EK
import low_a as A
import low_m as M
from far import SVC2
mp = EK.mp; TK = EK.TK; P = EK.P; K = EK.K; ONE = EK.ONE; V = EK.V; _e = EK._e; fx = EK.fx; cst = EK.cst; add = EK.add; sub = EK.sub; neg = EK.neg; W3 = EK.W3
SVN = ['s', 'v', 'u12', 'u13', 'u23', 'D12', 'D13', 'D23', 'N3h']; poly = EK.ex_of_poly
def maxvar(t): return t[1] if t[0] == 'v' else -1 if t[0] == 'c' else max([maxvar(x) for x in t[1:] if isinstance(x, tuple)])
class SB:
    """stage builder: environment indices from n0; steps and named values; a value that uses a value of its own stage opens a new stage"""
    def __init__(s, n0): s.n = n0; s.st = []; s.names = {}; s.vstart = None
    def _new(s): s.st.append(([], [])); s.sstart = s.n; s.vstart = None
    def step(s, nm, kind, R):
        if not s.st or s.st[-1][1]: s._new()
        s.st[-1][0].append((kind, R)); s.names[nm] = s.n; s.n += 1; return V(s.n - 1)
    def val(s, nm, R):
        if not s.st or (s.vstart is not None and maxvar(R.t) >= s.vstart): s._new()
        if s.vstart is None: s.vstart = s.n
        s.st[-1][1].append(R); s.names[nm] = s.n; s.n += 1; return V(s.n - 1)
class Chart: pass
def horner(pd, T, G): return poly(pd, T, G)
def chartA():
    c = Chart(); c.name = 'A'; b = SB(5); t, g, ii, om, om2 = (V(i) for i in range(5)); v = b.val; st = b.step
    t2 = v('t2', t * t); G = v('G', g * g); T = v('T', t2 * t2); a2 = v('a2', 1 - T + ii * g * t2); n1 = v('n1', horner(EK.PN1, T, G)); n2 = v('n2', horner(EK.PN2, T, G)); qq = v('qq', horner(EK.PQQ, T, G)); Xn = v('Xn', horner(A.PXN, T, G)); Xj = v('Xj', horner(A.PXJ, T, G))
    ma2 = v('ma2', t2 - ii * g); A2 = v('A2', a2 * a2); rad3 = v('rad3', (1 - T) * G * qq * qq); eh = v('eh', ma2 * (1 + a2))
    n3 = st('n3', 'cbrt', rad3); in2 = st('in2', 'inv', n2); iA2 = st('iA2', 'inv', A2); iden = st('iden', 'inv', n1 * a2 + n2); in3 = st('in3', 'inv', n3); iS = st('iS', 'inv', n1 + n2 + n3); iD = st('iD', 'inv', n3 * n3 + n3 * (n1 + n2) + (n1 + n2) * (n1 + n2))
    ka = v('ka', n3 * in2); nu = v('nu', n1 * in2); A3 = v('A3', -((n1 + n2 * A2) * in3)); a3 = v('a3', -((n3 * a2) * iden)); e3 = v('e3', (t2 * n1 * Xj * iD + n2 * eh) * in3); w1 = v('w1', n1 * iS); w2 = v('w2', n2 * iS); w3 = v('w3', n3 * iS)
    r3 = st('r3', 'rsqrt', A3); ik = st('ik', 'inv', ka * ka + ka + 1)
    vU = v('vU', A3 * r3); ep = v('ep', (t2 * n2 * Xj * iD - Xn * in2 * ik * eh) * in3); q1 = v('q1', -(A3 * iD * Xj))
    Psh = v('Psh', 3 * q1 + e3 * (-3 * e3 - 6 * eh + t2 * (e3 * e3 + 6 * e3 * eh + 3 * eh * eh) - T * (2 * e3 * e3 * eh + 3 * e3 * eh * eh) + t2 * T * e3 * e3 * eh * eh) + ep * (-3 * (e3 + eh) + t2 * (e3 * e3 + e3 * eh + eh * eh)))
    c.names = A.NAMES; o = dict(t=t, t2=t2, t3=t * t2, t4=T, t6=t2 * T, a2=a2, A2=A2, eh=eh, nu=nu, ka=ka, w1=w1, w2=w2, w3=w3, A3=A3, a3=a3, iA2=iA2, vUp=vU, vUm=-vU, om=om, om2=om2, ma2=ma2, Psh=Psh, ep=ep)
    c.sb = b; c.out = [o[n] for n in c.names]; c.pos = [b.names['n3']]; c.s1 = 0; c.s2 = c.names.index('nu'); B = {n: V(i + 1) for i, n in enumerate(c.names)}
    c.bsv = [(B['a2'], 0, 0), (B['a3'], 0, 0), (B['A2'], 0, 0), (B['A3'], 0, 0), (B['w2'], 0, 1), (B['w2'], 0, 0), (B['w3'], 0, 0), (B['eh'], 2, 0), (1 - B['A3'], 0, 0)]; c.progs = {}; c.grp = {}
    for n in A.CLASSES:
        p = A.PROGS[n]; q0 = p['q0']; s = q0['s'][0]; vx = p['vex']; ent = lambda q: [q[k] for k in SVN[:8]] + [q0['N3h']]
        c.progs[n] = dict(steps=p['steps'], F=p['F'], rot=p['rot'], sv0=ent(q0) + [(B['w1'] * s ** 2 + B['w2'] * vx ** 2 + B['w3'] * (s ** 2 * vx ** 2), 0, 0)], comps=[s, vx] + [p['comps'][k] for k in p['comps'] if k != 's'], fo=None)
        c.grp[n] = 0 if n[:2] == 'V0' else 1 if n[0] == 'U' else 2
    return c
def baseM(ch):
    b = SB(5); x0, x1, ii, om, om2 = (V(i) for i in range(5)); v = b.val; st = b.step
    tE, tauE = (x0, x1) if ch == 'tt' else (x0 * x1, x1) if ch == 'st' else (x0, x0 * x1)
    t = v('t', tE); tau = v('tau', tauE); t2 = v('t2', t * t); tau2 = v('tau2', tau * tau); T = v('T', t2 * t2); tau3 = v('tau3', tau2 * tau); bb = v('bb', 2 - 4 * T + 2 * T * T); cp = v('cp', 3 - 6 * T + 4 * T * T - T * T * T + tau3); disc = v('disc', bb * bb + 4 * T * cp)
    r = st('r', 'rsqrt', disc); den = v('den', bb + disc * r); ib = st('ib', 'inv', den); G = v('G', 2 * cp * ib); rg = st('rg', 'rsqrt', G); g = v('g', G * rg)
    n2 = v('n2', horner(EK.PN2, T, G)); qq = v('qq', horner(EK.PQQ, T, G)); a2 = v('a2', 1 - T + ii * g * t2); A2 = v('A2', a2 * a2); rad3 = v('rad3', (1 - T) * G * qq * qq); eh = v('eh', (t2 - ii * g) * (1 + a2))
    n3 = st('n3', 'cbrt', rad3); iA2 = st('iA2', 'inv', A2); in3 = st('in3', 'inv', n3); iS = st('iS', 'inv', tau3 + n2 + n3); iden = st('iden', 'inv', tau3 * a2 + n2); A3 = v('A3', -((tau3 + n2 * A2) * in3)); a3 = v('a3', -((n3 * a2) * iden)); rA = st('rA', 'rsqrt', A2 * A3); sM = v('sM', A3 * rA)
    o = dict(x0=x0, x1=x1, t2=t2, t3=t2 * t, tau2=tau2, tau3=tau3, a2=a2, A2=A2, eh=eh, n2=n2, n3=n3, A3=A3, a3=a3, sMp=sM, sMm=-sM, iA2=iA2, iS=iS, w2=n2 * iS, w3=n3 * iS, om=om, om2=om2); pos = ['r', 'rg', 'n3']
    if ch == 'tr':                                            # slopes against t = 0, tau = 0 (tau^2 = t^2 d2, tau^3 = t^2 d3)
        d2 = v('d2', x1 * x1); d3 = v('d3', x0 * (x1 * x1 * x1)); dbb = v('dbb', -4 * t2 + 2 * t2 * T); dcp = v('dcp', -6 * t2 + 4 * t2 * T - t2 * T * T + d3); h = st('h', 'inv', _e(2)); dG = v('dG', h * (dcp - dbb * G - t2 * G * G))
        rg0 = st('rg0', 'rsqrt', 3 * h); g0 = v('g0', 3 * h * rg0); Jg = st('Jg', 'inv', g + g0); dg = v('dg', dG * Jg); da2 = v('da2', -t2 + ii * g); dA2 = v('dA2', da2 * (1 + a2)); deh = v('deh', (1 + a2) - ii * (dg * (1 + a2) + g0 * da2))
        q2 = {(i - 1, j): c for (i, j), c in EK.PN2.items() if i >= 1}; q5 = {(i - 1, j): c for (i, j), c in EK.PQQ.items() if i >= 1}
        dn2 = v('dn2', -dG + t2 * horner(q2, T, G)); dqq = v('dqq', dG + t2 * horner(q5, T, G)); dr3 = v('dr3', -(t2 * G * qq * qq) + dG * qq * qq + 3 * h * dqq * (qq + 3 * h)); Jn = st('Jn', 'inv', n3 * n3 + 3 * h * n3 + 9 * h * h); dn3 = v('dn3', dr3 * Jn)
        dnA = v('dnA', dn2 * A2 + 3 * h * dA2); dA3 = v('dA3', (dn3 - dnA - d3) * in3); da3 = v('da3', (d3 * a2 + dn2 - dn3 * a2 - 3 * h * da2) * iden); JM = st('JM', 'inv', sM - ii); dsM = v('dsM', (dA3 + dA2) * iA2 * JM)
        o.update(h=h, ii=ii, d2=d2, d3=d3, g0=g0, da2=da2, dA2=dA2, deh=deh, dnA=dnA, dn3=dn3, dA3=dA3, da3=da3, dsM=dsM); pos += ['rg0']
    return b, o, pos
def foMp(p, IX, NB):
    """first-order kill of Mp: stages over the environment y :: base ++ steps ++ rot, and the trees n5, dn3, n30, dn5"""
    B = {n: V(i) for n, i in IX.items()}; y = V(0); VV, U12, U13 = V(NB), V(NB + 1), V(NB + 2); b = SB(NB + 8); v = b.val; st = b.step
    x0, t2, tau2, tau3, a2, A2, eh, n2, n3, A3, a3, sM, h, ii, d2, d3, g0, da2, dA2, deh, dnA, dn3, dA3, da3, dsM = (B[n] for n in ('x0', 't2', 'tau2', 'tau3', 'a2', 'A2', 'eh', 'n2', 'n3', 'A3', 'a3', 'sMp', 'h', 'ii', 'd2', 'd3', 'g0', 'da2', 'dA2', 'deh', 'dnA', 'dn3', 'dA3', 'da3', 'dsM'))
    s = v('s', sM + t2 * y); ds = v('ds', dsM + y); V2 = v('V2', VV * VV); U3 = v('U3', U12 * U12 * U12); W3_ = v('W3', U13 * U13 * U13); a23 = v('a23', a2 * a2 * a2); a33 = v('a33', a3 * a3 * a3)
    s2 = v('s2', s * s); V3 = v('V3', V2 * VV); s3 = v('s3', s2 * s); ds3 = v('ds3', ds * (s2 - ii * s - 1)); dV3 = v('dV3', -(dnA * s3 + 3 * h * ds3 + dn3 * A3 + 3 * h * dA3)); D12 = v('D12', tau2 * A2 * A2 * s2 - V2); RU = v('RU', tau2 * A2 * s2 - V2); D13 = v('D13', tau2 * A3 * A3 - V2); D23 = v('D23', A3 * A3 - A2 * A2 * s2)
    V0 = st('V0', 'cbrt', 3 * h * (1 - ii)); iD = st('iD', 'inv', D23); JV = st('JV', 'inv', V2 + VV * V0 + V0 * V0); U0 = st('U0', 'rsqrt', 2 * ii * g0 * (V0 * V0)); JU = st('JU', 'inv', U12 + U0)
    dV = v('dV', dV3 * JV); V03 = v('V03', V0 * V0 * V0); U03 = v('U03', U0 * U0 * U0); diD = v('diD', -(iD * h * (dA3 * (A3 - 1) - dA2 * (A2 + 1) * s2 - ds * (s - ii)))); df6 = v('df6', VV * (d2 * A2 * A2 * s2) - dV3)
    dRU = v('dRU', deh * RU - 2 * ii * g0 * (d2 * A2 * s2 - dV * (VV + V0))); dU = v('dU', -(dRU * (U12 * U0) ** 2 * JU)); dU3 = v('dU3', dU * (U12 * U12 + U12 * U0 + U0 * U0))
    P2 = v('P2', (A3 - A2) * a23); dP2 = v('dP2', (dA3 - dA2) * a23 - 2 * (da2 * (a2 * a2 + a2 + 1))); P3 = v('P3', P2 * (a33 * a3)); dP3 = v('dP3', dP2 * (a33 * a3) - 2 * (da3 * (a3 - 1) * (a3 * a3 + 1))); P4 = v('P4', P3 * s3); dP4 = v('dP4', dP3 * s3 - 2 * ds3); P5 = v('P5', P4 * iD); dP5 = v('dP5', dP4 * iD - 2 * ii * diD)
    P6 = v('P6', P5 * (VV * D12)); dP6 = v('dP6', dP5 * (VV * D12) - ii * df6); P7 = v('P7', P6 * U3); dP7 = v('dP7', dP6 * U3 + ii * V03 * dU3)
    rest = v('rest', -(A3 * eh * V3 * a23 * s3 * U3) + x0 * (P2 * a33 * s2 * iD * (a2 * VV * D13 * W3_) + A2 * (1 - A3) * V3 * a33 * W3_))
    return dict(st=b.st, sb=b, n5=-P7 + t2 * rest, dn3=-(dA2 * V3 + dV3 - A2 * d3 * s3), n30=-V03, dn5=-dP7 + rest)
def chartM(ch, cls):
    c = Chart(); c.name = ch; b, o, pos = baseM(ch); c.sb = b; c.names = list(o); c.out = list(o.values()); c.pos = [b.names[n] for n in pos]; c.s1 = 0; c.s2 = 1; IX = {n: i + 1 for i, n in enumerate(c.names)}; B = {n: V(i) for n, i in IX.items()}; NB = len(c.names) + 1; sc = lambda e, f: M.sc(ch, e, f)
    c.bsv = [(B['a2'], 0, 0), (B['a3'], 0, 0), (B['A2'], 0, 0), (B['A3'], 0, 0), (B['iS'],) + sc(0, 3), (B['w2'], 0, 0), (B['w3'], 0, 0), (B['eh'],) + sc(2, 0), (1 - B['A3'], 0, 0)]; c.progs = {}; c.grp = {}
    for n in cls:
        p = M.prog(ch, n, c.names); q0 = p['q0']; ent = lambda q: [q[k] for k in SVN[:8]] + [q0['N3h']]
        c.progs[n] = dict(steps=p['steps'], F=p['F'], rot=p['rot'], sv0=ent(q0) + [q0['C1']], comps=[p['s'], p['V'], p['comps']['U12'], p['comps']['U13'], p['comps']['U23']], fo=foMp(p, IX, NB) if ch == 'tr' else None); c.grp[n] = 0
    return c
CH = {'A': chartA(), 'tt': chartM('tt', ['Mm']), 'st': chartM('st', ['Mp']), 'tr': chartM('tr', ['Mp'])}
def base_pt(c, x0, x1):
    env = [mp.mpf(x0), mp.mpf(x1), mp.mpc(0, 1), W3, W3 * W3]
    for steps, vals in c.sb.st:
        for kind, R in steps:
            z = EK.ev_c(R.t, env); x = 1 / mp.sqrt(z) if kind == 'rsqrt' else mp.cbrt(mp.re(z)) if kind == 'cbrt' else 1 / z
            if kind == 'rsqrt' and c.name != 'A' and abs(z + 1) < .7 and mp.im(x) < 0: x = -x                  # rA near +i, so sM = A3 rA near -i
            env.append(x)
        env += [EK.ev_c(R.t, env) for R in vals]
    b = {n: EK.ev_c(e.t, env) for n, e in zip(c.names, c.out)}; b['env'] = env
    if c.name == 'A': b['g'] = env[1]; b['n1'] = mp.re(env[c.sb.names['n1']])
    else: b['t'] = env[c.sb.names['t']]; b['tau'] = env[c.sb.names['tau']]
    return b
# ---------------- numbers ----------------
def fit2(vals, real=False):
    c = EK.PINV * mp.matrix(vals); rows = []; k = 0
    for d in range(K + 1):
        row = []
        for j in range(d + 1): z = c[k]; row.append(EK.ptr(mp.re(z)) if real else EK.ptc(z)); k += 1
        rows.append(row)
    return (rows, [], 0)
def run_stages(C, stages, env, cand_of):
    """TK values of the stages; candidates by cand_of(kind, index in env, radicand)"""
    env = list(env); cands = []
    for steps, vals in stages:
        cs = []
        for kind, R in steps:
            Rv = EK.ev_tk(R.t, env, C); cand = EK.inv_cand(C, Rv) if kind == 'inv' else cand_of(kind, len(env)); x = EK.cert_step(C, kind, Rv, cand)
            if x is None: return None, '%s_at_%d' % (kind, len(env)), None
            cs.append(cand); env.append(x)
        env += [EK.ev_tk(R.t, env, C) for R in vals]; cands.append(cs)
    return env, 'ok', cands
def base_run(c, c0, h0, c1, h1):
    D = (ONE, ONE, []); C = EK.Ctx(D, K); Z = (0, 0, 0, 0); a = add(cst(c0), ([[Z], [EK.ptr(h0), Z]], [], 0)); b = add(cst(c1), ([[Z], [Z, EK.ptr(h1)]], [], 0)); pts = [base_pt(c, c0 + h0 * p, c1 + h1 * q) for p, q in EK.GRID]
    env, why, cands = run_stages(C, c.sb.st, [a, b, EK.TKI, EK.OMG, EK.OMG2], lambda kind, k: fit2([q['env'][k] for q in pts], real=(kind == 'cbrt')))
    if env is None: return None, why
    for i in c.pos:
        cb = C.cb(env[i])
        if not cb[0] - cb[1] > cb[4]: return None, 'pos_%d' % i
    return dict(D=D, C=C, env=[EK.ev_tk(e.t, env, C) for e in c.out], cands=cands, b0=base_pt(c, c0, c1), pts=pts), 'ok'
def rot_pt(c, pr, b, yv, xs, rr):
    env = [yv] + [b[n] for n in c.names] + list(xs); out = []
    for j, (kind, R) in enumerate(pr['rot']):
        z = 1 / mp.sqrt(EK.ev_c(R.t, env))
        if rr is not None and abs(z + rr[j]) < abs(z - rr[j]): z = -z
        env.append(z); out.append(z)
    return out
def run_pt(c, pr, b, yv, refs):
    env = [yv] + [b[n] for n in c.names]; xs = EK.run_steps_pt(pr['steps'], env, refs); return EK.ev_c(pr['F'].t, env), xs
def newton(c, pr, b, yv, refs, it=60):
    for _ in range(it):
        Fv, xs = run_pt(c, pr, b, yv, refs); hh = mp.mpf(10) ** -25 * max(1, abs(yv)); d = (run_pt(c, pr, b, yv + hh, xs)[0] - run_pt(c, pr, b, yv - hh, xs)[0]) / (2 * hh); dy = Fv / d; yv -= dy; refs = xs
        if abs(dy) < mp.mpf(10) ** -45 * max(1, abs(yv)): break
    return yv, run_pt(c, pr, b, yv, refs)[1]
def track(c, pr, y0, refs0, rr0, pts):
    G = EK.GRID; sol = {}
    for i in sorted(range(len(G)), key=lambda i: G[i][0] ** 2 + G[i][1] ** 2):
        a, b = G[i]
        if sol: j = min(sol, key=lambda j: (G[j][0] - a) ** 2 + (G[j][1] - b) ** 2); ys, rs, rr = sol[j]
        else: ys, rs, rr = y0, refs0, rr0
        yn, xs = newton(c, pr, pts[i], ys, rs); sol[i] = (yn, xs, rot_pt(c, pr, pts[i], yn, xs, rr))
    n = range(len(G)); f = lambda g: fit2([g(sol[i]) for i in n]); return f(lambda s: s[0]), [f(lambda s, j=j: s[1][j]) for j in range(len(pr['steps']))], [f(lambda s, j=j: s[2][j]) for j in range(len(pr['rot']))]
QN = ['a2', 'a3', 'A2', 'A3', 'w1', 'w2', 'w3', 'omA2', 'omA3']
RAD = [fx(mp.mpf(r)) for r in ('1e-12', '1e-9', '1e-7', '1e-6', '1e-5', '1e-4', '1e-3', '3e-3', '1e-2', '3e-2', '0.1', '0.2', '0.4')]


def class_kills(c, pr, BT, envD, focand):
    """names of the tests as the Lean files want them, and the numbers of the first-order test (chart tr) if it is used"""
    C = BT['C']; S = SVC2(C, BT['env'][c.s1], BT['env'][c.s2]); ev = lambda e: (EK.ev_tk(e[0].t, envD, C), e[1], e[2]); q = dict(zip(QN + SVN, map(ev, c.bsv + pr['sv0'][:9]))); fo = False; focands = []; M_ = c.name != 'A'
    if M_: q['C1'] = ev(pr['sv0'][9])
    if pr['fo']:
        env, why, focands = run_stages(C, pr['fo']['st'], envD, lambda kind, k: focand[kind])
        if env is not None: d = {n: EK.ev_tk(pr['fo'][n].t, env, C) for n in ('n5', 'dn3', 'n30', 'dn5')}; fo = EK.cb_imNz(C.cb(add(C.mul(d['n5'], EK.tk_conj(d['dn3'])), C.mul(EK.tk_conj(d['n30']), d['dn5']))))
    K = EK.Kills(S, q); out = []
    for sg in (1, -1):
        if K.test('imNz', sg): out.append('std .imNz')
        elif K.test('reNeg', sg): out.append('std .reNeg')
        elif fo: out.append('fo')
        elif M_: assert K.test('holder', sg); out.append('holC')
        elif K.test('e3d', sg): out.append('std .e3d')
        else: assert K.test('holder', sg); out.append('std .holder')
    return out[0], out[1], focands if 'fo' in out else []


def roots(c, c0, c1, classes):
    """centre roots: list of (class, label, y, refs)"""
    b0 = base_pt(c, c0, c1); out = []
    if c.name == 'A':
        for x in A.centre(c0, c1):
            k = A.classify(b0, x)
            if k in ('S', 'M') or k not in classes: continue
            y0, refs = A.start(k, b0, x); y, xs = newton(c, c.progs[k], b0, y0, refs); out.append((k, None, y, xs))
        return out
    for n in classes:
        for lab in M.LABS:
            y, refs = M.ref_start(n, lab)
            for i in range(1, 7): f = mp.mpf(i) / 6; y, refs = newton(c, c.progs[n], base_pt(c, *((c0 * f, c1 * f) if c.name != 'tr' else (c0 * f, c1))), y, refs)
            out.append((n, lab, y, refs))
    return out


SLACK = 1 << 40


def certificate(name, c0, h0, c1, h1):
    c = CH[name]; BT, why = base_run(c, c0, h0, c1, h1); assert BT is not None, why; C = BT['C']; recs = []
    for k, lab, y, xs in roots(c, c0, c1, list(c.progs)):
        pr = c.progs[k]; yf, xf, rf = track(c, pr, y, xs, rot_pt(c, pr, BT['b0'], y, xs, None), BT['pts']); kc, why = EK.krawczyk(pr, BT, yf, xf, RAD); assert kc is not None, why
        envD = EK.cert_steps(C, pr['rot'], kc['envB'], rf); assert envD is not None; focand = None
        if pr['fo']: r0 = M.ref_start(k, lab)[1]; focand = {'cbrt': cst(r0[0]), 'rsqrt': cst(r0[1])}
        kP, kM, focands = class_kills(c, pr, BT, envD, focand); cm = [EK.ev_tk(e.t, envD, C) for e in pr['comps']]
        recs.append(dict(kind=k, rad=kc['rad'], A=kc['A'], zf=yf, xf=xf, rf=rf, comps=[(f[0], f[1], f[2] + SLACK) for f in cm], killP=kP, killM=kM, focands=focands))
    return dict(chart=name, box=(c0, h0, c1, h1), cands=BT['cands'], recs=recs)
