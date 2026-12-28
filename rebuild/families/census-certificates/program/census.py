"""census.py : the Lean text of a census module (MixTMCensus<tag>_<k>) out of its table: every certificate = one zero of the chart equations on one box in (rho2, rho3, s). The table has the box (centre and half width over 2^64), the start
point x0 of the interval Newton test (6 complex numbers over 2^64) and, where they were adjusted, the radii; computed here: the start inverse y0, the centre X and the preconditioner Y as Taylor polynomials with whole-number coefficients,
the radii, the hulls, the kill test and its margins."""
import os
for v in ('OPENBLAS_NUM_THREADS', 'OMP_NUM_THREADS', 'MKL_NUM_THREADS'): os.environ[v] = '1'
import sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import json, subprocess
from fractions import Fraction
import mixtm4_twin_v1 as T, mixcore_twin_v4 as C, mixcert_io_v1 as IO, mixfact_twin_v1 as F, mixcheckE_twin_v1 as E, mixhuge_twin_v1 as HG, mixpole_twin_v1 as PT, mixkins_twin_v1 as KT
_c, _s = T.cmulC, T.cmulS
try:
    import pairs_fastint_v1 as FI; FI.install(T, C)
except ImportError: pass
try:
    import tmfast_v2 as TF; T.cmulC, T.cmulS = _c, _s; TF.on(T)
    import tmcore_v4 as TC; TC.on(T, C, E)
except (ImportError, OSError): pass
sys.set_int_max_str_digits(0); lit = IO.lit; ONE = 1 << 64; GR, GM, CDEG, YDEG = 12, 7, 8, 4; KITS = {}; HELP = {}; CORE = {'a': 'SKYLAKEX', 'h': 'HASWELL'}


_J = json.load(open(HERE + '/progs/programs.json')); _p = lambda v: ([tuple(x) for x in v[0]], v[1])        # straight-line programs: chart equations, kill test, plain variables
ROWS = {k: _p(v) for k, v in _J['rows'].items()}; KILL = {k: _p(v) for k, v in _J['kill'].items()}; PLAIN = _p(_J['plain'])
RNAME = {'F': ('MixHoTM.RowsFM1.prog', 'MixHoTM.RowsFM1.out'), 'H': ('MixHoTM.RowsHM1.prog', 'MixHoTM.RowsHM1.out'), 'P': ('MixHoTM.RowsPM1.progR', 'MixHoTM.RowsPM1.outR')}
KITMOD = {160: ('MixTMKitLok160V1', 'MixTMKits5'), 192: ('MixTMKitLok192V1', 'MixTMKitsW192')}
IMPORT = {'F': ['MixTMSlotLiftsV1'], 'H': ['MixTMHugeLiftsV1', 'MixTMSlotLiftsV1'], 'P': ['MixTMPoleCertV1']}


def kits(W):
    if W not in KITS: KITS[W] = [T.mk_kit(g, 64, W) for g in range(13)]
    return KITS[W]


def y0_of(chart, c):
    """the start inverse: c['how'] = kind of processor, the binary digits of the start point below 2^-64 where they are not in the table's number (number:fraction), and the numbers of the inverse that came out otherwise there (=number:value or =number:value:power of 2)"""
    how = c['how'].split(' ')
    if how[0] not in HELP: HELP[how[0]] = subprocess.Popen([sys.executable, '-B', HERE + '/y0.py'], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, env=dict(os.environ, OPENBLAS_CORETYPE=CORE[how[0]]))
    ch = {'F': 'factored', 'H': 'huge'}.get(chart) or 'pole_%d_%d' % (c['pc'][3] >> 64, c['pc'][4] >> 64); p = HELP[how[0]]; x = list(c['x'])
    for w in how[1:]:
        if w[0] != '=': i, f = w.split(':'); x[int(i)] = float((c['x0'][int(i) // 2][int(i) % 2] + Fraction(f)) / ONE)
    p.stdin.write(json.dumps([ch, c['pc'][:3], [v.hex() for v in x]]) + '\n'); p.stdin.flush(); line = p.stdout.readline()
    if not line: raise RuntimeError('program/y0.py was ended without an answer: ' + ('this certificate (letter a in its line of the table) can only be written on a processor with AVX-512, see README.md: The one step with floating-point numbers' if how[0] == 'a' else 'see its message above'))
    y = [[list(v) for v in row] for row in json.loads(line)]
    for w in how[1:]:
        if w[0] == '=': i, v, *z = map(int, w[1:].split(':')); y[i // 12][i // 2 % 6][i % 2] = v << (z[0] if z else 0)
    return [[tuple(v) for v in row] for row in y]


def full(chart, W, c):
    Ks = kits(W); pp, po = ROWS[chart]; k = 5 if chart == 'P' else 3; pc, h = c['pc'], c['h']; y0 = c['y0'] = y0_of(chart, c); X, Y = c['X'], c['Y'] = C.newton(Ks, k, 6, CDEG, YDEG, pc, h, c['x0'], y0, pp, po)
    chk = lambda a, b: C.checkCore(Ks[GR], Ks[GM], Ks[CDEG], Ks[YDEG], k, 6, pp, po, pc, h, a, b, X, Y, detail=True)
    if c['rad'] is None: ok, w, A, B = chk([1] * 6, [1] * 6); c['rad'] = ([max(1, 3 * A[i]) for i in range(6)], [max(1, 3 * A[6 + i]) for i in range(6)])
    rR, rI = c['rR'], c['rI'] = c['rad']; ok, worst, A, B = chk(rR, rI); c['ratio'] = worst; KM = Ks[GM]
    if chart == 'F': c.update(F.fact_data(Ks[GR], KM, Ks[CDEG], pc, h, rR, rI, X, PLAIN[0], PLAIN[1], KILL['F'][0], KILL['F'][1], c['typ']))
    elif chart == 'H':
        fd = HG.huge_data(Ks[GR], KM, Ks[CDEG], pc, h, rR, rI, X, c['typ']); env = E.envMof(Ks[GR], KM, 6, pc, h, rR, rI, E.xR(Ks[GR], Ks[CDEG], X)); kt = E.kmulT(KM, env, KILL['H'][0], C.getD(KILL['H'][1], 0, 0), C.getD(KILL['H'][1], 1, 0))
        fd.update(kill_margin=abs(2 * E.c0(KM, kt[1])) / max(1, T.n1(KM, kt[1]) + kt[1].e), re_margin=abs(2 * E.c0(KM, kt[0])) / max(1, T.n1(KM, kt[0]) + kt[0].e)); c.update(fd)
    else: c.update(PT.pole_data(Ks[GR], KM, Ks[CDEG], pc, h, rR, rI, X, pc[3] >> 64, pc[4] >> 64))
    return c


DG = {D: [d for d in range(D + 1) for _ in range((d + 1) * (d + 2) // 2)] for D in (8, 4)}


_CO = {}


def coefs(K, v):
    """the coefficients of a packed polynomial, in the order of the monomials"""
    w = K.L.w; k = _CO.get((w, K.L.D))
    if k is None: b = w // 8; ps = [T.pexp(K.L, m) for m in T.monos(K.L.D)]; k = _CO[(w, K.L.D)] = ([(p * b, p * b + b) for p in ps], sum(1 << (w * p + w - 1) for p in ps), 1 << (w - 1), (max(ps) + 1) * b)
    s = (v + k[1]).to_bytes(k[3], 'little'); h = k[2]; return [int.from_bytes(s[a:e], 'little') - h for a, e in k[0]]


GD = {D: [(d, DG[D].index(d), DG[D].index(d) + DG[D].count(d)) for d in range(D + 1)] for D in (8, 4)}


def pack(cs, D):
    """digits of several polynomials (lists of coefficients) -> (widths per degree, number)"""
    w = [max([max(max(c[a:e]), -min(c[a:e])) for c in cs] + [1]).bit_length() + 1 for d, a, e in GD[D]]; n = at = 0; G = []
    for c in cs:
        for d, a, e in GD[D]:
            k = w[d]; h = 1 << (k - 1); g = 0
            for x in reversed(c[a:e]): g = g << k | x + h
            G.append((at, g)); at += k * (e - a)
    while len(G) > 1: G = [(G[i][0], G[i][1] | G[i + 1][1] << (G[i + 1][0] - G[i][0])) if i + 1 < len(G) else G[i] for i in range(0, len(G), 2)]
    return w, G[0][1]


def short(chart, W, c):
    """centre and preconditioner in the short stored form: all digits of X; of Y only those above 2^-36 (2^-44, all) of the radii, whatever the test still passes with"""
    Ks = kits(W); sf = '' if W == 192 else 'a'; w, n = pack([coefs(Ks[8], int(p.v)) for z in c['X'] for p in z], 8); tx = '(SWXC.V2.cX %d SWXC.V2.pl8%s %s %s)' % (len(c['X']), sf, w, IO.big(n)); rad = [max(a, b) for a, b in zip(c['rR'], c['rI'])]; pp, po = ROWS[chart]; K = Ks[4]; mx = max(rad)
    for m in (36, 44, 0):
        o, R = [], []
        for z, r in zip(c['Y'], rad):
            t = max(0, 64 - m - max(0, (mx // max(1, r)).bit_length())) if m else 0; q = [[(a + (1 << t >> 1)) >> t for a in coefs(K, int(p.v))] for y in z for p in y]; o.append((t, q))
            pl = [K.L.w * T.pexp(K.L, e) for e in T.monos(K.L.D)]; v = [T.PM(sum((a << t) << p for a, p in zip(d, pl)), 0, 0) for d in q]; R.append([(v[2 * i], v[2 * i + 1]) for i in range(len(v) // 2)])
        if not m or C.checkCore(Ks[12], Ks[7], Ks[8], Ks[4], 5 if chart == 'P' else 3, 6, pp, po, c['pc'], c['h'], c['rR'], c['rI'], c['X'], R): break
    return '(%s, (SWXC.V2.cY %d SWXC.V2.pl4%s [%s]))' % (tx, len(o), sf, ', '.join('(%d, %s, %s)' % (t, w, IO.big(n)) for t, (w, n) in ((t, pack(q, 4)) for t, q in o)))


def number_lines(chart, c, com):
    """the lines with the numbers of a certificate: box, start point, start inverse, radii, hulls"""
    d = 'noncomputable def c%d_' % c['no']; prs = lambda q: ', '.join('(%s, %s)' % (lit(a), lit(b)) for a, b in q); a = c['A2D']
    return [d + 'pc : List Int := [%s]' % ', '.join(map(lit, c['pc'])), d + 'h : List Int := [%s]' % ', '.join(map(lit, c['h'])), com + d + 'x0 : List (Int × Int) := [%s]' % prs(c['x0']), com + d + 'y0 : List (List (Int × Int)) := [%s]' % ', '.join('[%s]' % prs(r) for r in c['y0']),
            d + 'rR : List Nat := [%s]' % ', '.join(map(str, c['rR'])), d + 'rI : List Nat := [%s]' % ', '.join(map(str, c['rI'])), d + 'HD : List HullD := [%s]' % ', '.join('(%d, %s, %s, %d, %d, %d)' % (q[0], lit(q[1]), lit(q[2]), q[3], q[4], q[5]) for q in c['HD']),
            d + 'A2 : ℤ × ℤ × ℕ × ℕ × ℕ := (%s, %s, %d, %d, %d)' % (lit(a[0]), lit(a[1]), a[2], a[3], a[4])]


def cert_lines(chart, W, form, c):
    old = ' def' in form; quiet = ' quiet' in form; form = form.split(' ')[0]                # the oldest files write def in place of noncomputable def; quiet: an empty line in place of the #eval line
    full(chart, W, c); i = c['no']; nm = 'c%d' % i; d = 'noncomputable def %s_' % nm; kind = c.get('kind'); te, sg = (c['pc'][3] >> 64, c['pc'][4] >> 64) if chart == 'P' else (0, 0)
    L = ['-- %s ratio %s ' % (c['name'], c.get('said') or '%.4f' % c['ratio']) + ('te %d sg %d' % (te, sg) if chart == 'P' else 'typ %s claim %s (%s) im margin %.3f re margin %.3f' % (c['typ'], c['claim'], kind, c['kill_margin'], c['re_margin']))] + number_lines(chart, c, '-- ' if form == 'short' else '')
    L.append(d + 'nw : List CT × List (List CT) := ' + (short(chart, W, c) if form == 'short' else 'newton Ks %d 6 %d %d %s_pc %s_h %s_x0 %s_y0 %s %s' % ((5 if chart == 'P' else 3), CDEG, YDEG, nm, nm, nm, nm, *RNAME[chart])))
    if old: L = [L[0]] + [l.replace('noncomputable def', 'def', 1) for l in L[1:]]
    args = 'K%d K%d K%d K%d K%d_lok K%d_lok' % (GR, GM, CDEG, YDEG, GR, GM); data = '%s_pc %s_h %s_rR %s_rI %s_nw.1 %s_nw.2 %s_HD %s_A2' % ((nm,) * 8); ok = ['' if quiet else '#eval IO.println "MARK %s"' % nm, 'set_option maxHeartbeats 0 in', 'theorem %s_ok : %s_ck = true := by decide +kernel' % (nm, nm)]
    if chart == 'P':
        data = '%s %s %s' % (lit(te), lit(sg), data); return L + [d + 'ck : Bool := checkPole %s %s' % (args, data)] + ok + [d + 'data : MixSE.PoleSlot.PoleCertData C1PL.Cls.mix1 :=', '  poleData %s rfl rfl %s %s_ok' % (args, data, nm), '']
    S = '' if chart == 'F' else 'H'; ty = 'MixHoTM.Cell.Ty.' + c['typ']; pn = 'MixHoTM.PlainF.prog MixHoTM.PlainF.out ' if chart == 'F' else ''; ph = pn + 'plainF_ok plainF_hyp ' if chart == 'F' else ''; kd = 'K%d K%d K%d K%d_lok %s_pc %s_h %s_rR %s_rI %s_nw.1' % (GR, GM, CDEG, GM, nm, nm, nm, nm, nm)
    test = '%s %s %s %s%s' % ('checkFact' if chart == 'F' else 'checkHuge', args, ty, pn, data); kb = {'t1': 'killK0', 'muA': 'killMuA', 'muB': 'killMuB'}.get(kind); hf = nm + '_ok' if kb is None else '(andL %s_ok)' % nm
    L += [d + 'ck : Bool := ' + (test if kb is None else '%s && %s%s %s' % (test, kb, S, kd))] + ok + [d + 'data : MixHoTM.Cell.%sCertData :=' % ('Fact' if chart == 'F' else 'Huge'), '  %sData %s rfl rfl %s %s%s %s' % ('fact' if chart == 'F' else 'huge', args, ty, ph, data, hf)]
    la = '%s rfl rfl %s %s%s %s (andR %s_ok)' % (args, ty, ph, data, hf, nm); Z = '(MixHoTM.Cell.%sCert %s_data)' % ('fact' if chart == 'F' else 'huge', nm); pre = '∀ ρ2 ρ3 t z, %s.box ρ2 ρ3 t → %s.Z ρ2 ρ3 t z → %s.toPlain ρ2 ρ3 t z 1 ≠ 0 → %s.toPlain ρ2 ρ3 t z 2 ≠ 0 →' % (Z, Z, Z, Z)
    dA = '    DeadB (C1PL.bkOfMix C1PL.Cls.mix1 ρ2 ρ3 t (%s.toPlain ρ2 ρ3 t z)) :=' % Z; dB = '    DeadB (C1PL.bkOfMix C1PL.Cls.mix1 ρ2 ρ3 t (RG.Eng.negD (%s.toPlain ρ2 ρ3 t z))) :=' % Z
    if kind in ('t1', 'muA'): L += ['theorem %s_liftA : %s' % (nm, pre), dA, '  liftA_%s%s %s' % ('t1' if kind == 't1' else 'mu', S, la)]
    if kind in ('t1', 'muB'): L += ['theorem %s_liftB : %s' % (nm, pre), dB, '  liftB_%s%s %s' % ('t1' if kind == 't1' else 'mu', S, la)]
    if kind == 't1': L += ['theorem %s_dead : ∀ b ∈ %s.bset, DeadB b :=' % (nm, Z), '  MixHoTM.Cell.SingleCert.bset_dead_lifts %s DeadB %s_liftA %s_liftB' % (Z, nm, nm)]
    return L + ['']


OFF = 1 << 100
P12 = PT.PLAINP_PROG[:26]


def pole_open(W, c, more):
    """a certificate near a pole without the hulls of d12, d13, d23 (they have no bound there), with rectangles of the chart numbers instead; more: where the full test passes, all five hulls"""
    Ks = kits(W); pp, po = ROWS['P']; pc, h = c['pc'], c['h']; y0 = c['y0'] = y0_of('P', c); X, Y = c['X'], c['Y'] = C.newton(Ks, 5, 6, CDEG, YDEG, pc, h, c['x0'], y0, pp, po); KR, KM, KC = Ks[GR], Ks[GM], Ks[CDEG]
    if c['rad'] is None: ok, w, A, B = C.checkCore(KR, KM, KC, Ks[YDEG], 5, 6, pp, po, pc, h, [1] * 6, [1] * 6, X, Y, detail=True); c['rad'] = ([max(1, 3 * A[i]) for i in range(6)], [max(1, 3 * A[6 + i]) for i in range(6)])
    rR, rI = c['rR'], c['rI'] = c['rad']; env = E.envMof(KR, KM, 6, pc, h, rR, rI, E.xR(KR, KC, X)); O = C.rops(KM); V = C.tvalues(O, env, PT.POLEND_PROG); nd = [E.nzTest(KM, env[i]) for i in (9, 10, 5)] + [E.nzTest(KM, C.tget(O, V, i)) for i in PT.POLEND_OUT]
    lam = bool(E.nzTest(KM, env[8])); HD, _ = KT.kprog_hull_data(KM, env, P12, [6, 25]); c['A2D'] = tuple(F.hull_data(KM, env[5])); c['CD'] = [tuple(F.hull_data(KM, env[6 + i])) for i in range(5)]; c['full'] = False
    if more and lam and all(nd):
        HD5, kf = KT.kprog_hull_data(KM, env, PT.PLAINP_PROG, PT.PLAINP_OUT)
        if kf and KT.kprogHullB(KM, env, PT.PLAINP_PROG, HD5) and all(abs(v) + r < OFF for x in HD5 for v, r in ((x[1], x[4]), (x[2], x[5]))): HD = HD5; c['full'] = True
    c['typ'] = c.get('typ') or ('none' if lam else 'extL'); c['HD'] = [tuple(x) for x in HD]


def pole_open_lines(W, c, kind):
    pole_open(W, c, kind == 'NF'); n = 'c%d' % c['no']; te, sg = lit(c['pc'][3] >> 64), lit(c['pc'][4] >> 64); q = lambda v: ', '.join('(%s, %s)' % (lit(a), lit(b)) for a, b in v); D = 'noncomputable def %s_' % n; args = 'K%d K%d K%d K%d K%d_lok K%d_lok' % (GR, GM, CDEG, YDEG, GR, GM)
    iv = lambda d: '⟨%d, %d, %d, %d⟩' % (d[0] - d[3] + OFF, d[0] + d[3] + OFF, d[1] - d[4] + OFF, d[1] + d[4] + OFF); hu = [iv(x[1:]) for x in c['HD']]; num = '%s_pc %s_h %s_rR %s_rI %s_nw.1 %s_nw.2 %s_HD %s_A2' % ((n,) * 8)
    if c['full']:
        old = '%s %s %s' % (te, sg, num); rec = ', '.join('some ' + x for x in hu)
        ck = [D + 'ck : Bool := M1LA.checkPoleC %s %s %s_CD' % (args, old, n), 'theorem %s_ok : %s_ck = true := by decide +kernel' % (n, n), 'theorem %s_lit : M1LA.polFullLitB %s_pc %s_h %s_HD %s_A2 %s_CD %s_rec %s_cr = true := by decide +kernel' % ((n,) * 8),
              D + 'data : MixSE.PoleSlot.PoleCertData C1PL.Cls.mix1 :=', '  poleData %s rfl rfl %s (M1LA.checkPoleC_old %s_ok)' % (args, old, n), D + 'slot : MixHoTM.Cell.Slot C1PL.Cls.mix1 := MixSE.PoleSlot.poleSlot %s_data' % n]
        both = '  M1LA.poleFull_lit %s rfl rfl %s %s_CD %s_ok rfl rfl %s_lit' % (args, old, n, n, n)
    else:
        data = '.%s %s %s %s %s_CD' % (c['typ'], te, sg, num, n); rec = 'some %s, some %s, none, none, none' % (hu[0], hu[1])
        ck = [D + 'ck : Bool := checkPoleX %s %s' % (args, data), 'theorem %s_ok : %s_ck = true := by decide +kernel' % (n, n), 'theorem %s_lit : M1LA.polLitB %s_pc %s_h %s_HD %s_A2 .%s %s_CD %s_rec %s_cr = true := by decide +kernel' % (n, n, n, n, n, c['typ'], n, n, n),
              D + 'data : MixSE.PoleSlot.PoleExtData C1PL.Cls.mix1 :=', '  poleExtData %s rfl rfl %s %s_ok' % (args, data, n), D + 'slot : MixHoTM.Cell.Slot C1PL.Cls.mix1 := MixSE.PoleSlot.poleExtSlot %s_data' % n]
        both = '  M1LA.poleExt_lit %s rfl rfl %s %s_ok rfl rfl %s_lit' % (args, data, n, n)
    five = lambda x: '(%s, %s, %d, %d, %d)' % (lit(x[0]), lit(x[1]), x[2], x[3], x[4]); pc, h = c['pc'], c['h']
    return ['-- %s te %d sg %d typ %s' % (c['name'], pc[3] >> 64, pc[4] >> 64, c['typ']), D + 'pc : List Int := [%s]' % ', '.join(map(lit, pc)), D + 'h : List Int := [%s]' % ', '.join(map(lit, h)), D + 'x0 : List (Int × Int) := [%s]' % q(c['x0']), D + 'y0 : List (List (Int × Int)) := [%s]' % ', '.join('[%s]' % q(v) for v in c['y0']),
            D + 'rR : List Nat := [%s]' % ', '.join(map(str, c['rR'])), D + 'rI : List Nat := [%s]' % ', '.join(map(str, c['rI'])), D + 'HD : List HullD := [%s]' % ', '.join('(%d, %s, %s, %d, %d, %d)' % (x[0], lit(x[1]), lit(x[2]), x[3], x[4], x[5]) for x in c['HD']), D + 'A2 : ℤ × ℤ × ℕ × ℕ × ℕ := ' + five(c['A2D']),
            D + 'CD : List (ℤ × ℤ × ℕ × ℕ × ℕ) := [%s]' % ', '.join(map(five, c['CD'])), D + 'nw : List CT × List (List CT) := newton Ks 5 6 %d %d %s_pc %s_h %s_x0 %s_y0 MixHoTM.RowsPM1.progR MixHoTM.RowsPM1.outR' % (CDEG, YDEG, n, n, n, n), '/-- static record: box, %s, a2 -/' % ('hulls of e and d35' if kind == 'N' else 'plain hulls'),
            'def %s_rec : M1LA.SRec := ⟨⟨%s⟩, %s, %s, .%s⟩' % (n, ', '.join(str(pc[k] + s * h[k] + OFF) for k in range(3) for s in (-1, 1)), rec, iv(c['A2D']), c['typ']), '/-- rectangles of eps, phi, lam, r13, r23 on the whole box -/',
            'def %s_cr : M1LA.SRec := ⟨⟨0, 0, 0, 0, 0, 0⟩, %s, ⟨0, 0, 0, 0⟩, .none⟩' % (n, ', '.join('some ' + iv(x) for x in c['CD'])), 'def %s_fact : M1LA.PolF := ⟨%s, %s, %s_cr⟩' % (n, te, sg, n)] + ck + ['theorem %s_both : M1LA.RealizesN %s_slot %s_rec ∧ M1LA.PolIn %s_slot %s_fact :=' % ((n,) * 5), both,
            'theorem %s_real : M1LA.RealizesN %s_slot %s_rec := %s_both.1' % ((n,) * 4), 'theorem %s_in : M1LA.PolIn %s_slot %s_fact := %s_both.2' % ((n,) * 4), '']


def pole_open_text(module, W, kind, certs, number):
    """kind N: the first form; NG: the later one; NF: the later one in which a certificate that passes the full test is written with all five hulls"""
    tag, k = module[len('MixTMCensus'):].rsplit('_', 1); ns = 'MixTMCert%s_%s' % (tag, k); N = [c['no'] for c in certs]; Q = []
    for c in certs: Q += pole_open_lines(W, c, kind)
    L = ['import MixTMPoleExtV1', 'import M1LA.PoleFactDefV1'] + ['import M1LA.PoleFactFullV1'] * (kind == 'NF') + ['import ' + KITMOD[W][0], '', 'set_option autoImplicit false', 'set_option maxRecDepth 100000', '', '/-! emit_polen_v1.py (poleHull1): %d pole certificates without hulls for d12, d13, d23 (orders %d/%d/%d/%d, W %d) -/' % (number, CDEG, YDEG, GR, GM, W), '',
         'namespace ' + ns, '', 'noncomputable section', '', 'open MixTM5 MixTMC6 MixTMS ' + KITMOD[W][1], '', 'set_option maxHeartbeats 0', ''] + Q
    L += ['theorem all_facts : %s :=' % ' ∧\n    '.join('(M1LA.RealizesN c%d_slot c%d_rec ∧ M1LA.PolIn c%d_slot c%d_fact)' % ((n,) * 4) for n in N), '  %s' % ('c%d_both' % N[0] if len(N) == 1 else '⟨%s⟩' % ', '.join('c%d_both' % n for n in N)), '', '#print axioms all_facts', '', 'end', '', 'end ' + ns]
    return '\n'.join(L) + '\n'


def joined_text(chart, W, certs, frame):
    """a joined file: its text stands in the table but for the numbers of its certificates; a line @number c n keys stands for the lines def c<number>_<key> (c = as a comment, n = noncomputable)"""
    by = {c['no']: c for c in certs}; L = []; other = 'import DSgnTubeDataV1' in frame[:3]        # these files write the types as ℤ and ℕ
    for l in frame:
        if l[:1] != '@': L.append(l); continue
        n, com, nc, keys = l[1:].split(' '); c = by[int(n)]
        if 'line' not in c: c['typ'] = c['typ'] or 'none'; c['line'] = {v.split(' ', 2)[1].split('_')[1] if v[0] == 'd' else v.split(' ', 3)[2].split('_')[1]: v for v in number_lines(chart, full(chart, W, c), '')}
        for k in keys.split(','):
            v = c['line'][k] if nc == 'n' else c['line'][k][len('noncomputable '):]
            if other: a, b = v.split(':=', 1); v = a.replace('Int', 'ℤ').replace('Nat', 'ℕ') + ':=' + b
            L.append(('-- ' if com == 'c' else '') + v)
    return '\n'.join(L) + '\n'


def text(module, chart, W, form, certs, frame=None):
    if frame: return joined_text(chart, W, certs, frame)
    fw = form.split(' '); number = int(fw[fw.index('head') + 1]) if 'head' in fw else len(certs); bare = 'bare' in fw        # head n: the head of the file names another number of certificates than it holds; bare: the first form, without a section
    if chart[0] == 'N': return pole_open_text(module, W, chart, certs, number)
    tag, k = module[len('MixTMCensus'):].rsplit('_', 1); ns = 'MixTMCert%s_%s' % (tag, k); gen = {'F': 'gen_mixcert_v%d.py: %%d census' % (12 if bare else 13), 'H': 'gen_mixcert_huge_v%d.py: %%d census' % (1 if bare else 2), 'P': 'gen_mixcert_pole_v1.py: %d pole census'}[chart] % number
    L = (['import SWXC.CentreV2'] if form.startswith('short') else []) + ['import ' + m for m in IMPORT[chart] + [KITMOD[W][0]]] + ['', 'set_option autoImplicit false', 'set_option maxRecDepth 100000', '', '/-! generated by mixk/gen/%s certs (config %d/%d/%d/%d, S 64, W %d), file %s -/' % (gen, CDEG, YDEG, GR, GM, W, k), '', 'namespace ' + ns, ''] + ([] if bare else ['noncomputable section', '']) + ['open MixTM5 MixTMC6 MixTMS ' + KITMOD[W][1], '']
    if chart != 'P': L += ['theorem andL {a b : Bool} (h : (a && b) = true) : a = true := ((Bool.and_eq_true a b).mp h).1', 'theorem andR {a b : Bool} (h : (a && b) = true) : b = true := ((Bool.and_eq_true a b).mp h).2', '']
    L += ['set_option profiler true', 'set_option profiler.threshold 50', '']
    for c in certs: L += cert_lines(chart, W, form, c)
    c = certs[0]; L.append('#print axioms c%d_data' % c['no'])
    if chart != 'P': L += ['#print axioms c%d_lift%s' % (c['no'], ab) for ab in 'AB' if c['kind'] in ('t1', 'mu' + ab)]
    return '\n'.join(L + ([] if bare else ['end']) + ['end ' + ns]) + '\n'
