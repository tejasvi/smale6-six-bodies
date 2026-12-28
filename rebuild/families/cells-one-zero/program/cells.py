"""cells.py CELLS.jsonl TAG NB SRCDIR WORKDIR SHARD NSHARD [MAXMODULES]: long form of the texts, NB cells a file, files <PKGC>.<TAG>B<4 digits> (env PKGC).
CELLS.jsonl: one line a cell, {"cell": [middle, half widths, start value of the zero, bound, [DC, DY, LR, LM]]}.  For every cell: certificate, its Lean text, then the last test: held.
env CHART: F (far chart, rows_e3f), FW (the same up to the wall of equal masses), W, WW (chart with mu = w^3), P (near chart), and the forms of the last test: N = valid at infinite masses, G, P = one body heavy.
A cell whose last test fails is left out and written to WORKDIR/FAIL_<TAG>_<shard>.tsv: these cells, in this order, are the next list with the next form.
env RETRY=no: a cell that the first kernel refuses is left out; else it is tried again with pk2fast_v6 and, for the set 6,3,8,6, with 6,3,10,6."""
import contextlib, importlib.util, io, json, os, re, runpy, sys, time
from fractions import Fraction as Q
sys.dont_write_bytecode = True; sys.set_int_max_str_digits(0); B = os.path.dirname(os.path.abspath(__file__)) + '/'; PKGC = os.environ.get('PKGC', 'CELLS'); sys.path.insert(0, B + 'kit')
import pk2fast_v2 as FK, emit_lean_v4 as E4, rowp_num_v1 as NU, pk2_gen_v7 as G, pk2_exact_v1 as X, pk2_xg_twin_v3c as XT, pk2_mixtm5_twin_v1 as MT
IN, TAG, NB, SR, W = sys.argv[1], sys.argv[2], int(sys.argv[3]), sys.argv[4], sys.argv[5]; SH, NS = int(sys.argv[6]), int(sys.argv[7]); MX = int(sys.argv[8]) if len(sys.argv) > 8 else 10**9
import math
KW0 = os.environ.get('CHART', 'P') == 'WW'
if KW0: os.environ['CHART'] = 'W'
KG = os.environ.get('CHART', 'P') in ('FWG', 'WWG', 'FWP', 'WWP'); KP = os.environ.get('CHART', 'P') in ('FWP', 'WWP'); KGW = os.environ.get('CHART', 'P') in ('WWG', 'WWP'); os.environ['CHART'] = {'FWG': 'FW', 'WWG': 'W', 'FWP': 'FW', 'WWP': 'W'}.get(os.environ.get('CHART', 'P'), os.environ.get('CHART', 'P'))
if KP:
    _sp = importlib.util.spec_from_file_location('pnumf', B + 'rows/pnum_v1.py'); PNM = importlib.util.module_from_spec(_sp); _sp.loader.exec_module(PNM)
CHART = os.environ.get('CHART', 'P'); assert CHART in ('P', 'F', 'W', 'FW', 'FN', 'WN', 'FWN', 'WWN'), CHART; FAR = CHART in ('F', 'W', 'FW', 'FN', 'WN', 'FWN', 'WWN'); WCH = CHART in ('W', 'WN', 'WWN'); ZW = CHART == 'FW'; NEW = CHART in ('FN', 'WN', 'FWN', 'WWN'); WALLN = CHART in ('FWN', 'WWN'); ROWS = (lambda p: B + 'rows/rows_e3w_v1.py' if p.endswith('rows_e3w_v1.py') else B + p)({'P': 'rows/rows_e3p_v1.py', 'F': 'rows/rows_e3f_v1.py', 'W': 'rows/rows_e3w_v1.py', 'FW': 'rows/rows_e3f_v1.py', 'FN': 'rows/rows_e3f_v1.py', 'WN': 'rows/rows_e3w_v1.py', 'FWN': 'rows/rows_e3f_v1.py', 'WWN': 'rows/rows_e3w_v1.py'}[CHART]); NN, NE, CH = {'P': (12, 13, 'ChartE3PV1'), 'F': (11, 14, 'ChartE3FV1'), 'W': (11, 14, 'ChartE3WV1'), 'FW': (11, 14, 'ChartE3FV1'), 'FN': (11, 16, 'ChartE3FV1'), 'WN': (11, 16, 'ChartE3WV1'), 'FWN': (11, 16, 'ChartE3FV1'), 'WWN': (11, 16, 'ChartE3WV1')}[CHART]; PKP = PKGC.replace('.', '/'); os.makedirs(W, exist_ok=True); os.makedirs(SR + '/' + PKP, exist_ok=True); C = [json.loads(l) for l in open(IN)]; MOD = [(k, min(k + NB, len(C))) for k in range(0, len(C), NB)]
name = lambda n: '%sC%05d' % (TAG, n)
if SH == 0 and C and 'id' in C[0]:
    with open(W + '/MAP_%s.tsv' % TAG, 'w') as o:
        o.write('#cell\tmodule\troot\tid\tcentre(mu,eta,ka)\thalf\tprm\n'); [o.write('%s\t%sB%04d\t%s\t%s\t%s\t%s\t%s\n' % (name(n), TAG, b, C[n]['root'], C[n]['id'], ','.join(C[n]['cell'][0]), ','.join(C[n]['cell'][1]), ','.join(map(str, C[n]['cell'][4])))) for b, (i, k) in enumerate(MOD) for n in range(i, k)]
MEM = {}; E4.write_new = lambda p, t, *a, **k: MEM.__setitem__(os.path.basename(str(p)), t); KS = {}; tc = '%s/t_%s_%d.json' % (W, TAG, SH); av = sys.argv
KS6 = {}
def CELL6(key, *a, **k):
    if 'V6' not in KS6:
        import pk2fast_v6; KS6['V6'] = pk2fast_v6
    key = tuple(key); K = KS6.get(key) or KS6.setdefault(key, KS6['V6'].Kernel(ROWS, *key)); return K.cell(*a, **k)
def CELLOV(K, key, *a, **k):
    try: r = K.cell(*a, **k)
    except AssertionError as ex:
        if 'field overflow' not in str(ex): raise
        r = dict(rc=96, worst='field overflow')
    if r['rc'] == 0 or os.environ.get('RETRY') == 'no': return r
    for q in ((tuple(key), (6, 3, 10, 6)) if tuple(key) == (6, 3, 8, 6) else (tuple(key),)):
        try: r2 = CELL6(q, *a, **k)
        except AssertionError as ex: r2 = dict(rc=97, worst=str(ex)[:60].replace('\t', ' '))
        if r2['rc'] == 0: return r2
    return r

def run(f, *a):
    sys.argv = [f, *a]
    try:
        with contextlib.redirect_stdout(io.StringIO()): runpy.run_path(B + 'kit/' + f, run_name='__main__')
    except SystemExit as e:
        if e.code not in (None, 0): raise RuntimeError('%s failed: %s' % (f, e.code))
    finally: sys.argv = av
NZF = {'FN': B + 'rows/nz_holdfn_v1.py', 'WN': B + 'rows/nz_holdw_v2.py', 'FWN': B + 'rows/nz_holdfn_v1.py', 'WWN': B + 'rows/nz_holdw_v2.py'}.get(CHART) or B + {'P': 'rows/nz_holdp_v1.py', 'F': 'rows/nz_holdf_v1.py', 'W': 'rows/nz_holdw_v1.py', 'FW': 'rows/nz_holdf_v1.py'}[CHART]
if KGW or KW0: NZF = B + 'rows/nz_holdw_v1.py'
s_ = importlib.util.spec_from_file_location('nzm', NZF); SP = importlib.util.module_from_spec(s_); s_.loader.exec_module(SP)
P_ = G.Prog(); x_ = [G.Reg(P_, P_.var(a)) for a in range(NN)]; p_ = [G.Reg(P_, P_.var(NN + b)) for b in range(3)]; NO = [r.i for r in SP.nz(x_, p_)]; NBD = P_.ins[NN + 3:]
def discs(c):
    N, S, WD = NN, 64, c['wd']; KR = MT.mk_kit(c['LR'], S, 192); IR = XT.MixI(KR); OR = XT.XOpsG(IR, 10); t6 = MT.monos(c['DC']); tp = lambda st: [(int(a), int(b)) for a, b in st]; rad = c['radN']
    par = [XT.gparX(KR, [(tuple(t), int(v)) for t, v in cs]) for cs in c['pcs']] + [XT.gdataX(KR, WD, t6, tp(st)) for st in c['par_st']]; env = par + [XT.gwiden(XT.gdataX(KR, WD, t6, tp(c['cen_st'][l])), rad[l] + rad[N + l]) for l in range(N)]
    inp = lambda a: 2 * N + 3 + a if a < N else a - N
    QQ = G.varsP(2 * N + 3) + [('add', 3 + j, N + 3 + j) for j in range(N)] + [G.relocIns(N + 3, 3 * N + 3, inp, t) for t in NBD]; regs = X.tvalues(OR, env, QQ); cs = []; n6 = MT.nmon(c['LR'])
    for i in range(NE):
        m = X.tget(OR, regs, G.rmap(N + 3, 3 * N + 3, inp, NO[i])); r = m.cs[0].b.raw if m.cs else b'\0' * (32 * n6); g = lambda j: int.from_bytes(r[16 * j:16 * j + 16], 'little', signed=True); a, b = g(0), g(n6)
        cs.append((a, b, S, int(XT.gmagN(IR, XT.gsub(IR, m, XT.gcstD(IR, a, b, S))))))
    return cs
ql = lambda v: '%d / %d' % (Q(v).numerator, Q(v).denominator)
TOP = 'lDq lz lk lh mc0 ld0 r0 mc1 ld1 r1 mc2 ld2 r2'.split(); SLO, SHI = Q(975057921444245, 2 ** 50), Q(975057921444246, 2 ** 50)
def hold(D):
    """exact copy of BA2R.hGood / hKill; returns (numbers, smallest total in units mu^2 ka e^2)"""
    o = dict(lDq=NU.L(D[2]), lz=NU.L(D[6]), lk=NU.L(D[7]), lh=(Q(1) if ZW or KW0 else NU.L(D[11]))); o.update(dict(lS=NU.L(D[13])) if FAR else {}); assert not FAR or ((WCH or D[9][0] - D[9][2] > 0) and NU.lo(D[13], o['lS'])), 'mu or S'; assert all(v > 0 for v in o.values()), 'Dq / z / k / mu+eta reaches 0: %s' % {k: float(v) for k, v in o.items()}
    assert NU.lo(D[2], o['lDq']) and NU.lo(D[6], o['lz']) and NU.lo(D[7], o['lk']) and (ZW or KW0 or NU.lo(D[11], o['lh'])), 'lo'; qd = []
    for j, i in enumerate((0, 1, 12)): c, mc, ld, r = NU.quot(D[i], D[2]); assert NU.quotChk(D[i], D[2], mc, ld, r), 'quotChk'; o.update({'mc%d' % j: mc, 'ld%d' % j: ld, 'r%d' % j: r}); qd.append((c[0], c[1], r))
    (eL, eH), (mL, mH), (kL, kH) = [(D[i][0] - D[i][2], D[i][0] + D[i][2]) for i in (8, 9, 10)]; assert min(eL, mL, kL) >= 0, 'interval'
    up = lambda k, a, b: a if k == 0 else -a / 2 + (max(-SLO * b, -SHI * b) if k == 1 else max(SLO * b, SHI * b)); tm = lambda lo, hi, v: lo * v if v >= 0 else hi * v; T = []
    for k in range(3): V = lambda d: 1 - up(k, d[0], d[1]) - d[2]; T.append(tm(mL**4, mH**4, V(qd[2])) + tm(mL**2 * eL**2, mH**2 * eH**2, V(qd[0])) + tm(kL * mL**2 * eL**2, kH * mH**2 * eH**2, V(D[4])) + tm(mL**2, mH**2, V(qd[1])) + tm(kL * mL**2, kH * mH**2, V(D[5])) + tm(kL * eL**2, kH * eH**2, V(D[3])))
    s = min(T) / (mH**2 * kH * eH**2); assert s >= 0, 'HOLD %.3f' % float(s); return o, s
TOPN = TOP + 'mc3 ld3 r3 lD'.split()
def holdN(D):
    """CHART FN / WN: exact copy of BA2R.fGood / FGRPN1.E3W.fGoodW on the old numbers and of FGRPN1.HN.hKillN on the discs reN (dP) (reN 13 = quantity 14 = N, reN 14 = quantity 15 = D):
    quotients (0, 2), (1, 2), (12, 2), (14, 15), lD with (d 15).lo lD and 0 < lD, eL, kL >= 0, mu interval cut at 0, totN k >= 0 for k = 0, 1, 2; returns (numbers, smallest totN)"""
    o = dict(lDq=NU.L(D[2]), lz=NU.L(D[6]), lk=NU.L(D[7]), lh=(Q(1) if WALLN else NU.L(D[11])), lS=NU.L(D[13])); assert (WCH or D[9][0] - D[9][2] > 0) and NU.lo(D[13], o['lS']), 'mu or S'; assert all(v > 0 for v in o.values()), 'Dq / z / k / mu+eta / S reaches 0: %s' % {k: float(v) for k, v in o.items()}
    assert NU.lo(D[2], o['lDq']) and NU.lo(D[6], o['lz']) and NU.lo(D[7], o['lk']) and (WALLN or NU.lo(D[11], o['lh'])), 'lo'; qd = []
    for j, (i, i2) in enumerate(((0, 2), (1, 2), (12, 2), (14, 15))): c, mc, ld, r = NU.quot(D[i], D[i2]); assert NU.quotChk(D[i], D[i2], mc, ld, r), 'quotChk %d' % j; o.update({'mc%d' % j: mc, 'ld%d' % j: ld, 'r%d' % j: r}); qd.append((c[0], c[1], r))
    o['lD'] = NU.L(D[15]); assert o['lD'] > 0 and NU.lo(D[15], o['lD']), 'D reaches 0'
    (eL, eH), (mL, mH), (kL, kH) = [(D[i][0] - D[i][2], D[i][0] + D[i][2]) for i in (8, 9, 10)]; mL = max(mL, Q(0)); assert min(eL, kL) >= 0, 'interval'
    up = lambda k, a, b: a if k == 0 else -a / 2 + (max(-SLO * b, -SHI * b) if k == 1 else max(SLO * b, SHI * b)); tm = lambda lo, hi, v: lo * v if v >= 0 else hi * v; T = []
    for k in range(3):
        V = lambda d: 1 - up(k, d[0], d[1]) - d[2]; Wq = lambda d: -up(k, -d[0], -d[1]) - d[2]
        T.append((tm(mL**2, mH**2, V(qd[2])) + tm(eL**2, eH**2, V(qd[0])) + tm(kL * eL**2, kH * eH**2, V(D[4]))) + (V(qd[1]) + tm(kL, kH, V(D[5])) + tm(kL * eL**2, kH * eH**2, Wq(qd[3]))) + ((Q(0) if k == 0 else Q(3, 2)) * kL * eL**2 / mH**2 if mH != 0 else Q(0)))
    s = min(T); assert s >= 0, 'HOLD %.4g' % float(s); return o, s
def isq_lo(X): return Q(math.isqrt(int(X * 2 ** 80)), 2 ** 40)
def isq_hi(X): return Q(math.isqrt(int(X * 2 ** 80)) + 1, 2 ** 40)
def rup(x, k=30): x = Q(x); return Q(-((-x.numerator * 2 ** k) // x.denominator), 2 ** k)
def rdn(x, k=30): x = Q(x); return Q((x.numerator * 2 ** k) // x.denominator, 2 ** k)
def holdG(D):
    """CHART FWG / WWG (kind G, FGRPN1.HG.hKillG): numbers of ZPW.fGoodW / ZPWE.fGoodWW (lh = 1) and GNum (t, k, M, m);
    orientation 0 = testG0 (body 3 of the chart heavy), 1 = testG1 (body 2 heavy); exact copies of the Lean tests"""
    o = dict(lDq=NU.L(D[2]), lz=NU.L(D[6]), lk=NU.L(D[7]), lh=Q(1), lS=NU.L(D[13])); assert (KGW or D[9][0] - D[9][2] > 0) and NU.lo(D[13], o['lS']), 'mu or S'
    assert all(v > 0 for v in o.values()), 'good: %s' % {k: float(v) for k, v in o.items() if not v > 0}
    assert NU.lo(D[2], o['lDq']) and NU.lo(D[6], o['lz']) and NU.lo(D[7], o['lk']), 'lo'; qd = []
    for j, i in enumerate((0, 1, 12)): c, mc, ld, r = NU.quot(D[i], D[2]); assert NU.quotChk(D[i], D[2], mc, ld, r), 'quotChk'; o.update({'mc%d' % j: mc, 'ld%d' % j: ld, 'r%d' % j: r}); qd.append((c[0], c[1], r))
    r02, r12, r01 = qd[0], qd[1], qd[2]; r03, r13, r23 = D[4], D[5], D[3]
    eL, mH, kL, kH = D[8][0] - D[8][2], D[9][0] + D[9][2], D[10][0] - D[10][2], D[10][0] + D[10][2]; assert eL > 0 and mH >= 0, 'e / mu'
    six = [r01, r02, r03, r12, r13, r23]; M = rup(max(isq_hi(d[0] ** 2 + d[1] ** 2) + d[2] for d in six))
    for d in six: assert M - d[2] >= 0 and d[0] ** 2 + d[1] ** 2 <= (M - d[2]) ** 2, 'M'
    def tryo(heavy, t):
        m = rdn(min(isq_lo(d[0] ** 2 + d[1] ** 2) - d[2] for d in heavy))
        if not m > 0 or not all(m + d[2] >= 0 and (m + d[2]) ** 2 <= d[0] ** 2 + d[1] ** 2 for d in heavy): return None
        k = rup(M / m); p = 1 - k * (3 * t + 2 * t ** 2)
        ok = t > 0 and 2 * t <= 1 and k >= 0 and p > 0 and 2 * (k * (2 * t + 2 * t ** 2)) * (2 * t) ** 4 <= p and 2 * (k * (7 * t + 5 * t ** 2)) * (2 * t) ** 2 <= p and M <= k * m
        return dict(t=t, k=k, M=M, m=m) if ok else None
    if KP:
        for go, ex in ((0, True), (1, False)):
            try: o['N'] = PNM.pnum(NU, PNM.PHI, D, None, ex); o['go'] = go; return o, Q(0)
            except AssertionError: pass
        raise AssertionError('P fails (both orientations)')
    gg, go = None, 0
    if kL > 0:
        t0 = rup((mH ** 2 + mH ** 2 / eL ** 2 + 1) / kL); gg = tryo([r03, r13, r23], t0) if mH ** 2 + mH ** 2 / eL ** 2 + 1 <= t0 * kL else None
    if gg is None:
        go = 1; t1 = rup(mH ** 2 + mH ** 2 / eL ** 2 + kH); gg = tryo([r02, r12, r23], t1)
    assert gg is not None, 'G fails (both orientations)'
    o['g'] = gg; o['go'] = go; return o, Q(0)
def kgfix(txt, o):
    if KW0:
        a1 = 'FGRPN1.E3W.fGoodW (BA2R.dP'; a2 = 'theorem held : FGRPN1.E3W.HeldW T := FGRPN1.E3W.heldW_of '; assert txt.count(a1) == 1 and txt.count(a2) == 1
        return txt.replace(a1, 'ZPWE.fGoodWW (BA2R.dP').replace(a2, 'theorem held : ZPWE.HeldWW T := ZPWE.heldWW_of ')
    if not KG: return txt
    if KP: gdef, gv, kill, sfx = 'def N : ENDTS1.HVG.PNum :=\n  %s\n' % o['N'], 'N', 'FGRPN1.HG.hKillP', 'P'
    else:
        g = o['g']; gdef, gv, kill, sfx = 'def g : FGRPN1.HG.GNum where\n  t := %s\n  k := %s\n  M := %s\n  m := %s\n' % (ql(g['t']), ql(g['k']), ql(g['M']), ql(g['m'])), 'g', 'FGRPN1.HG.hKillG', 'G'
    txt = txt.replace('theorem disc_test :', gdef + 'theorem disc_test :', 1).replace('BA2R.hKill (BA2R.dP T.K.S cs) a)', '%s (BA2R.dP T.K.S cs) a %s)' % (kill, gv))
    if KGW:
        txt = txt.replace('FGRPN1.E3W.fGoodW (BA2R.dP', 'ZPWE.fGoodWW (BA2R.dP')
        txt = re.sub(r'theorem held : FGRPN1\.E3W\.HeldW T := FGRPN1\.E3W\.heldW_of (.*) disc_test chk', r'theorem held : FGRPN1.HG.HeldWWG T := FGRPN1.HG.heldWW%s_of \1 %s disc_test chk' % (sfx, gv), txt)
    else:
        txt = re.sub(r'theorem held : ZPW\.HeldFW T := ZPW\.heldFW_of (.*) disc_test chk', r'theorem held : FGRPN1.HG.HeldFWG T := FGRPN1.HG.heldFW%s_of \1 %s disc_test chk' % (sfx, gv), txt)
    return re.sub(r'/-- smallest hold total [^\n]*-/', '/-- kind G (%s): orientation %d (0: body 3 of the chart heavy, T1P y; 1: body 2 heavy, T1P (sw23 y)) -/' % ('kill P' if KP else 'one body heavy', o['go']), txt)
def wrap(m, c, h, K, hK, cs, o, last):
    q = lambda v: ', '.join(str(int(Q(a) * 2 ** 64)) for a in v); assert all((Q(a) * 2 ** 64).denominator == 1 for a in list(c) + list(h)); pass
    return '''namespace %(PKGC)s.%(m)s
open MixHoTM.V0 MixHoTM.Sem MixHoTM.Eval MixHoTM.ChkE MixHoTM.KG MixHoTM.Chk MixHoTM.Kill MixTM5 MixTMS MixTMKitsW192 PK2 PK2.RG PK2.%(CH)s
noncomputable def T : PTube1 where
  K := %(K)s
  hK := %(hK)s
  wd := %(P)s.wd
  tsP := %(P)s.ts6
  tsL := %(P)s.tsY
  pcs := %(P)s.pcs
  parSt := %(P)s.parSt
  lamSt := %(P)s.lamSt
  cenSt := %(P)s.cenSt
  radN := %(P)s.radN
  N := NX
  body := body
  outB := outB
  al := 0
def c : ℤ × ℤ × ℤ := (%(c)s)
def h : ℤ × ℤ × ℤ := (%(h)s)
theorem ok : T.OK where
  shape := by decide +kernel
  hpar := by decide +kernel
  hk := %(P)s.hk
  hwf := hwf
  tube := fun q => by
    obtain ⟨y, h1, h2, h3, h4⟩ := %(P)s.tube q
    exact ⟨y, h1, h2, h3, h4⟩
theorem okc : OKC T c h where
  ok := ok
  hpcs := by decide +kernel
  hpos := by decide +kernel
  hB := by decide +kernel
  hcen1 := by decide +kernel
  hsgd := hsgd_of_cenL1 T %(HMF)s (by decide +kernel)
noncomputable def cs : List (ℤ × ℤ × ℕ × ℕ) := [%(cs)s]
/-- %(NOTE)s -/
def a : %(ATY)s where
  %(top)s
theorem disc_test : Q012T1.discTestS T.K T.hK T.wd T.tsP T.tsL T.pcs T.parSt T.lamSt T.cenSt T.radN T.N %(PG)s.nzBody %(PG)s.nzOut 10 %(NE)d cs = true := by decide +kernel
theorem chk : (%(GD)s && %(KL)s) = true := by decide +kernel
/-- **the cell is held** -/
theorem held : %(HD)s T := %(HO)s okc rfl rfl rfl %(P)s.hpcs %(HQ)s cs a %(LS)sdisc_test chk
end %(PKGC)s.%(m)s
#print axioms %(PKGC)s.%(m)s.held
''' % dict(m=m, PKGC=PKGC, CH=CH, NE=NE, PG=(('FGRPN1.E3W.HoldWNProg' if WCH else 'FGRPN1.HN.HoldFNProg') if NEW else 'FGRPN1.E3W.HoldWProg' if WCH else 'BA2R.HoldFProg' if FAR else 'BA2R.HoldPProg'), HD=(('ZPWE.HeldWW' if WCH else 'ZPW.HeldFW') if WALLN else 'FGRPN1.E3W.HeldW' if WCH else 'ZPW.HeldFW' if ZW else 'BA2R.HeldF' if FAR else 'BA2R.HeldH'), HO=(('ZPWE.heldWWN_of' if WCH else 'ZPW.heldFWN_of') if WALLN else ('FGRPN1.HN.heldWN_of' if WCH else 'FGRPN1.HN.heldFN_of') if NEW else 'FGRPN1.E3W.heldW_of' if WCH else 'ZPW.heldFW_of' if ZW else 'BA2R.heldF_of' if FAR else 'BA2R.heldH_of'), HQ=(('FGRPN1.HN.KitN.hQWN' if WCH else 'FGRPN1.HN.KitN.hQFN') if NEW else 'FGRPN1.E3W.Kit.hQW' if WCH else 'BA2R.Kit.hQF' if FAR else 'BA2R.Kit.hQ'), LS='(%s) ' % ql(o['lS']) if FAR else '', GD=((('ZPWE.fGoodWW' if WCH else 'ZPW.fGoodW') if WALLN else 'FGRPN1.E3W.fGoodW' if WCH else 'ZPW.fGoodW' if ZW else 'BA2R.fGood') + ' (BA2R.dP T.K.S cs) %s (%s)' % ('a.old' if NEW else 'a', ql(o['lS'])) if FAR else 'BA2R.hGood (BA2R.dP T.K.S cs) a'), KL=('FGRPN1.HN.hKillN (FGRPN1.HN.reN (BA2R.dP T.K.S cs)) a' if NEW else 'BA2R.hKill (BA2R.dP T.K.S cs) a'), ATY=('FGRPN1.HN.HNumN' if NEW else 'BA2R.HNum'), NOTE=(('smallest new total (FGRPN1.HN.totN) %.4g (must be at least 0)' % float(last)) if NEW else ('smallest hold total %.3f, in units mu^2 ka e^2 (must be at least 0)' % float(last))), P='PK2.' + m, HMF=('MWBFK.Deg8V2.hMF10' if DEG8 else 'MWBFK.KitLowV1.hMF6' + ('_5' if DC5 else '') if K[1:] == '6' else 'BA2R.Kit.hMF' + K[1:]), MF=K[1:], K=K, hK=hK, c=q(c), h=q(h), cs=', '.join('(%d, %d, %d, %d)' % t for t in cs), last=float(last), top='\n  '.join('%s := %s' % (k, ql(o[k])) for k in (TOPN if NEW else TOP)))
t0 = time.time(); new = nc = 0; bad = []
for b, (i, k) in enumerate(MOD[:MX]):
    if b % NS != SH: continue
    bm = '%sB%04d' % (TAG, b); fn = '%s/%s/%s.lean' % (SR, PKP, bm)
    if os.path.exists(fn): continue
    imp, body = ((['BA2R.CellFV1', 'ZPW.E3WWall2V1'] if WCH else ['BA2R.CellFV1', 'ZPW.HoldWNV1']) if WALLN else (['BA2R.CellFV1', 'FGRPN1.E3W.HeldW3V1', 'FGRPN1.HN.HeldWNV1'] if WCH else ['BA2R.CellFV1', 'FGRPN1.HN.HeldFNV1']) if NEW else ['BA2R.CellFV1', 'FGRPN1.E3W.HeldW3V1'] if WCH else ['ZPW.FarV1'] if ZW else ['BA2R.CellFV1' if FAR else 'BA2R.CellHV1']), []; own = {'PK2.%s%s' % (name(n), s) for n in range(i, k) for s in ('', 'K', 'R', 'T')}
    if KW0: imp = ['BA2R.CellFV1', 'ZPW.E3WWall2V1']
    if KG: imp = ['FGRPN1.HG.WallPCellV1'] if KP else ['FGRPN1.HG.WallWGCellV1' if KGW else 'FGRPN1.HG.WallGCellV1']
    for n in range(i, k):
        c, h, x, w, prm = C[n]['cell'][:5]; m = name(n); DEG8 = int(prm[0]) == 8; DC5 = int(prm[0]) == 5; assert not DEG8 or int(prm[2]) == 10, 'degree 8 only with the set 10'; imp += ['MWBFK.KitLowV1'] if int(prm[2]) == 6 and 'MWBFK.KitLowV1' not in imp else []; assert int(prm[2]) != 6 or int(prm[0]) in (5, 6), 'kit K6 only with centre degree 5 or 6'; imp += ['MWBFK.Deg8V2'] if DEG8 and 'MWBFK.Deg8V2' not in imp else []; key = tuple(prm[:4]); K = KS.get(key) or KS.setdefault(key, FK.Kernel(ROWS, *key)); r = CELLOV(K, key, [float(Q(a)) for a in c], [float(Q(a)) for a in h], [complex(u, v) for u, v in x], certout=True)
        if r['rc'] != 0: bad.append((m, 'cert rc %d %s' % (r['rc'], r.get('worst')))); continue
        cs = discs(r['cert']); D = [(Q(a, 2 ** e), Q(v, 2 ** e), Q(rx, 2 ** 64)) for a, v, e, rx in cs]
        try:
            o, last = holdG(D) if KG else holdN(D) if NEW else hold(D)
        except AssertionError as ex: bad.append((m, str(ex))); continue
        json.dump(r['cert'], open(tc, 'w')); MEM.clear(); run('emit_lean1_v2dc.py', tc, CH, m, '/MEM'); g = re.search(r'chart_tube1 (\S+) (\S+) (\S+) (\S+) ', MEM[m + 'T.lean'])
        for s in ('', 'K', 'R', 'T'):
            body.append('-- ==== %s%s ====' % (m, s))
            for ln in MEM['%s%s.lean' % (m, s)].splitlines():
                q = re.match(r'^import\s+(\S+)\s*$', ln)
                if q:
                    if q.group(1) not in own and q.group(1) not in imp: imp.append(q.group(1))
                elif ln.startswith('theorem hpcs :') and ln.endswith(':= by decide +kernel'):
                    kt = re.search(r'inMF (K\d+) ', ln).group(1); body.append(ln.replace(':= by decide +kernel', ':= PK2.StdPcsV1.hpcs_std %s %s.mem_%s _ _ _ _ _ _' % (kt, 'MWBFK.KitLowV1' if kt == 'K6' else 'PK2.StdPcsV1', kt)))
                elif not re.match(r'^set_option\s+(autoImplicit|maxRecDepth|maxHeartbeats)\b', ln) and not ln.startswith('#print axioms'): body.append(ln)
        body.append(kgfix(wrap(m, c, h, g.group(1), g.group(3), cs, o, last), o)); nc += 1
    with open(fn + '.part', 'w') as o: o.write(''.join('import %s\n' % a for a in imp) + 'set_option autoImplicit false\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n/-! # %s.%s (%s): cells %s .. %s (chart %s), each held.  Standard axioms only. -/\n' % (PKGC, bm, ('far kill FGRPN1.HN, form %s' % CHART) if NEW else 'generated from the list of cells', name(i), name(k - 1), CH) + '\n'.join(body) + '\n')
    os.replace(fn + '.part', fn); new += 1
if bad: open('%s/FAIL_%s_%d.tsv' % (W, TAG, SH), 'a').write(''.join('%s\t%s\n' % z for z in bad))
print('cells', len(C), 'modules', len(MOD), 'written here', new, 'cells here', nc, 'failed', bad[:4], 'secs %.1f' % (time.time() - t0))
