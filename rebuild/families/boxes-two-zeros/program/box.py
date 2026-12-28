"""box.py CERTDIR SRCDIR WORKDIR NAME..: long form of the texts of boxes with two zeros: from the certificate CERTDIR/NAME.json the Lean text of the certificate and the last test: held.  env J = pivot of the pair form (2 or 4), CH4 = chart of the doubled system,
CHK = shared file with the two facts about that chart, WALLP = 1 or 2: the forms of the last test at the wall of equal masses."""
import contextlib, importlib.util, io, json, os, re, runpy, sys, time
from fractions import Fraction as Q
sys.dont_write_bytecode = True; sys.set_int_max_str_digits(0); B = os.path.dirname(os.path.abspath(__file__)) + '/'; sys.path.insert(0, B + 'kit')
import pk2fast_v2 as FK, emit_lean_v4 as E4, rowp_num_v1 as NU, pk2_gen_v7 as G, pk2_exact_v1 as X, pk2_xg_twin_v3c as XT, pk2_mixtm5_twin_v1 as MT
PKG = os.environ.get('PKG', 'WHPF'); JJ = int(os.environ.get('J', '2')); assert JJ in (2, 3, 4, 10), JJ; JGEN = JJ != 2 or os.environ.get('JGEN', '0') == '1'
WALLP = int(os.environ.get("WALLP", "0")); assert WALLP in (0, 1, 2) and (not WALLP or JJ == 4), "WALLP 0 / 1 (ZPW.heldPF4W_of, fGood) / 2 (ZPW.heldPF4WG_of, fGoodW: no bound on mu + eta)"
CD, SR, W = sys.argv[1:4]; NUM = 'NUM' in sys.argv; NAMES = [a for a in sys.argv[4:] if a != 'NUM']; SH = os.getpid(); TAG = 'PF'; FAR = True; os.makedirs(W, exist_ok=True); os.makedirs(SR + '/' + PKG, exist_ok=True); import pair_lib_v1 as PL
NN, CH = 11, ('ChartE3FPV1' if JJ == 2 else os.environ['CH4'])
MEM = {}; E4.write_new = lambda p, t, *a, **k: MEM.__setitem__(os.path.basename(str(p)), t); KS = {}; tc = '%s/t_%s_%d.json' % (W, TAG, SH); av = sys.argv
def run(f, *a):
    sys.argv = [f, *a]
    try:
        with contextlib.redirect_stdout(io.StringIO()): runpy.run_path(B + 'kit/' + f, run_name='__main__')
    except SystemExit as e:
        if e.code not in (None, 0): raise RuntimeError('%s failed: %s' % (f, e.code))
    finally: sys.argv = av
s_ = importlib.util.spec_from_file_location('nzm', B + 'rows/nz_holdf_v1.py'); SP = importlib.util.module_from_spec(s_); s_.loader.exec_module(SP)
P_ = G.Prog(); x_ = [G.Reg(P_, P_.var(a)) for a in range(NN)]; p_ = [G.Reg(P_, P_.var(NN + b)) for b in range(3)]; NO = [r.i for r in SP.nz(x_, p_)]; NBD = P_.ins[NN + 3:]
BP = PL.pair_body(11, JJ, [tuple(t) for t in NBD]); ST = PL.pair_t(11, JJ, [tuple(t) for t in NBD])[1]; ODD = [ST[o][1] is not None for o in NO]; OP = [ST[o][0] for o in NO] + [ST[o][1] if ST[o][1] is not None else 0 for o in NO] + [21]
def discs(c):
    N, S, WD = 22, 64, c['wd']; KR = MT.mk_kit(c['LR'], S, 192); IR = XT.MixI(KR); OR = XT.XOpsG(IR, 10); t6 = MT.monos(c['DC']); tp = lambda st: [(int(a), int(b)) for a, b in st]; rad = c['radN']
    par = [XT.gparX(KR, [(tuple(t), int(v)) for t, v in cs]) for cs in c['pcs']] + [XT.gdataX(KR, WD, t6, tp(st)) for st in c['par_st']]; env = par + [XT.gwiden(XT.gdataX(KR, WD, t6, tp(c['cen_st'][l])), rad[l] + rad[N + l]) for l in range(N)]
    inp = lambda a: 2 * N + 3 + a if a < N else a - N
    QQ = G.varsP(2 * N + 3) + [('add', 3 + j, N + 3 + j) for j in range(N)] + [G.relocIns(N + 3, 3 * N + 3, inp, t) for t in BP]; regs = X.tvalues(OR, env, QQ); cs = []; n6 = MT.nmon(c['LR'])
    for i in range(29):
        m = X.tget(OR, regs, G.rmap(N + 3, 3 * N + 3, inp, OP[i])); r = m.cs[0].b.raw if m.cs else b'\0' * (32 * n6); g = lambda j: int.from_bytes(r[16 * j:16 * j + 16], 'little', signed=True); a, b = g(0), g(n6)
        cs.append((a, b, S, int(XT.gmagN(IR, XT.gsub(IR, m, XT.gcstD(IR, a, b, S))))))
    return cs
def combine(cs):
    D = [(Q(a, 2 ** e), Q(v, 2 ** e), Q(rx, 2 ** 64)) for a, v, e, rx in cs]; s = abs(D[28][0]) + abs(D[28][1]) + D[28][2]; h = NU.up(NU.usq(s), 30); assert h * h >= s
    return h, [(D[i][0], D[i][1], D[i][2] + h * (abs(D[14 + i][0]) + abs(D[14 + i][1]) + D[14 + i][2])) if ODD[i] else D[i] for i in range(14)]
ql = lambda v: '%d / %d' % (Q(v).numerator, Q(v).denominator)
TOP = 'lDq lz lk lh mc0 ld0 r0 mc1 ld1 r1 mc2 ld2 r2'.split(); SLO, SHI = Q(975057921444245, 2 ** 50), Q(975057921444246, 2 ** 50)
def hold(D):
    """exact copy of BA2R.hGood / hKill; returns (numbers, smallest total in units mu^2 ka e^2)"""
    o = dict(lDq=NU.L(D[2]), lz=NU.L(D[6]), lk=NU.L(D[7]), lh=(Q(1) if WALLP == 2 else NU.L(D[11]))); o.update(dict(lS=NU.L(D[13])) if FAR else {}); assert not FAR or (D[9][0] - D[9][2] > 0 and NU.lo(D[13], o['lS'])), 'mu or S'; assert all(v > 0 for v in o.values()), 'Dq / z / k / mu+eta reaches 0: %s' % {k: float(v) for k, v in o.items()}
    assert NU.lo(D[2], o['lDq']) and NU.lo(D[6], o['lz']) and NU.lo(D[7], o['lk']) and (WALLP == 2 or NU.lo(D[11], o["lh"])), "lo"; qd = []
    for j, i in enumerate((0, 1, 12)): c, mc, ld, r = NU.quot(D[i], D[2]); assert NU.quotChk(D[i], D[2], mc, ld, r), 'quotChk'; o.update({'mc%d' % j: mc, 'ld%d' % j: ld, 'r%d' % j: r}); qd.append((c[0], c[1], r))
    (eL, eH), (mL, mH), (kL, kH) = [(D[i][0] - D[i][2], D[i][0] + D[i][2]) for i in (8, 9, 10)]; assert min(eL, mL, kL) >= 0, 'interval'
    up = lambda k, a, b: a if k == 0 else -a / 2 + (max(-SLO * b, -SHI * b) if k == 1 else max(SLO * b, SHI * b)); tm = lambda lo, hi, v: lo * v if v >= 0 else hi * v; T = []
    for k in range(3): V = lambda d: 1 - up(k, d[0], d[1]) - d[2]; T.append(tm(mL**4, mH**4, V(qd[2])) + tm(mL**2 * eL**2, mH**2 * eH**2, V(qd[0])) + tm(kL * mL**2 * eL**2, kH * mH**2 * eH**2, V(D[4])) + tm(mL**2, mH**2, V(qd[1])) + tm(kL * mL**2, kH * mH**2, V(D[5])) + tm(kL * eL**2, kH * eH**2, V(D[3])))
    s = min(T) / (mH**2 * kH * eH**2); assert s >= 0, 'HOLD %.3f' % float(s); return o, s
CHK = os.environ.get('CHK', PKG + '.ChartKit%dV1' % JJ)   # J = 4: shared module with body_eq4 / out_eq4 of PK2.<CH4> (built once in my tree)
def JTXT(m, o):
    ls = ql(o['lS'])
    if not JGEN:
        return dict(NZB='BA2R.nzPB', NZO='BA2R.nzPO', DF='BA2R.dF', HT='∃ R, BA2R.HeldPF T R',
                    HELD='BA2R.heldPF_of ok rfl rfl rfl PK2.%s.hpcs cs H a (%s) disc_test chk' % (m, ls))
    return dict(NZB='(E3KP.pairBody 11 %d BA2R.HoldFProg.nzBody)' % JJ, NZO='(BA2R.pdOut 11 %d BA2R.HoldFProg.nzBody BA2R.HoldFProg.nzOut)' % JJ, DF='TMHPF.dFJ %d' % JJ,
                HT=("∃ R, ZPW.HeldPFJW 4 (by norm_num) T R" if WALLP else '∃ R, TMHPF.HeldPFJ %d (by norm_num) T R' % JJ), HELD=("ZPW.heldPF4WG_of" if WALLP == 2 else "ZPW.heldPF4W_of" if WALLP else "TMHPF.heldPF%d_of" % JJ) + ' ok rfl %s.body_eq%d %s.out_eq%d PK2.%s.hpcs cs H a (%s) disc_test chk' % (CHK, JJ, CHK, JJ, m, ls))
def wrap(m, K, hK, cs, o, last, HH):
    return '''namespace %(PKG)s.%(m)s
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
theorem ok : T.OK where
  shape := by decide +kernel
  hpar := by decide +kernel
  hk := %(P)s.hk
  hwf := hwf
  tube := fun q => by
    obtain ⟨y, h1, h2, h3, h4⟩ := %(P)s.tube q
    exact ⟨y, h1, h2, h3, h4⟩
noncomputable def cs : List (ℤ × ℤ × ℕ × ℕ) := [%(cs)s]
noncomputable def H : ℚ := %(HH)s
/-- smallest hold total %(last).3f, in units mu^2 ka e^2 (must be at least 0) -/
def a : BA2R.HNum where
  %(top)s
theorem disc_test : Q012T1.discTestS T.K T.hK T.wd T.tsP T.tsL T.pcs T.parSt T.lamSt T.cenSt T.radN T.N %(NZB)s %(NZO)s 10 29 cs = true := by decide +kernel
theorem chk : (BA2R.hOK BA2R.HoldFProg.nzOut H (BA2R.dP T.K.S cs) && BA2R.fGood (%(DF)s H (BA2R.dP T.K.S cs)) a (%(LS)s) && BA2R.hKill (%(DF)s H (BA2R.dP T.K.S cs)) a) = true := by decide +kernel
/-- **the box with two zeros is held** -/
theorem held : %(HT)s := %(HELD)s
end %(PKG)s.%(m)s
#print axioms %(PKG)s.%(m)s.held
''' % dict(m=m, CH=CH, PKG=PKG, **JTXT(m, o), LS=ql(o['lS']), HH=ql(HH), P='PK2.' + m, K=K, hK=hK, cs=', '.join('(%d, %d, %d, %d)' % t for t in cs), last=float(last), top='\n  '.join('%s := %s' % (k, ql(o[k])) for k in TOP))
for m in NAMES:
    c = json.load(open('%s/%s.json' % (CD, m))); t1 = time.time(); cs = discs(c); HH, D = combine(cs)
    try: o, last = hold(D)
    except AssertionError as ex: print(m, 'FAIL', str(ex)[:150], 'H %.3f' % float(HH), 'rel radii', ' '.join('%.2g/%.2g' % (float(d[2]), abs(complex(float(d[0]), float(d[1])))) for d in D[:8]), flush=True); continue
    print(m, 'PASS %.3f' % float(last), 'H %.3f' % float(HH), '%.1f s' % (time.time() - t1), flush=True)
    if NUM: continue
    imp, body = (['BA2R.PairFKitV1'] if not JGEN else ['BA2R.PairFKitV1', 'TMHPF.PairF%dKitV1' % JJ, CHK] + (["ZPW.PairFWGV1"] if WALLP == 2 else ["ZPW.PairFWV1"] if WALLP else [])), []; MEM.clear(); run('emit_lean1_v2dc.py', '%s/%s.json' % (CD, m), CH, m, '/MEM'); g = re.search(r'chart_tube1 (\S+) (\S+) (\S+) (\S+) ', MEM[m + 'T.lean']); own = {'PK2.%s%s' % (m, s) for s in ('', 'K', 'R', 'T')}
    for s in ('', 'K', 'R', 'T'):
        body.append('-- ==== %s%s ====' % (m, s))
        for ln in MEM['%s%s.lean' % (m, s)].splitlines():
            q = re.match(r'^import\s+(\S+)\s*$', ln)
            if q:
                if q.group(1) not in own and q.group(1) not in imp: imp.append(q.group(1))
            elif not re.match(r'^set_option\s+(autoImplicit|maxRecDepth|maxHeartbeats)\b', ln) and not ln.startswith('#print axioms'): body.append(ln)
    if True:   # the chart module text (identical for every box of the chart): kept once in SRCDIR/PK2/<CH4>.lean for the one build in my tree
        cf = '%s/PK2/%s.lean' % (SR, CH); os.makedirs(os.path.dirname(cf), exist_ok=True)
        if not os.path.exists(cf):
            with open(cf + '.part.%d' % SH, 'w') as f: f.write(MEM[CH + '.lean'])
            os.replace(cf + '.part.%d' % SH, cf)
        elif open(cf).read() != MEM[CH + '.lean']: print(m, 'FAIL chart text differs from', cf, flush=True); continue
    wt = wrap(m, g.group(1), g.group(3), cs, o, last, HH); AL = int(c.get('al', 0))
    if AL not in (0, 1, 2) or wt.count('\n  al := 0\n') != 1: print(m, 'FAIL al %s' % c.get('al'), flush=True); continue
    if AL: wt = wt.replace('\n  al := 0\n', '\n  al := %d\n' % AL)
    if WALLP == 2:   # ZPW.heldPF4WG_of: the rational test with ZPW.fGoodW (no bound on mu + eta)
        if wt.count('BA2R.fGood (') != 1: print(m, 'FAIL fGood text', flush=True); continue
        wt = wt.replace('BA2R.fGood (', 'ZPW.fGoodW (')
    body.append(wt); fn ='%s/%s/%s.lean' % (SR, PKG, m)
    with open(fn + '.part', 'w') as f: f.write(''.join('import %s\n' % a for a in imp) + 'set_option autoImplicit false\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n/-! # %s.%s (generated from the box, J = %d): one box of the far row P chart with TWO zeros, held.  Standard axioms only. -/\n' % (PKG, m, JJ) + '\n'.join(body) + '\n')
    os.replace(fn + '.part', fn)
