import contextlib, importlib.util, io, json, os, re, runpy, sys, time
from fractions import Fraction as Q
sys.dont_write_bytecode = True; sys.set_int_max_str_digits(0); B = os.environ['CELLS_KIT'] + '/'; sys.path.insert(0, B + 'py'); sys.path.insert(0, B + 'kit_fast')
import pk2fast_v2 as FK, emit_lean_v4 as E4, rowp_num_v1 as NU, pk2_gen_v7 as G, pk2_exact_v1 as X, pk2_xg_twin_v3c as XT, pk2_mixtm5_twin_v1 as MT
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); import nodes_e3f_v1 as NE; NE.put(FK, eta=False); NODES = NE; import nodes_sv_v3 as SGN; SGN.put(FK, NE)
IN, TAG, NB, SR, W = sys.argv[1], sys.argv[2], int(sys.argv[3]), sys.argv[4], sys.argv[5]; SH, NS = int(sys.argv[6]), int(sys.argv[7]); MX = int(sys.argv[8]) if len(sys.argv) > 8 else 10**9
FAR = os.environ.get('CHART', 'P') == 'F'; assert FAR; ROWS = os.path.dirname(os.path.abspath(__file__)) + '/rows_e3fsv_v1.py'; NN, NE, CH = (11, 14, 'ChartG2SVV1') if FAR else (12, 13, 'ChartE3PV1'); os.makedirs(W, exist_ok=True); os.makedirs(SR + '/SVC', exist_ok=True); C = [json.loads(l) for l in open(IN)]; SG = open(IN[:-6] + '.cubes').read().split(); MOD = [(k, min(k + NB, len(C))) for k in range(0, len(C), NB)]
name = lambda n: '%sC%05d' % (TAG, n)
if True:
    with open(W + '/MAP_%s.tsv' % TAG, 'w') as o:
        o.write('#cell\tmodule\troot\tid\tcentre(mu,eta,ka)\thalf\tprm\n'); [o.write('%s\t%sB%04d\t%s\t%s\t%s\t%s\t%s\n' % (name(n), TAG, b, C[n]['root'], C[n]['id'], ','.join(C[n]['cell'][0]), ','.join(C[n]['cell'][1]), ','.join(map(str, C[n]['cell'][4])))) for b, (i, k) in enumerate(MOD) for n in range(i, k)]
MEM = {}; E4.write_new = lambda p, t, *a, **k: MEM.__setitem__(os.path.basename(str(p)), t); KS = {}; tc = '%s/t_%s_%d.json' % (W, TAG, SH); av = sys.argv
def run(f, *a):
    sys.argv = [f, *a]
    try:
        with contextlib.redirect_stdout(io.StringIO()): runpy.run_path(B + 'kit_fast/' + f, run_name='__main__')
    except SystemExit as e:
        if e.code not in (None, 0): raise RuntimeError('%s failed: %s' % (f, e.code))
    finally: sys.argv = av
s_ = importlib.util.spec_from_file_location('nzm', B + ('rowp/nz_holdf_v1.py' if FAR else 'rowp/nz_holdp_v1.py')); SP = importlib.util.module_from_spec(s_); s_.loader.exec_module(SP)
P_ = G.Prog(); x_ = [G.Reg(P_, P_.var(a)) for a in range(NN)]; p_ = [G.Reg(P_, P_.var(NN + b)) for b in range(3)]; NO = [r.i for r in SP.nz(x_, SGN.conv(p_))]; NBD = P_.ins[NN + 3:]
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
    0
    o = dict(lDq=NU.L(D[2]), lz=NU.L(D[6]), lk=NU.L(D[7]), lh=NU.L(D[11])); o.update(dict(lS=NU.L(D[13])) if FAR else {}); assert not FAR or (D[9][0] - D[9][2] > 0 and NU.lo(D[13], o['lS'])), 'mu or S'; assert all(v > 0 for v in o.values()), 'Dq / z / k / mu+eta reaches 0: %s' % {k: float(v) for k, v in o.items()}
    assert NU.lo(D[2], o['lDq']) and NU.lo(D[6], o['lz']) and NU.lo(D[7], o['lk']) and NU.lo(D[11], o['lh']), 'lo'; qd = []
    for j, i in enumerate((0, 1, 12)): c, mc, ld, r = NU.quot(D[i], D[2]); assert NU.quotChk(D[i], D[2], mc, ld, r), 'quotChk'; o.update({'mc%d' % j: mc, 'ld%d' % j: ld, 'r%d' % j: r}); qd.append((c[0], c[1], r))
    (eL, eH), (mL, mH), (kL, kH) = [(D[i][0] - D[i][2], D[i][0] + D[i][2]) for i in (8, 9, 10)]; assert min(eL, mL, kL) >= 0, 'interval'
    up = lambda k, a, b: a if k == 0 else -a / 2 + (max(-SLO * b, -SHI * b) if k == 1 else max(SLO * b, SHI * b)); tm = lambda lo, hi, v: lo * v if v >= 0 else hi * v; T = []
    for k in range(3): V = lambda d: 1 - up(k, d[0], d[1]) - d[2]; T.append(tm(mL**4, mH**4, V(qd[2])) + tm(mL**2 * eL**2, mH**2 * eH**2, V(qd[0])) + tm(kL * mL**2 * eL**2, kH * mH**2 * eH**2, V(D[4])) + tm(mL**2, mH**2, V(qd[1])) + tm(kL * mL**2, kH * mH**2, V(D[5])) + tm(kL * eL**2, kH * eH**2, V(D[3])))
    s = min(T) / (mH**2 * kH * eH**2); assert s >= 0, 'HOLD %.3f' % float(s); return o, s
def wrap(m, c, h, K, hK, cs, o, last):
    q = lambda v: ', '.join(str(int(Q(a) * 2 ** 64)) for a in v); assert all((Q(a) * 2 ** 64).denominator == 1 for a in list(c) + list(h)); pass
    return '''namespace Gam2Sq1.SVC.%(m)s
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
/-- smallest hold total %(last).3f, in units mu^2 ka e^2 (must be at least 0) -/
def a : BA2R.HNum where
  %(top)s
theorem disc_test : Q012T1.discTestS T.K T.hK T.wd T.tsP T.tsL T.pcs T.parSt T.lamSt T.cenSt T.radN T.N Gam2Sq1.SV.HoldProg.nzBody Gam2Sq1.SV.HoldProg.nzOut 10 %(NE)d cs = true := by decide +kernel
theorem chk : (%(GD)s && BA2R.hKill (BA2R.dP T.K.S cs) a) = true := by decide +kernel
/-- **the cell is held** -/
theorem held : Gam2Sq1.SV.HeldS T := Gam2Sq1.SV.heldS_of okc rfl rfl rfl (by decide +kernel) %(P)s.hpcs Gam2Sq1.SV.Kit.hQS cs a %(LS)sdisc_test chk
end Gam2Sq1.SVC.%(m)s
#print axioms Gam2Sq1.SVC.%(m)s.held
''' % dict(m=m, CH=CH, NE=NE, PG='HoldFProg' if FAR else 'HoldPProg', HD='HeldF' if FAR else 'HeldH', HO='heldF_of' if FAR else 'heldH_of', HQ='hQF' if FAR else 'hQ', LS='(%s) ' % ql(o['lS']) if FAR else '', GD='BA2R.fGood (BA2R.dP T.K.S cs) a (%s)' % ql(o['lS']) if FAR else 'BA2R.hGood (BA2R.dP T.K.S cs) a', P='PK2.' + m, MF=K[1:], HMF=('BA2R.Kit.hMF' + K[1:]) if DC6[0] else '(by decide +kernel)', K=K, hK=hK, c=q(c), h=q(h), cs=', '.join('(%d, %d, %d, %d)' % t for t in cs), last=float(last), top='\n  '.join('%s := %s' % (k, ql(o[k])) for k in TOP))
DC6 = [True]
t0 = time.time(); new = nc = 0; bad = []
for b, (i, k) in enumerate(MOD[:MX]):
    if b % NS != SH: continue
    bm = '%sB%04d' % (TAG, b); fn = '%s/SVC/%s.lean' % (SR, bm)
    if os.path.exists(fn): continue
    imp, body = ['Gam2Sq1.SV.HeldV1'], []; own = {'PK2.%s%s' % (name(n), s) for n in range(i, k) for s in ('', 'K', 'R', 'T')}
    for n in range(i, k):
        c, h, x, w, prm = C[n]['cell'][:5]; DC6[0] = (int(prm[0]) == 6); m = name(n); key = tuple(prm[:4]); K = KS.get(key) or KS.setdefault(key, FK.Kernel(ROWS, *key)); NODES.SIGNS[0] = SG[n]; r = K.cell([float(Q(a)) for a in c], [float(Q(a)) for a in h], [complex(u, v) for u, v in x], certout=True)
        if r['rc'] != 0: bad.append((m, 'cert rc %d %s' % (r['rc'], r.get('worst')))); continue
        cs = discs(r['cert']); D = [(Q(a, 2 ** e), Q(v, 2 ** e), Q(rx, 2 ** 64)) for a, v, e, rx in cs]
        try:
            o, last = hold(D)
        except AssertionError as ex: bad.append((m, str(ex))); continue
        json.dump(r['cert'], open(tc, 'w')); MEM.clear(); run('emit_lean1_v2dc.py', tc, CH, m, '/MEM'); g = re.search(r'chart_tube1 (\S+) (\S+) (\S+) (\S+) ', MEM[m + 'T.lean'])
        for s in ('', 'K', 'R', 'T'):
            body.append('-- ==== %s%s ====' % (m, s))
            for ln in MEM['%s%s.lean' % (m, s)].splitlines():
                q = re.match(r'^import\s+(\S+)\s*$', ln)
                if q:
                    if q.group(1) not in own and q.group(1) not in imp and q.group(1) != 'PK2.ChartG2SVV1': imp.append(q.group(1))
                elif ln.startswith('theorem hpcs :') and ln.endswith(':= by decide +kernel'):
                    kt = re.search(r'inMF (K\d+) ', ln).group(1); body.append(ln.replace(':= by decide +kernel', ':= PK2.StdPcsV1.hpcs_std %s PK2.StdPcsV1.mem_%s _ _ _ _ _ _' % (kt, kt)))
                elif not re.match(r'^set_option\s+(autoImplicit|maxRecDepth|maxHeartbeats)\b', ln) and not ln.startswith('#print axioms'): body.append(ln)
        body.append(wrap(m, c, h, g.group(1), g.group(3), cs, o, last)); nc += 1
    with open(fn + '.part', 'w') as o: o.write(''.join('import %s\n' % a for a in imp) + 'set_option autoImplicit false\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n/-! # Gam2Sq1.SVC.%s (gam2Sq1, emit_sv_v1.py after farPoleW1 emit_sg_v1.py): cells %s .. %s of the plain zeros through S(1;2,3) next to m2 = m3, each held.  Standard axioms only. -/\n' % (bm, name(i), name(k - 1)) + '\n'.join(body) + '\n')
    os.replace(fn + '.part', fn); new += 1
if bad: open('%s/FAIL_%s_%d.tsv' % (W, TAG, SH), 'a').write(''.join('%s\t%s\n' % z for z in bad))
print('cells', len(C), 'modules', len(MOD), 'written here', new, 'cells here', nc, 'failed', bad[:4], 'secs %.1f' % (time.time() - t0))
