import sys, os, json, math, time
sys.dont_write_bytecode = True; sys.set_int_max_str_digits(0); HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [HERE, os.path.join(os.path.dirname(HERE), 'twin')]
import numpy as np; from fractions import Fraction as Q
import pk2_xg_twin_v2 as XT, pk2_mixtm5_twin_v1 as MT
import ea_prog_v1 as EP
from dev_flt_v1 import Alg, M
def frun(A, ins, env):
    r = []
    for t in ins:
        o = t[0]
        if o == 'var': v = env[t[1]]
        elif o == 'cst': v = A.of(complex(t[1], t[2]))
        elif o == 'kmul': v = r[t[1]] * complex(t[2], t[3])
        elif o == 'neg': v = -r[t[1]]
        elif o == 'inv': v = r[t[1]].inv('r%d' % t[1])
        else: a, b = r[t[1]], r[t[2]]; v = a + b if o == 'add' else a - b if o == 'sub' else a * b
        r.append(v)
    return r
S = 64; ONE = 1 << S; WD = 96; KR = MT.mk_kit(8, S, 192); IR = XT.MixI(KR); OR = XT.XOpsG(IR, 0); CAN = {'mx2': 'mix1', 'mix1': 'mix2', 'mix3': 'mix3'}
def monos(D): return [(i, j, n - i - j) for n in range(D + 1) for i in range(n, -1, -1) for j in range(n - i, -1, -1)]
TSY = monos(3); TMIN = Q(13, 100000)
rd = lambda v: int(round(float(v) * 2 ** 44)) << 20
def word(v): return sum(((abs(x) << 1) | (x < 0)) << (WD * i) for i, x in enumerate(v))
def digs(w, n): return [(-(v >> 1) if v & 1 else v >> 1) for v in ((w >> (WD * i)) & ((1 << WD) - 1) for i in range(n))]
def stream(c, ts, D=6): return [(word([rd(x) if sum(m) <= D else 0 for x, m in zip(c.real, ts)]), word([rd(x) if sum(m) <= D else 0 for x, m in zip(c.imag, ts)]))]
def ex_inv(rg, cen, ts):
    C = XT.gdataX(KR, WD, ts, cen); e = int(XT.gmagN(IR, XT.gsub(IR, XT.gcst(IR, 1, 0), XT.gmul(IR, 0, rg, C))))
    if e >= ONE: return None
    g = int(XT.gmagN(IR, C)); w = -(-g * e // (ONE - e)); return XT.gwiden(C, w), (cen, e, w)
def exact(ins, env, fl, ts, Dc=6):
    r, D = [], []
    for i, t in enumerate(ins):
        o = t[0]
        if o == 'var': v = env[t[1]]
        elif o == 'cst': v = OR.cst(t[1], t[2])
        elif o == 'kmul': v = OR.kmul(r[t[1]], t[2], t[3])
        elif o == 'neg': v = OR.neg(r[t[1]])
        elif o == 'inv':
            z = ex_inv(r[t[1]], stream(fl[i].c[0], ts, Dc), ts)
            if z is None: return None, i
            v = z[0]; D.append(z[1])
        else: a, b = r[t[1]], r[t[2]]; v = OR.add(a, b) if o == 'add' else OR.sub(a, b) if o == 'sub' else OR.mul(a, b)
        r.append(v)
    return r, D
class Tube:
    def __init__(s, rec):
        c = rec['cert']; s.name, s.cls = rec['tube'], CAN[rec['cls']]; s.wd = c['wd']; assert s.wd == WD and c['DC'] in (4, 5, 6, 7, 8) and c['DY'] in (3, 4, 5, 6), (c['wd'], c['DC'], c['DY']); s.DC = c['DC']; s.DY = c['DY']; s.TS = monos(s.DC); s.box = []
        for i in range(3): p = dict((tuple(t), v) for t, v in c['pcs'][i]); assert set(p) == {(0, 0, 0), tuple(int(j == i) for j in range(3))}; s.box += [p[(0, 0, 0)], p[tuple(int(j == i) for j in range(3))]]
        s.cen = [[tuple(w) for w in c['cen_st'][l]] for l in range(6)]; assert all(len(x) == 1 for x in s.cen); s.rad = list(c['radN'])
    def envs(s):
        A = Alg(s.DC, 0); unit = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]; PF = [A.poly({(0, 0, 0): s.box[2 * a] / ONE, unit[a]: s.box[2 * a + 1] / ONE}) for a in range(3)]; PE = [XT.gparX(KR, [((0, 0, 0), s.box[2 * a]), (unit[a], s.box[2 * a + 1])]) for a in range(3)]; YF, YE = [], []
        for l in range(6):
            r = s.rad[l] + s.rad[6 + l]; re_, im_ = (digs(w, len(s.TS)) for w in s.cen[l][0]); YF.append(M(A, np.array([[complex(a / ONE, b / ONE) for a, b in zip(re_, im_)]]), r / ONE)); YE.append(XT.gwiden(XT.gdataX(KR, WD, s.TS, s.cen[l]), r))
        return A, PF + YF, PE + YE
    def layer(s):
        lo, hi = s.box[4] - s.box[5], s.box[4] + s.box[5]
        if Q(lo, ONE) >= TMIN: return lo, None
        k = 0
        while Q(lo, ONE) + Q(hi - lo, 1 << (k + 1)) / ONE >= TMIN: k += 1
        top = Q(lo) + Q(hi - lo, 1 << k); assert top.denominator == 1; return int(top), k
PRG = {}
def progs(cls, sd):
    if (cls, sd) not in PRG: PRG[cls, sd] = (EP.build(cls, 1 - 2 * sd)[0], EP.build_phase(cls, 1 - 2 * sd, 1)[0], EP.build_phase(cls, 1 - 2 * sd, 2)[0])
    return PRG[cls, sd]
def off_ax(kr, ki, e, R): return Q(R, ONE) < Q(abs(ki), 1 << e) or (kr <= 0 and Q(R, ONE) ** 2 < Q(kr * kr + ki * ki, 1 << (2 * e)))
def th_of(tH):
    k = math.ceil(float(tH) ** (1 / 3) * 2 ** 20 * (1 + 1e-9)); th = Q(k, 2 ** 20)
    while th ** 3 < tH: k += 1; th = Q(k, 2 ** 20)
    return th
def sz_ok(t0, tH, th, R1, R2, R3):
    b1, b2, cf = Q(R1, ONE), Q(R2, ONE), max(Q(1), Q(R3, ONE)); W = 1 + th ** 2; B = (1 + th ** 4) * (W * b1 + tH * b2 / (1 - th ** 4)); f = W ** 3 * (Q(1, 10 ** 4) + B ** 3 * cf ** 4 / 10 ** 16); return 0 < t0 and th < 1 and tH <= th ** 3 and f < t0, float(B), float(f / t0)
def sz_c(t0, tH, th, R1, R2, cf):
    b1, b2 = Q(R1, ONE), Q(R2, ONE); W = 1 + th ** 2; B = (1 + th ** 4) * (W * b1 + tH * b2 / (1 - th ** 4)); f = W ** 3 * (Q(1, 10 ** 4) + B ** 3 * cf ** 4 / 10 ** 16); return 0 < t0 and th < 1 and tH <= th ** 3 and f < t0, float(B), float(f / t0) if t0 > 0 else 9e99
def up(x, k=40): return Q(math.ceil(x * 2 ** k), 2 ** k)
def disc(fl, r, i):
    c = fl[i].c0(); kr, ki = int(round(c.real * 2 ** 30)), int(round(c.imag * 2 ** 30)); return kr, ki, 30, int(XT.gmagN(IR, XT.gsub(IR, r[i], XT.gcstD(IR, kr, ki, 30))))
def nrm(d, lo):
    v = math.isqrt((d[0] ** 2 + d[1] ** 2) << 40); return Q(v if lo else v + 1, 1 << (20 + d[2]))
def sharp_piece(T, fl, r, R, D, t0, tH, th):
    q, n = disc(fl, r, 71), disc(fl, r, 76); Qu = up(nrm(q, 0) + Q(q[3], ONE)); P = nrm(n, 1) - Q(n[3], ONE); m0 = max(Q(0), Q(math.floor(P / Qu * 2 ** 40), 2 ** 40)) if P > 0 else Q(0)
    if m0 == 0 and Q(n[3], ONE) > nrm(n, 1): return None, 'sharp Nn'
    s = Q(T.box[0] - T.box[1], ONE) + 1 + Q(T.box[2] - T.box[3], ONE); cf = max(Q(1), up((Q(R[2], ONE) + m0) / (s + m0), 30)); ok, B, f = sz_c(t0, tH, th, R[0], R[1], cf)
    if not ok: return None, 'sharp %.2g' % f
    return dict(d=D, R1=R[0], R2=R[1], R3=R[2], kr=0, ki=0, e=0, th=th, B=B, f=f, dq=q, dp=n, Qu=Qu, m0=m0, cf=cf), None
def piece(T, sd, t0u, sharp=False):
    A, ef, ee = T.envs(); pa, p1, p2 = progs(T.cls, sd); why = []
    if sharp:
        import ea_half_v1 as EH; me = sys.modules[__name__]
        z_, w = EH.phase(me, T, sd, A, ef, ee)
        if z_: return z_
        why.append(w); z_, w = EH.size(me, T, sd, t0u, A, ef, ee)
        if z_: return z_
        return None, why + [w]
    for kind, pr in ((1, p1), (2, p2)):
        try: fl = frun(A, pr.ins, ef)
        except AssertionError as e: why.append('S%d %s' % (kind, str(e)[:30])); continue
        o = pr.outs[0][1]; c = fl[o]; z = c.c0(); rf = float(np.abs(c.c[0][1:]).sum()) + c.r
        if not ((abs(z.imag) if z.real > 0 else abs(z)) > rf * 1.001): why.append('S%d disc' % kind); continue
        r, D = exact(pr.ins, ee, fl, T.TS)
        if r is None: why.append('S%d exact inverse %d' % (kind, D)); continue
        kr, ki, e = int(round(z.real * 2 ** 30)), int(round(z.imag * 2 ** 30)), 30; R = int(XT.gmagN(IR, XT.gsub(IR, r[o], XT.gcstD(IR, kr, ki, e)))) if hasattr(XT, 'gcstD') else None
        if off_ax(kr, ki, e, R): return kind, dict(d=D[:-1] + [([], 0, 0)] * (10 - len(D)) + D[-1:], R1=R, R2=0, R3=0, kr=kr, ki=ki, e=e, th=Q(0))
        why.append('S%d exact disc' % kind)
    tH, t0 = Q(T.box[4] + T.box[5], ONE), Q(t0u, ONE)
    try: fl = frun(A, pa.ins, ef)
    except AssertionError as e: return None, why + ['A ' + str(e)[:40]]
    r, D = exact(pa.ins, ee, fl, T.TS)
    if r is None: return None, why + ['A exact inverse %d' % D]
    R = [int(XT.gmagN(IR, r[i])) for _, i in pa.outs]; th = th_of(tH); ok, B, f = sz_ok(t0, tH, th, *R)
    if not ok:
        if not sharp: return None, why + ['A size %.2g' % f]
        d, w = sharp_piece(T, fl, r, R, D, t0, tH, th)
        return (3, d) if d else (None, why + ['A size %.2g, %s' % (f, w)])
    return 0, dict(d=D, R1=R[0], R2=R[1], R3=R[2], kr=0, ki=0, e=0, th=th, B=B, f=f)
z = lambda v: str(v) if v >= 0 else '(%d)' % v
KN = {0: ('A', 'PcD'), 1: ('S1', 'PcD'), 2: ('S2', 'PcD'), 3: ('B', 'PcT'), 4: ('S3', 'PcH'), 5: ('D', 'PcN')}
def lean_k(kind, d):
    if kind in (4, 5):
        import ea_half_v1 as EH; return EH.lean(kind, d, z)
    return (lean_pct if kind == 3 else lean_pc)(d)
def lean_pct(d):
    k = lambda x: '⟨%s, %s, %d, %d⟩' % (z(x[0]), z(x[1]), x[2], x[3]); q = lambda x: '(%d / %d : ℚ)' % (x.numerator, x.denominator)
    return '{ z := ' + lean_pc(d) + ',\n    dq := %s, dp := %s, Qu := %s, m0 := %s, cf := %s }' % (k(d['dq']), k(d['dp']), q(d['Qu']), q(d['m0']), q(d['cf']))
def lean_pc(d): return '{ d := [%s],\n    R1 := %d, R2 := %d, R3 := %d, kr := %s, ki := %s, e := %d, th := (%d / %d : ℚ) }' % (', '.join('([%s], %d, %d)' % (', '.join('(%d, %d)' % w for w in st), e, w_) for st, e, w_ in d['d']), d['R1'], d['R2'], d['R3'], z(d['kr']), z(d['ki']), d['e'], d['th'].numerator, d['th'].denominator)
HDR = ['import CB2O.UpV1', '', 'set_option autoImplicit false', 'set_option maxRecDepth 1000000', 'set_option maxHeartbeats 0', 'set_option linter.all false', '']
def lean_data(T):
    L = ['noncomputable section', ''] + ['def %s : ℤ := %s' % (n, z(v)) for n, v in zip(('c0', 'h0', 'c1', 'h1', 'c2', 'h2'), T.box)] + ['def wd : ℕ := %d' % WD]
    for n, l in (('ts6', T.TS), ('tsY', monos(T.DY))): L.append('def %s : List (ℕ × ℕ × ℕ) := [%s]' % (n, ', '.join('(%d, %d, %d)' % t for t in l)))
    return L + ['def cenSt : List (List (ℕ × ℕ)) := [%s]' % ', '.join('[%s]' % ', '.join('(%d, %d)' % w for w in st) for st in T.cen), 'def radN : List ℕ := [%s]' % ', '.join(map(str, T.rad)), '']
def side(rec, sd, ns, sharp=False):
    t = time.process_time(); T = Tube(rec); t0u, k = T.layer(); K, d = piece(T, sd, t0u, sharp); info = dict(tube=T.name, side=sd, cls=T.cls, k=k, t0=t0u, kind=K, box=T.box)
    if K is None: info.update(status='OPEN', why=d, secs=time.process_time() - t); return info, None
    hi = T.box[4] + T.box[5]; c2u, h2u = (t0u + hi) // 2, (hi - t0u) // 2; assert c2u + h2u == hi and c2u - h2u == t0u, 'odd box'; s = ('false', 'true')[sd]; f = KN[K][0]; ar = '.%s %s wd ts6 c0 h0 c1 h1 c2 h2 cenSt radN' % (T.cls, s)
    L = ['/-! tube %s, side %s, class %s, kind %s%s -/' % (T.name, 'AB'[sd], T.cls, f, ', size term %.2e of the allowed' % d['f'] if K in (0, 3, 5) else ''), 'namespace %s' % ns, '', 'open CB2O MixTMKitsW192 PK2 R0SE.E0K', ''] + lean_data(T) + ['def c2u : ℤ := %d' % c2u, 'def h2u : ℤ := %d' % h2u, 'def pc : %s :=\n  ' % KN[K][1] + lean_k(K, d), '']
    L += ['theorem chk : chk%s K8 K8_lok %s%s pc = true := by decide +kernel' % (f, ar, ' ((%d : ℚ) / 18446744073709551616)' % t0u if K in (0, 3, 5) else ''), '',
          '/-- **own combination, t from %d / 2^64 upwards** -/' % t0u, 'theorem killUp (S : Set RG.BK) (j : Fin 3) (pos : Bool) : RLF1.AbsE.PieceKillAE (10 ^ 4) S j pos (R0DP.ownCombo .%s) (QTubeP .%s %s K8 wd ts6 tsY c0 h0 c1 h1 c2 h2 cenSt radN c0 h0 c1 h1 c2u h2u) :=' % (T.cls, T.cls, s),
          '  up_of (t0 := (%d : ℚ) / 18446744073709551616) (by decide +kernel) (kill%s (hK := K8_lok) rfl chk S j pos)' % (t0u, f), '', 'end', '', 'end %s' % ns, '']
    info.update(status='CLOSED', f=d.get('f'), B=d.get('B'), secs=time.process_time() - t); return info, L
if __name__ == '__main__':
    n = [0, 0]; tt = 0.
    for l in open(sys.argv[1]):
        rec = json.loads(l)
        if len(sys.argv) > 3 and not rec['tube'].startswith(sys.argv[3]): continue
        for sd in (0, 1):
            try: i, L = side(rec, sd, 'CB2OS.X')
            except AssertionError as e: print(rec['tube'], sd, 'not this format', e); continue
            n[0] += 1; n[1] += L is not None; tt += i['secs']; print(i['tube'], sd, i['status'], i['kind'], 'k', i['k'], i.get('why') or ('size %.1e' % i['f'] if i['f'] else ''), '%.1f s' % i['secs'], flush=True)
            if len(sys.argv) > 2 and L: open(sys.argv[2] + '/%s_%d.lean' % (rec['tube'], sd), 'w').write('\n'.join(HDR + L))
    print('sides %d closed on the whole box %d, %.0f s' % (n[0], n[1], tt))
