import sys, os, json, math, time; sys.dont_write_bytecode = True; sys.set_int_max_str_digits(0); sys.path[:0] = [os.path.dirname(os.path.abspath(__file__))]
from fractions import Fraction as Q
import numpy as np, copy
import ea_side_v1 as E
from ea_side_v1 import ONE, WD, word, digs, z
def reexp(cs, ts, al, be):

    d = {t: Q(v) for t, v in zip(ts, cs) if v}
    for ax in range(3):
        o = {}
        for t, v in d.items():
            n = t[ax]
            for k in range(n + 1): s = t[:ax] + (k,) + t[ax + 1:]; o[s] = o.get(s, 0) + v * math.comb(n, k) * al[ax] ** (n - k) * be[ax] ** k
        d = o
    r, e = [], Q(0)
    for t in ts: v = d.get(t, Q(0)); w = round(v); r.append(w); e += abs(v - w)
    return r, math.ceil(e)
def sub(T, box):
    P = copy.copy(T); P.box = list(box); al = [Q(box[2 * i] - T.box[2 * i], T.box[2 * i + 1]) for i in range(3)]; be = [Q(box[2 * i + 1], T.box[2 * i + 1]) for i in range(3)]; P.cen, dz = [], [0] * 12
    for l in range(6):
        w = []
        for q in (0, 1): r, e = reexp(digs(T.cen[l][0][q], len(T.TS)), T.TS, al, be); w.append(word(r)); dz[l + 6 * q] = e
        P.cen.append([tuple(w)])
    P.rad = [a + b for a, b in zip(T.rad, dz)]; P.dz = dz; return P
def rows(D, c, h, c1, h1):

    al, be = Q(c1 - c, h), Q(h1, h); H = math.lcm(al.denominator, be.denominator); a, b = int(al * H), int(be * H)
    return H, '⟨%s, %s, %d, [%s]⟩' % (E.z(a), E.z(b), H, ', '.join('[%s]' % ', '.join('%d' % (math.comb(e, k) * a ** (e - k) * b ** k * H ** (D - e)) for k in range(e + 1)) for e in range(D + 1)))
def weights(T, sd):

    A, ef, _ = T.envs(); pr = E.progs(T.cls, sd)[0]; nm = {n: i for i, n in pr.names.items()}; r = []; w = np.zeros(3); rad = 0.
    try: E_ = E.frun_part(A, pr.ins, ef, nm['Kr'] + 1)
    except AssertionError as e: return [1., 1., .5], 0.
    for n in ('Kr', 'iMh'):
        g = E_[nm[n]]; c = np.abs(g.c[0]); w += np.array([sum(c[k] for k, m in enumerate(A.mon) if m[i]) for i in range(3)]) / max(1e-300, abs(g.c0())); rad = max(rad, g.r / max(1e-300, abs(g.c0())))
    return list(w), rad
def frun_part(A, ins, env, n):
    r = []
    for t in ins[:n]:
        o = t[0]
        if o == 'var': v = env[t[1]]
        elif o == 'cst': v = A.of(complex(t[1], t[2]))
        elif o == 'kmul': v = r[t[1]] * complex(t[2], t[3])
        elif o == 'neg': v = -r[t[1]]
        elif o == 'inv': v = r[t[1]].inv('r%d' % t[1])
        else: a, b = r[t[1]], r[t[2]]; v = a + b if o == 'add' else a - b if o == 'sub' else a * b
        r.append(v)
    return r
E.frun_part = frun_part
class Stop(Exception): pass
def search(T0, sd, box, maxp, st):

    P = sub(T0, box); st['tests'] += 1; k, d = E.piece(P, sd, box[4] - box[5], True)
    if k is not None: st['pieces'].append((P, k, d)); return ('leaf', len(st['pieces']) - 1)
    w, rad = weights(P, sd); st['why'].append((d[-1], round(rad, 3)))
    if len(st['pieces']) + 1 >= maxp or st['tests'] > 3 * maxp or max(box[1] / T0.box[1], box[3] / T0.box[3]) < 2 ** -6: raise Stop(' '.join('%.6f+-%.6f' % (box[2 * i] / ONE, box[2 * i + 1] / ONE) for i in range(3)))
    ax = max(range(3), key=lambda i: w[i] if box[2 * i + 1] % 2 == 0 else -1); c, h = box[2 * ax], box[2 * ax + 1]; assert h % 2 == 0; r = h // 2; o = []
    for s in (-1, 1): b = list(box); b[2 * ax], b[2 * ax + 1] = c + s * r, r; o.append((c + s * r, r, search(T0, sd, b, maxp, st)))
    return ('uCt'[ax], (o[0][0], r), (o[1][0], r), o[0][2], o[1][2])
def side_cut(rec, sd, ns, maxp=40):
    t = time.process_time(); T = E.Tube(rec); t0u, k = T.layer(); hi = T.box[4] + T.box[5]; c2u, h2u = (t0u + hi) // 2, (hi - t0u) // 2; assert c2u + h2u == hi and c2u - h2u == t0u; st = dict(tests=0, pieces=[], why=[]); info = dict(tube=T.name, side=sd, cls=T.cls, k=k, t0=t0u, box=T.box)
    try: tr = search(T, sd, T.box[:4] + [c2u, h2u], maxp, st)
    except (Stop, AssertionError) as e: info.update(status='OPEN', why=['pieces %d tests %d' % (len(st['pieces']), st['tests']), str(st['why'][-1]), 'at ' + str(e)[:90], 'radius share max %.3g' % max([r for _, r in st['why']] or [0])], secs=time.process_time() - t); return info, None
    s = ('false', 'true')[sd]; n = len(st['pieces']); L = ['/-! tube %s, side %s, class %s: %d pieces -/' % (T.name, 'AB'[sd], T.cls, n), 'namespace %s' % ns, '', 'open CB2O MixTMKitsW192 PK2 R0SE.E0K', ''] + E.lean_data(T) + ['def c2u : ℤ := %d' % c2u, 'def h2u : ℤ := %d' % h2u, 'theorem tg : tsGood K8 %d ts6 = true := by decide +kernel' % T.DC, 'theorem st0 : streams1 K8 wd ts6 cenSt %d = true := streams1_of tg (by decide +kernel)' % T.DC, '']
    lets = 'variable (S : Set RG.BK) (j : Fin 3) (pos : Bool)'; L += [lets, '']
    for i, (P, kd, d) in enumerate(st['pieces']):
        f = E.KN[kd][0]; b = ' '.join('(%d)' % v for v in P.box); rw = [rows(T.DC, T.box[2 * x], T.box[2 * x + 1], P.box[2 * x], P.box[2 * x + 1]) for x in range(3)]; lo = P.box[4] - P.box[5]; ar = '.%s %s wd ts6 %s cen%d rad%d' % (T.cls, s, b, i, i)
        L += ['def cen%d : List (List (ℕ × ℕ)) := [%s]' % (i, ', '.join('[%s]' % ', '.join('(%d, %d)' % w for w in x) for x in P.cen)), 'def rad%d : List ℕ := [%s]' % (i, ', '.join(map(str, P.rad))), 'def pc%d : %s :=\n  ' % (i, E.KN[kd][1]) + E.lean_k(kd, d),
              'theorem s%d : streams1 K8 wd ts6 cen%d %d = true := streams1_of tg (by decide +kernel)' % (i, i, T.DC),
              *['def rw%d%s : Rw := %s' % (i, 'uCt'[x], rw[x][1]) for x in range(3)],
              'theorem q%d : chkF wd ts6 c0 h0 c1 h1 c2 h2 cenSt radN %s cen%d rad%d %d rw%du rw%dC rw%dt %d = true := by decide +kernel' % (i, b, i, i, T.DC, i, i, i, (rw[0][0] * rw[1][0] * rw[2][0]) ** T.DC),
              'theorem chk%d : chk%s K8 K8_lok %s%s pc%d = true := by decide +kernel' % (i, f, ar, ' ((%d : ℚ) / 18446744073709551616)' % lo if kd in (0, 3, 5) else '', i),
              'theorem k%d : RLF1.AbsE.PieceKillAE (10 ^ 4) S j pos (R0DP.ownCombo .%s) (QTubeP .%s %s K8 wd ts6 tsY c0 h0 c1 h1 c2 h2 cenSt radN %s) :=' % (i, T.cls, T.cls, s, b),
              '  piece_ofF K8_lok rfl st0 s%d q%d (t0 := (%d : ℚ) / 18446744073709551616) (by decide +kernel) (kill%s (hK := K8_lok) rfl chk%d S j pos)' % (i, i, lo, f, i), '']
    def term(t_): return 'k%d S j pos' % t_[1] if t_[0] == 'leaf' else 'half_%s (x1 := %d) (r1 := %d) (x2 := %d) (r2 := %d) (by decide +kernel) (by decide +kernel) (by decide +kernel)\n    (%s)\n    (%s)' % (t_[0], *t_[1], *t_[2], term(t_[3]), term(t_[4]))
    L += ['/-- **own combination, t from %d / 2^64 upwards** -/' % t0u, 'theorem killUp : RLF1.AbsE.PieceKillAE (10 ^ 4) S j pos (R0DP.ownCombo .%s) (QTubeP .%s %s K8 wd ts6 tsY c0 h0 c1 h1 c2 h2 cenSt radN c0 h0 c1 h1 c2u h2u) :=' % (T.cls, T.cls, s), '  ' + term(tr), '', 'end', '', 'end %s' % ns, '']
    info.update(status='CLOSED', kind='P%d' % n, n=n, secs=time.process_time() - t); return info, L
if __name__ == '__main__':
    n = [0, 0, 0]
    for l in open(sys.argv[1]):
        rec = json.loads(l)
        if not rec['tube'].startswith(sys.argv[2]): continue
        i, L = side_cut(rec, int(sys.argv[3]), 'CB2OS.%s_%s' % (rec['tube'], sys.argv[3])); print(i['tube'], i['side'], i['status'], i.get('n'), i.get('why'), '%.0f s' % i['secs'])
        if L and len(sys.argv) > 4: open(sys.argv[4], 'w').write('\n'.join(['import CB2O.SizeDV1'] + E.HDR[1:] + L + ['#print axioms CB2OS.%s_%s.killUp' % (rec['tube'], sys.argv[3]), '']))
