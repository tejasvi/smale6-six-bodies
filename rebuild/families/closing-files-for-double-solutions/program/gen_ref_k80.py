#!/usr/bin/env python3
# gen_ref_k80.py PACK FINEPACK STEM RSTEM SRCROOT KILLIDX: as gen_ref_v3.py, for certificates at scale 2^-80 (kits HD45.MixKit80): what the finer tubes need is computed exactly, and every radius of the old certificate that leaves no room is enlarged by itself
# KILLIDX: closing file TAB number in the fine pack; for every parent the files Q<i> (inclusion) and R<i> (closing step)
import sys, json, re, os, hashlib
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
P, FPK, g, RS, SR = sys.argv[1:6]; KI = sys.argv[6] if len(sys.argv) > 6 else None
WEIGHTS = {0: (2, 3), 1: (3, 5), 2: (9, 13), 3: (19, 25), 4: (22, 36), 5: (41, 57), 6: (51, 71), 7: (78, 100), 8: (92, 118), 9: (114, 162), 10: (166, 196), 11: (221, 255), 12: (221, 261)}
nm3 = lambda D: (D + 1) * (D + 2) * (D + 3) // 6
lit = lambda v: str(v) if v >= 0 else '(%d)' % v
ll = lambda c: '[' + ', '.join(map(lit, c)) + ']'
def packN(D, c, b):
    n = nm3(D); c = list(c) + [0] * (n - len(c)); o = 1 << (b - 1); return sum((x + o) << (b * i) for i, x in enumerate(c))
width = lambda cs: max(abs(x) for c in cs for x in c).bit_length() + 2
FO = {'GZ': ('FGZ', 'GZ', 'GZ', '.one'), 'MZ1': ('FMZ1', 'MZ1', 'M1', '.two'), 'MZ2': ('FMZ2', 'MZ2', 'M2', '.three'), 'MZ1S': ('FMZ1S', 'MZ1S', 'M1S', '.two'), 'MZ2S': ('FMZ2S', 'MZ2S', 'M2S', '.three'), 'HZ': ('FBZ0', 'HZ', 'H0', '.one'), 'NZ1': ('FBZ1', 'NZ1', 'N1', '.two'), 'NZ2': ('FBZ2', 'NZ2', 'N2', '.three')}
def certs(p, want=None):
    o = {}; i = -1
    for l in open(p):
        if '"cert"' in l[:20]:
            i += 1
            if want is None or i in want: o[i] = json.loads(l)
    return o
F = {j: c for j, c in certs('%s/%s.group.jsonl' % (FPK, g)).items() if 'par' in c}; par = {}
for j, c in F.items(): par.setdefault(c['par'][0], []).append(j)
PC = certs('%s/%s.group.jsonl' % (P, g), set(par)); fm = open('%s/%s.forms' % (P, g)).read().split()
MO = {}
if KI:
    for l in open(KI): a = l.split('\t'); MO[int(a[1])] = a[0]
def base(n, c):
    cd = c['cfg'][2]; Wd = c.get('W', 160); bx = width([z for x in c['X'] for z in x])
    return ''.join(['noncomputable def %s_pc : List Int := %s\nnoncomputable def %s_h : List Int := %s\nnoncomputable def %s_rR : List Nat := %s\nnoncomputable def %s_rI : List Nat := %s\n' % (n, ll(c['pc']), n, ll(c['h']), n, ll(c['rad'][:11]), n, ll(c['rad'][11:])),
        'noncomputable def %s_Xn : List (Nat × Nat) := [%s]\n' % (n, ',\n '.join('(%d, %d)' % (packN(cd, x[0], bx), packN(cd, x[1], bx)) for x in c['X'])),
        'noncomputable def %s_X : List MixTM5.CT := %s_Xn.map (ctN (pos %d %d %d %d) %d %d)\n' % (n, n, Wd, cd, *WEIGHTS[cd], bx, c.get('SX', 20))])
def ypoly(n, c):
    yd = c['cfg'][3]; Wd = c.get('W', 160); Y = c['Y']; by = width([z for y in Y for z in y]); rows = [Y[11 * a:11 * a + 11] for a in range(11)]
    return 'noncomputable def %s_Yn : List (List (Nat × Nat)) := [%s]\nnoncomputable def %s_Y : List (List MixTM5.CT) := %s_Yn.map fun row => row.map (ctN (pos %d %d %d %d) %d %d)\n' % (n, ',\n '.join('[' + ', '.join('(%d, %d)' % (packN(yd, a, by), packN(yd, b, by)) for a, b in row) + ']' for row in rows), n, n, Wd, yd, *WEIGHTS[yd], by, c.get('SY', 30))
def aff(p, s):
    C, W = [], []
    for t in range(3):
        H = p['h'][t]; c = (2 ** 65 * (s['pc'][t] - p['pc'][t]) + H) // (2 * H); w = (2 ** 65 * s['h'][t] + H) // (2 * H)
        while abs(c) + abs(w) > 2 ** 64: w -= 1
        assert abs(2 ** 64 * (s['pc'][t] - p['pc'][t]) - H * c) + abs(2 ** 64 * s['h'][t] - H * w) <= 2 * H, ('affine map', t); C.append(c); W.append(w)
    return C, W
from math import comb, ceil
MO3 = {}
def mos(D):
    """order of the coefficients: MixTM's monos (as in packN / Q.T.monos)"""
    if D not in MO3:
        MO3[D] = [(d - a, a - b, b) for d in range(D + 1) for a in range(d + 1) for b in range(a + 1)]
    return MO3[D]
def fsub(cs, D, al, be):
    p = {m: float(v) for m, v in zip(mos(D), cs) if v}
    for a in range(3):
        q = {}
        for m, v in p.items():
            for k in range(m[a] + 1): m2 = m[:a] + (k,) + m[a + 1:]; q[m2] = q.get(m2, 0.) + v * comb(m[a], k) * al[a] ** (m[a] - k) * be[a] ** k
        p = q
    return p
from fractions import Fraction
def fsubx(cs, D, al, be):
    """as fsub, exact (Fractions)"""
    p = {m: Fraction(v) for m, v in zip(mos(D), cs) if v}
    for a in range(3):
        q = {}
        for m, v in p.items():
            for k in range(m[a] + 1): m2 = m[:a] + (k,) + m[a + 1:]; q[m2] = q.get(m2, 0) + v * comb(m[a], k) * al[a] ** (m[a] - k) * be[a] ** k
        p = q
    return p
def room(p, s):
    """coefficient sum of the difference + finer radius, the 22 components one by one, EXACT (at scale 2^80 doubles lose 2^27 units, as much as the radii of small parts)"""
    al = [Fraction(s['pc'][t] - p['pc'][t], p['h'][t]) for t in range(3)]; be = [Fraction(s['h'][t], p['h'][t]) for t in range(3)]; D = p['cfg'][2]; f = 2 ** p.get('SX', 20); w = [0] * 22
    for j in range(11):
        for k in (0, 1):
            u = fsubx(p['X'][j][k], D, al, be); v = dict(zip(mos(D), s['X'][j][k])); d = sum(abs(u.get(m, 0) - v.get(m, 0)) for m in set(u) | set(v)) * f; w[j + 11 * k] = float(d) + s['rad'][j + 11 * k] + 65536
    return w
HEAD = os.environ.get('HEAD', '(searched anew)')          # what the head of a file says after its name
OPT = '\n\nset_option autoImplicit false\nset_option linter.all false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nset_option Elab.async false\n\n'
os.makedirs('%s/GKM/%s' % (SR, RS), exist_ok=True); idx = open('%s/GKM/%s.idx' % (SR, RS), 'w'); L = []; LQ = []
ONLY = {int(x) for x in os.environ['ONLY'].split(',')} if os.environ.get('ONLY') else None
for i in sorted(par):
    if ONLY is not None and i not in ONLY: continue
    c = PC[i]; js = sorted(par[i]); n = 'c%d' % i; fo = fm[i]; ns, pm, rf, po = FO[fo]; gR, gM, cd, yd = c['cfg']; k4 = ' '.join('HD45.MixKit80.K%s' % x for x in (gR, gM, cd, yd, '%d_lok' % gR, '%d_lok' % gM)); assert c.get('S') == 80; pg = 'HD45.%s.pm%s HD45.%s.om%s' % (ns, pm, ns, pm); d4 = lambda m: '%s_pc %s_h %s_rR %s_rI %s_X' % ((m,) * 5)
    if KI and any(j not in MO for j in js): print('open parts', g, i, [j for j in js if j not in MO]); continue
    LL = [max(x) for x in zip(*[room(c, F[j]) for j in js])]; rm = max(x / r for x, r in zip(LL, c['rad'])); big = rm > .97
    N = max(F[j]['par'][1] for j in js) + 1, max(F[j]['par'][2] for j in js) + 1, max(F[j]['par'][3] for j in js) + 1
    imp = ['GKN.R4', 'HD45.MixKitS80W224V1']; T = ''.join('import %s\n' % x for x in imp) + OPT + ('/-! %s ' + HEAD + ': pair certificate number %d of %s killed through %d finer certificates on the parts of its box (GKN.R3). -/\n\n') % ('GKM.%s.Q%d' % (RS, i), i, g, len(js))
    T += 'namespace GKM.%s.Q%d\n\nopen HDP1.KL2 GKF MixTM5 MixTMKits5 FLW494 WDL1 HA1.GK HA1.GK.TM2 GKN\n\n' % (RS, i) + base(n, c) + ypoly(n, c)
    if big: r2 = [max(int(x), int(ceil(1.04 * y)) + 65537) for x, y in zip(c['rad'], LL)]; T += 'noncomputable def %s_rR2 : List Nat := %s\nnoncomputable def %s_rI2 : List Nat := %s\n' % (n, ll(r2[:11]), n, ll(r2[11:])); print('larger radii', g, i, 'room %.2f' % rm)
    RR, RI = ('%s_rR2' % n, '%s_rI2' % n) if big else ('%s_rR' % n, '%s_rI' % n); d5 = '%s_pc %s_h %s %s %s_X' % (n, n, RR, RI, n)
    T += 'theorem pk : MixTMS.checkE %s 3 11 %s %s %s_Y = true := by decide +kernel\n' % (k4, pg, d5, n)
    for j in js:
        m = 's%d' % j; s = F[j]; C, W = aff(c, s)
        T += base(m, s)
        T += ypoly('s%d' % j, s); T += 'noncomputable def S%d : GKN.RF.SubC := ⟨%s_pc, %s_h, %s_rR, %s_rI, %s_X, s%d_Y, %s, %s⟩\n' % (j, m, m, m, m, m, j, ll(C), ll(W))
        T += 'theorem q%da : GKN.RF.parA %s_pc %s_h S%d.pc S%d.h S%d.c S%d.w = true := by decide +kernel\n' % (j, n, n, j, j, j, j)
        T += 'theorem q%db : GKN.RF.contA HD45.MixKit80.K%d HD45.MixKit80.K%d 11 %s_X S%d.X S%d.c S%d.w S%d.rR S%d.rI %s %s = true := by decide +kernel\n' % (j, gR, cd, n, j, j, j, j, j, RR, RI)
        T += 'theorem q%dc : MixTMS.checkE %s 3 11 %s S%d.pc S%d.h S%d.rR S%d.rI S%d.X S%d.Y = true := by decide +kernel\n' % (j, k4, pg, j, j, j, j, j, j)
        T += 'theorem q%d : GKN.RF.subOK %s %s %s S%d = true := by unfold GKN.RF.subOK; rw [q%da, q%db, q%dc]; rfl\n' % (j, k4, pg, d5, j, j, j, j)
    # cover tree: cuts of the grid
    pos = {tuple(F[j]['par'][1:]): a for a, j in enumerate(js)}
    def cut(a, k):   # cut between part k-1 and k on axis a: common end of the two
        j = next(j for j in js if F[j]['par'][1 + a] == k); return F[j]['pc'][a] - F[j]['h'][a]
    def tree(r):
        for a in range(3):
            if r[a][1] - r[a][0] > 1:
                m = (r[a][0] + r[a][1]) // 2; u, v = list(r), list(r); u[a] = (r[a][0], m); v[a] = (m, r[a][1]); return '(.node %d %s %s %s)' % (a, lit(cut(a, m)), tree(u), tree(v))
        return '(.leaf %d)' % pos[tuple(x[0] for x in r)]
    T += 'noncomputable def Sb : List GKN.RF.SubC := [%s]\nnoncomputable def tr : GKN.RF.CTr := %s\n' % (', '.join('S%d' % j for j in js), tree([(0, x) for x in N]))
    T += 'theorem cv : GKN.RF.covT (Sb.map fun s => (s.pc, s.h)) tr (fun t => %s_pc.getD t 0 - %s_h.getD t 0) (fun t => %s_pc.getD t 0 + %s_h.getD t 0) = true := by decide +kernel\n' % ((n,) * 4)
    T += 'theorem hSb : ∀ s ∈ Sb, GKN.RF.subOK %s %s %s s = true := by\n  intro s hs\n  simp only [Sb, List.mem_cons, List.not_mem_nil, or_false] at hs\n  rcases hs with %s\n%s' % (k4, pg, d5, ' | '.join(['rfl'] * len(js)), ''.join('  · exact q%d\n' % j for j in js))
    st = lambda m, T_, R_: 'HD45.%s.certSetF HD45.MixKit80.K%d HD45.MixKit80.K%d HD45.MixKit80.K%d %s %s %s' % (ns, gR, gM, cd, m, T_, R_)
    T += 'theorem r%d (T : C143L1.LBox) (Rg : ℝ → ℝ → ℝ → Prop) : ∀ b ∈ %s, ∃ s ∈ Sb, b ∈ %s :=\n  %sGKN.RF.ref_%s %s rfl rfl %s %s_Y pk Sb hSb tr cv T Rg%s\n' % (i, st(d4(n), 'T', 'Rg'), st('s.pc s.h s.rR s.rI s.X', 'T', 'Rg'), 'fun b hb => ' if big else '', rf, k4, d5, n, ' b (GKN.RF.mono_%s HD45.MixKit80.K%d HD45.MixKit80.K%d HD45.MixKit80.K%d %s_pc %s_h %s_rR %s_rI %s_rR2 %s_rI2 %s_X (by decide +kernel) (by decide +kernel) T Rg b hb)' % ((rf, gR, gM, cd) + (n,) * 7) if big else '')
    T += '\nend GKM.%s.Q%d\n\n#print axioms GKM.%s.Q%d.r%d\n' % (RS, i, RS, i, i); open('%s/GKM/%s/Q%d.lean' % (SR, RS, i), 'w').write(T); LQ.append('GKM.%s.Q%d' % (RS, i))
    if KI:
        q = 'GKM.%s.Q%d.' % (RS, i); R = ''.join('import %s\n' % x for x in ['GKM.%s.Q%d' % (RS, i)] + sorted(set(MO[j] for j in js))) + OPT + ('/-! %s ' + HEAD + ': pair certificate number %d of %s killed through %d finer certificates on the parts of its box: inclusion from Q%d, kills of the parts. -/\n\n') % ('GKM.%s.R%d' % (RS, i), i, g, len(js), i)
        R += 'namespace GKM.%s.R%d\n\nopen HDP1.KL2 GKF MixTM5 MixTMKits5 FLW494 WDL1 HA1.GK HA1.GK.TM2 GKN\n\n' % (RS, i) + ''.join('noncomputable def %s_%s : %s := %s%s_%s\n' % (n, x, ty, q, n, x) for x, ty in (('pc', 'List Int'), ('h', 'List Int'), ('rR', 'List Nat'), ('rI', 'List Nat'), ('X', 'List MixTM5.CT')))
        R += 'theorem c%d (T : C143L1.LBox) (Rg : ℝ → ℝ → ℝ → Prop) : %s ⊆ HDFIN.KW %s ∧ K03HG.Cover.negSet (%s) ⊆ HDFIN.KW %s := by\n  refine GKN.RF.kill_of_ref _ _ %sSb _ (%sr%d T Rg) ?_\n  intro s hs\n  simp only [%sSb, List.mem_cons, List.not_mem_nil, or_false] at hs\n  rcases hs with %s\n%s' % (i, st(d4(n), 'T', 'Rg'), po, st(d4(n), 'T', 'Rg'), po, q, q, i, q, ' | '.join(['rfl'] * len(js)), ''.join('  · exact %s.c%d T Rg\n' % (MO[j], j) for j in js))
        hh = hashlib.sha256(json.dumps([c['pc'], c['h'], c['rad'], c['X'], c['cfg'], c.get('W', 160), c.get('S', 64), c.get('SX', 20)]).encode()).hexdigest()[:20]; idx.write('GKM.%s.R%d\t%d\t%s\t%d\t%d\t%s\n' % (RS, i, i, fo, 30, len(js), hh))
        R += '\nend GKM.%s.R%d\n\n#print axioms GKM.%s.R%d.c%d\n' % (RS, i, RS, i, i); open('%s/GKM/%s/R%d.lean' % (SR, RS, i), 'w').write(R); L.append('GKM.%s.R%d' % (RS, i))
open('%s/GKM/%s.stage3' % (SR, RS), 'w').write(''.join(x + '\n' for x in L)); open('%s/GKM/%s.stage1' % (SR, RS), 'w').write(''.join(x + '\t170\n' for x in LQ)); print(g, 'refined parents printed', len(L), 'of', len(par))
