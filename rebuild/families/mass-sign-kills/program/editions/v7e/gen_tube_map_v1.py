"""Writes the two chart modules (programs and meaning) of a chart with a parameter map."""
import os
import sys
sys.path.insert(0, sys.argv[1])
import pk2_gen_v7 as G
import tube_map_v1 as TM
from gen_tube_scaled_v1 import ins

VN = ['p0', 'p1', 'p2']

def const(a, b):
    if b == 0:
        return '%d' % a if a >= 0 else '(-%d)' % -a
    s = 'Complex.I' if b == 1 else '(-Complex.I)' if b == -1 else '((%d) * Complex.I)' % b
    return s if a == 0 else '((%d) + %s)' % (a, s)

def tx(P, r, real, units, top=True):

    if not top and r in units:
        return units[r][0] if real else units[r][1]
    t = P[r]
    o = t[0]
    if o == 'var':
        return (VN[t[1]] if real else '(%s : ℂ)' % VN[t[1]]) if t[1] < 3 else 'y %d' % (t[1] - 13)
    if o == 'cst':
        return const(t[1], t[2])
    if o == 'cstD':
        return '(%s / 2 ^ %d)' % (const(t[1], t[2]), t[3])
    if o == 'kmul':
        return '(%s * %s)' % (const(t[2], t[3]), tx(P, t[1], real, units, False))
    if o == 'neg':
        return '(-%s)' % tx(P, t[1], real, units, False)
    return '(%s %s %s)' % (tx(P, t[1], real, units, False), {'add': '+', 'sub': '-', 'mul': '*'}[o], tx(P, t[2], real, units, False))

def mono(e, nm):
    n = ['%s ^ %d' % (nm[k], a) for k, a in e.items() if a > 0]
    d = ['%s ^ %d' % (nm[k], -a) for k, a in e.items() if a < 0]
    s = ' * '.join(n) or '1'
    return '(%s)' % s if not d else '(%s / (%s))' % (s if len(n) < 2 else '(%s)' % s, ' * '.join(d))

def _neg_e(c, G):

    o0, o1, il = c['own'][0], c['own'][1], c.get('i1l', ({'e1': -1}, 1))
    if any(isinstance(z[1], G.Reg) for z in (o0, o1, il)):
        return False
    nz = lambda d: {k: v for k, v in d.items() if v}
    try:
        q = complex(o1[1]) + complex(o0[1]) * complex(il[1])
    except TypeError:
        return False
    return nz(o1[0]) == nz({k: o0[0].get(k, 0) + il[0].get(k, 0) for k in set(o0[0]) | set(il[0])}) and abs(q) < 1e-12

WCOLLN = '''/-- kit 4.5: `W_coll` for charts with e = -(a i) (the left side depends on e ^ 2 only) -/
theorem W_collN (c P a e h i f e1 Eh Fh : ℂ) (he : e = -(a * i)) (hh : c * h = -(P * f * i)) (hi : e1 * i = 1) (hE : Eh = e1 ^ 2 - 1) (hF : Fh = f ^ 2 - 1) :
    c ^ 2 * (1 - a ^ 2) * (e ^ 2 * ((c ^ 2 * h) ^ 2 - P ^ 4)) + (P ^ 2 - c ^ 2) * ((c ^ 2 * h) ^ 2 * (e ^ 2 - a ^ 4)) =
      (c ^ 2 * (a ^ 2 * P ^ 2)) * i ^ 4 * (a ^ 2 * (c ^ 2 * (f ^ 2 * Eh)) - (a ^ 2 * P ^ 2) * (e1 ^ 2 * Fh) + P ^ 2 * (Fh - Eh)) := by
  have h0 := SEHV.Trace.W_coll c P a (-e) h i f e1 Eh Fh (by rw [he]; ring) hh hi hE hF
  rw [neg_sq] at h0
  exact h0

'''

def main():
    out, name = sys.argv[2:4]
    NEGW = [False]
    NEED6 = [False]
    sp = TM.spec(name)
    K, cls = sp.K, sp.cls
    sp.GG = list(sp.GG) + ['0 < p0'] * max(0, 3 - len(sp.GG))
    A = '''import SEHV.TubeProgHV1

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option linter.all false

/-! SEHV.CSP.%s (seHv1 py/gen_tube_map_v1.py): programs of the mass kill, own chart with a parameter map, class %s -/

namespace SEHV.CSP.%s

open MixHoTM.V0

''' % (name, cls, name)
    nu = getattr(sp, 'n', 6)
    B = 'import SEHV.TubeKillNV1\n' * (nu != 6) + '''import SEHV.TubeKillGV1
import SEHV.TubeTraceV1
import SEHV.CSP.%s

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option linter.all false

/-! SEHV.CSG.%s (seHv1 py/gen_tube_map_v1.py): own chart with a parameter map, class %s: map, own unknowns, meaning of the programs, kills -/

namespace SEHV.CSG.%s

open MixHoTM.V0 MixHoTM.Sem MixHoTM.Eval MixHoTM.ChkE MixHoTM.KG MixHoTM.Chk MixTM5 MixTMS MixTMKitsW192 PK2 EKSL.TC SEHV.TubeProg2 SEHV.TubeTest2 SEHV.TubeProgH SEHV.TubeKill4 SEHV.TubeKillH
open SEHV.TubeKillG SEHV.CSP.%s%s

noncomputable section

''' % (name, name, cls, name, name, ' SEHV.TubeKillN' * (nu != 6))
    ng_ = len(sp.GG)
    hgp = lambda i: ('2.' * i + '1') if i < ng_ - 1 else '2.' * (ng_ - 2) + '2'
    gix = lambda v: hgp(sp.GG.index('0 < ' + v))
    assert sp.GG[0] == '0 < p0' and ng_ >= 3, 'GG must start with 0 < p0 and have at least three entries'
    ln = []
    for f in range(4):
        rec = []
        P, outs, N, D, T = TM.prog_map(G, name, f, rec)
        ln.append(len(P))
        A += 'noncomputable def prog%d : List Ins := [%s]\nnoncomputable def out%d : List ℕ := [%s]\n' % (f, ', '.join(map(ins, P)), f, ', '.join(map(str, outs)))
        c = T['chart']
        kind = {k: z for k, _, z in c['U']}
        ureg = {k: v.i for k, v, _ in c['U'] if isinstance(v, G.Reg)}
        SQ = {'rt': 'p2', 'hs': 'p0', 'hr': 'p1'}
        sq = lambda k, r: ('Real.sqrt %s' % SQ[k] if r else '((Real.sqrt %s : ℝ) : ℂ)' % SQ[k]) if k in SQ else '2'
        poly = [k for k in ureg if ureg[k] > 2]
        un = {ureg[k]: (('U_%s p0 p1 p2' % k,) * 1 + ('(U_%s p0 p1 p2 : ℂ)' % k,) if kind[k] == '+' else (None, 'U_%s p0 p1 p2 y' % k)) for k in poly}
        un = {r: ('(%s)' % a if a else None, b if kind[k] == '+' else '(%s)' % b) for (r, (a, b)), k in zip(un.items(), poly)}
        nmR = {k: (sq(k, 0) if k not in ureg else 'R %d' % ureg[k]) for k in kind}
        nmC = {k: (sq(k, 0) if k not in ureg else un[ureg[k]][1] if k in poly else '(%s : ℂ)' % VN[ureg[k]]) for k in kind}
        nmr = {k: ('(%s)' % sq(k, 1) if k not in ureg else un[ureg[k]][0] if k in poly else VN[ureg[k]]) for k in kind if kind[k] == '+'}
        val = lambda v, real, u=un: (tx(P, v.i, real, u) if isinstance(v, G.Reg) else const(int(complex(v).real), int(complex(v).imag)))
        if f == 0:
            udef = [(k, tx(P, ureg[k], kind[k] == '+', {r: z for r, z in un.items() if r != ureg[k]})) for k in poly]
            seen, bad = set(), False
            for k, t_ in udef:
                if any(('U_%s p0' % q) in t_ for q in poly if q != k and q not in seen):
                    bad = True
                seen.add(k)
            for k, t_ in (sorted(udef, key=lambda z: ureg[z[0]]) if bad else udef):
                B += 'def U_%s (p0 p1 p2 : ℝ)%s := %s\n' % (k, ' : ℝ' if kind[k] == '+' else ' (y : ℕ → ℂ) : ℂ', t_)
            if getattr(sp, 'tf', None):
                B += 'def tf : ℝ → ℝ → ℝ → ℝ := fun p0 p1 p2 => %s\n' % sp.tf
            for nm, z in (('uf', c['u']), ('Cf', c['C']), ('tf', c['t'])):
                if z is None:
                    continue
                B += 'def %s : ℝ → ℝ → ℝ → ℝ := fun p0 p1 p2 => %s * %s\n' % (nm, mono(z[0], nmr), val(z[1], True))
            B += '/-- the domain: positive units -/\ndef GG : ℝ → ℝ → ℝ → Prop := fun p0 p1 p2 => %s\n' % ' ∧ '.join(sp.GG)
            B += '/-- the own unknowns (a2, e, d35, d12, d13, d23) -/\ndef own : ℝ → ℝ → ℝ → (ℕ → ℂ) → ℕ → ℂ := fun p0 p1 p2 y j =>\n  match j with\n'
            for j, z in enumerate(c['own']):
                B += '  | %s => %s * %s\n' % (j if j < 5 else '_', mono(z[0], nmC), val(z[1], False))
            ng = len(sp.GG)
            for k in poly:
                if kind[k] == '+':
                    B += '''theorem pos_%s (p0 p1 p2 : ℝ) (hg : GG p0 p1 p2) : 0 < U_%s p0 p1 p2 := by
  obtain ⟨%s⟩ := hg
  unfold U_%s
  first
    | positivity
    | (nlinarith [mul_self_nonneg p2])
%s
''' % (k, k, ', '.join('g%d' % i for i in range(ng)), k, '\n'.join('    | (refine lt_of_lt_of_eq g%d ?_; ring1)' % i for i in range(ng)))
            if any(k not in ureg for k in kind):
                pass
            B += '''theorem pos_u (p0 p1 p2 : ℝ) (hg : GG p0 p1 p2) : 0 < uf p0 p1 p2 := by
%s  obtain ⟨%s⟩ := hg
  have hv : (0 : ℝ) < %s := by
    first
    | positivity
%s
  unfold uf
  positivity
theorem ne_0 (p0 p1 p2 : ℝ) (hg : GG p0 p1 p2) : p0 ≠ 0 := ne_of_gt hg.1

''' % (''.join('  have q_%s := pos_%s p0 p1 p2 hg\n' % (k, k) for k in poly if kind[k] == '+'), ', '.join('g%d' % i for i in range(ng)), val(c['u'][1], True),
                '\n'.join('    | (refine lt_of_lt_of_eq g%d ?_; ring1)' % i for i in range(ng)))

        pwf = {}
        for (k, n), v in T['pw'].items():
            if isinstance(v, G.Reg) and n > 1:
                pwf[v.i] = (k, n)
        iN, iD = N.v.i, D.v.i
        last = max(iN, iD)
        rg = lambda k: 'r%d' % k
        H = []
        for k in range(last + 1):
            t = P[k]
            if t[0] == 'var':
                if t[1] < 3:
                    H.append('  have r%d : R %d = (%s : ℂ) := (H %d (by decide)).trans e%d' % (k, k, VN[t[1]], k, t[1]))
                elif t[1] >= 13:
                    H.append('  have r%d : R %d = y %d := (H %d (by decide)).trans (ey %d (by norm_num))' % (k, k, t[1] - 13, k, t[1] - 13))
                continue
            b = {'cst': lambda: '((%d : ℤ) : ℂ) + ((%d : ℤ) : ℂ) * Complex.I' % (t[1], t[2]), 'cstD': lambda: '(((%d : ℤ) : ℂ) + ((%d : ℤ) : ℂ) * Complex.I) / 2 ^ %d' % (t[1], t[2], t[3]), 'kmul': lambda: '(((%d : ℤ) : ℂ) + ((%d : ℤ) : ℂ) * Complex.I) * R %d' % (t[2], t[3], t[1]),
                 'neg': lambda: '-R %d' % t[1]}.get(t[0], lambda: 'R %d %s R %d' % (t[1], {'add': '+', 'sub': '-', 'mul': '*'}.get(t[0]), t[2]))()
            H.append('  have r%d : R %d = %s := %s' % (k, k, b, ('H %d (by decide)' if t[0] != 'cstD' else '(H %d (by decide)).trans (SEHV.Trace.dyC_eq _ _ _)') % k))
        for i, (k, n) in sorted(pwf.items()):
            a, b = P[i][1:3]
            H.append('  have p%d : R %d = %s ^ %d := by rw [r%d%s]; ring' % (i, i, nmR[k], n, i, ''.join(', p%d' % z for z in sorted({a, b}) if z in pwf)))

        def cone(rs, stop=()):
            s, st = set(), list(rs)
            while st:
                k = st.pop()
                if k in s or k in stop:
                    continue
                s.add(k)
                t = P[k]
                st += [t[1]] if t[0] in ('kmul', 'neg') else list(t[1:3]) if t[0] in ('add', 'sub', 'mul') else []
            return sorted(s)
        cst = [k for k in range(last + 1) if P[k][0] in ('cst', 'cstD')]
        us = sorted(ureg[k] for k in poly)
        for k in sorted(poly, key=lambda q: ureg[q]):
            H.append('  have t_%s : R %d = %s := by\n    simp only [%s]\n    simp only [%s%s]\n    all_goals (push_cast; ring1)' % (
                k, ureg[k], un[ureg[k]][1], ', '.join('U_%s' % q for q in poly if ureg[q] == ureg[k]), ', '.join('r%d' % z for z in cone([ureg[k]], [u for u in us if u != ureg[k]])),
                ''.join(', t_%s' % q for q in poly if ureg[q] < ureg[k])))
        for k in kind:
            if k in SQ:
                H.append('  have n_%s : ((Real.sqrt %s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hg.%s).ne\'' % (k, SQ[k], gix(SQ[k])))
            if k not in ureg:
                continue
            if k not in poly:
                H.append('  have n_%s : R %d ≠ 0 := by rw [r%d]; exact_mod_cast ne_of_gt hg.%s' % (k, ureg[k], ureg[k], gix(VN[ureg[k]])))
            elif kind[k] == '+':
                H.append('  have n_%s : R %d ≠ 0 := by rw [t_%s]; exact_mod_cast ne_of_gt (pos_%s p0 p1 p2 hg)' % (k, ureg[k], k, k))
            elif k in ('pl', 'qk'):
                H.append('  have n_%s : R %d ≠ 0 := by\n    intro h\n    have := congrArg Complex.re h\n    simp only [%s] at this\n    push_cast at this\n    norm_num [pow_succ] at this' % (k, ureg[k], ', '.join('r%d' % z for z in cone([ureg[k]]))))
            else:
                jn = next((j for j in (0, 1, 2) if c['own'][j][0].get(k, 0) < 0), None)
                if jn is None:
                    jn = next((j for j in (3, 4, 5) if c['own'][j][0].get(k, 0) < 0), 1)
                    NEED6[0] = NEED6[0] or jn >= 3
                H.append('  have n_%s : R %d ≠ 0 := by\n    intro h\n    apply o%d\n    rw [t_%s] at h\n    simp only [own, h]\n    simp' % (k, ureg[k], jn, k))

        cs = ['I%d' % z for z in ()]
        leafX = {'one': '(1 : ℂ)', 'u': '(uf p0 p1 p2 : ℂ)', 'C': '(Cf p0 p1 p2 : ℂ)', 'it': '((tf p0 p1 p2 : ℂ) * Complex.I)', 'q': '(1 + (tf p0 p1 p2 : ℂ) * Complex.I)'}
        for j in range(6):
            leafX['own%d' % j] = 'own p0 p1 p2 y %d' % j
        iP, iC, ih = T['P'].n, T['Cq'].n, None
        for i, (kd, ar, e, v) in enumerate(rec):
            if kd == 'own2':
                ih = i
        leafX['PmC'], leafX['PpCh'], leafX['ChmP'], leafX['omh'] = 'X%d - X%d' % (iP, iC), 'X%d + X%d * X%s' % (iP, iC, ih), 'X%d * X%s - X%d' % (iC, ih, iP), '1 - X%s' % ih
        vs = lambda v: 'R %d' % v.i if isinstance(v, G.Reg) else const(int(complex(v).real), int(complex(v).imag))
        close = 'first\n      | (field_simp; done)\n      | (field_simp; ring1)\n      | ring1\n      | (ring_nf; simp only [Complex.I_sq, SEHV.Trace.I3, SEHV.Trace.I4, SEHV.Trace.I5, SEHV.Trace.I6]; ring1)\n      | (field_simp; ring_nf; simp only [Complex.I_sq, SEHV.Trace.I3, SEHV.Trace.I4, SEHV.Trace.I5, SEHV.Trace.I6]; ring1)'
        iu, ia = next(i for i, z in enumerate(rec) if z[0] == 'u'), next(i for i, z in enumerate(rec) if z[0] == 'own0')
        iit = next(i for i, z in enumerate(rec) if z[0] == 'it')
        leafX['PpC'], leafX['OA'] = 'X%d + X%d' % (iP, iC), '1 - X%d ^ 2' % ia
        leafX['P'] = ['(1 + X{i}) + (1 - X{i}) * (X{u} * X{a})', '(1 - X{i}) + (1 + X{i}) * (X{u} * X{a})', '(1 - X{i}) * (1 + X{u} * X{a})'][K].format(i=iit, u=iu, a=ia)
        iE, iF = [next((i for i, z in enumerate(rec) if z[0] == q_), 0) for q_ in ('Eh', 'Fh')]
        leafX['FE'] = 'X%d - X%d' % (iF, iE)
        for kd, ar, e, v in rec:
            if kd in ('Eh', 'Fh', 'f1', 'i1', 'e1'):
                leafX[kd] = '%s * %s' % (mono(e, nmC), val(v, False))
        if K != 2:
            leafX['q'] = '(1 - (tf p0 p1 p2 : ℂ) * Complex.I)'
        qh = 'itl' in c
        if qh:
            leafX['q'] = '1 %s X%d' % ('+' if K == 2 else '-', iit)
        prev = max([v.i for kd, ar, e, v in rec if kd not in ('add', 'sub', 'mul', 'up') and isinstance(v, G.Reg)] + list(ureg.values()))
        allr = ', '.join('r%d' % z for z in range(last + 1) if P[z][0] != 'var' or P[z][1] < 3 or P[z][1] >= 13)
        for i, (kd, ar, e, v) in enumerate(rec):
            m = mono(e, nmR)
            hi = v.i if isinstance(v, G.Reg) else prev
            if kd == 'up':
                rr = [z for z in range(prev + 1, hi + 1)]
                H.append('  have h%d : X%d = %s * %s := by\n    rw [h%d]\n    try simp only [%s]\n    all_goals (push_cast; %s)' % (i, ar[0], m, vs(v), ar[0], ', '.join([('p%d' if z in pwf else 'r%d') % z for z in sorted(set(rr) | set(cst) | {z for z in pwf if z <= hi})] or ['pow_one']), close))
                prev = max(prev, hi)
                continue
            if kd in ('add', 'sub', 'mul'):
                X = 'X%d %s X%d' % (ar[0], {'add': '+', 'sub': '-', 'mul': '*'}[kd], ar[1])
            else:
                X = leafX[kd]
            H.append('  obtain ⟨X%d, x%d⟩ : ∃ z : ℂ, z = %s := ⟨_, rfl⟩' % (i, i, X))
            if kd in ('add', 'sub', 'mul'):
                rr = [z for z in range(prev + 1, hi + 1)]
                fs = [('p%d' if z in pwf else 'r%d') % z for z in sorted(set(rr) | set(cst) | {z for z in pwf if z <= hi})]
                H.append('  have h%d : X%d = %s * %s := by\n    rw [x%d, h%d%s]\n    try simp only [%s]\n    all_goals (push_cast; %s)' % (i, i, m, vs(v), i, ar[0], ', h%d' % ar[1] if ar[1] != ar[0] else '', ', '.join(fs), close))
                prev = max(prev, hi)
            elif kd in ('PmC', 'PpCh', 'ChmP', 'omh', 'P', 'PpC', 'OA', 'FE') or (kd == 'q' and qh):
                H.append('''  have h%d : X%d = %s * %s := by
    rw [x%d, %s]
    try simp only [%s]
    field_simp
    simp only [%s]
    push_cast
    first
      | (ring1)
      | (ring_nf; simp only [Complex.I_sq, SEHV.Trace.I3, SEHV.Trace.I4, SEHV.Trace.I5, SEHV.Trace.I6]; ring1)''' % (
                    i, i, m, vs(v), i, ', '.join('h%d' % z for z in {'PmC': (iP, iC), 'PpCh': (iP, iC, ih), 'ChmP': (iC, ih, iP), 'omh': (ih,), 'P': (iit, iu, ia), 'PpC': (iP, iC), 'OA': (ia,), 'FE': (iF, iE), 'q': (iit,)}[kd]),
                    ', '.join(['r%d' % z for z in cst] + ['mul_one']), ', '.join('r%d' % z for z in cone([z.i for z in [v, T['P'].v, T['Cq'].v, rec[iu][3], rec[ia][3], rec[iit][3], rec[iE][3], rec[iF][3]] + ([rec[ih][3]] if ih is not None else []) if isinstance(z, G.Reg)] + us + [0, 1, 2]))))
            else:
                r = [v.i] if isinstance(v, G.Reg) else []
                fn = {'u': 'uf', 'C': 'Cf', 'it': 'tf', 'q': 'tf'}.get(kd, 'own')
                H.append('''  have h%d : X%d = %s * %s := by
    rw [x%d]
    simp only [%s]
    all_goals (push_cast; first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1))''' % (i, i, m, vs(v), i, ', '.join(([fn] if kd not in ('one', 'Eh', 'Fh', 'f1', 'i1', 'e1', 'FE') else []) + ['r%d' % z for z in cone(r + list(range(3)), us)] + ['t_%s' % k for k in poly] + ['one_mul', 'mul_one']) if kd != 'q' else
                                   ', '.join(['tf'] + ['U_%s' % q for q in poly if any(e.get(k) and ureg[q] == ureg[k] for k in poly)] + ['r%d' % z for z in cone([v.i if isinstance(v, G.Reg) else ureg['qk' if 'qk' in ureg else 'pl']], us)] + ['t_%s' % k for k in poly] + ['pow_one', 'one_mul', 'mul_one'])))
        nN, nD = [i for i, z in enumerate(rec) if z[0] == 'up']
        aN, aD = rec[nN][1][0], rec[nD][1][0]

        def xc(r, stop):
            s, st = set(), [r]
            while st:
                k = st.pop()
                if k in s or k in stop:
                    continue
                s.add(k)
                kd, ar = rec[k][:2]
                st += ar if kd in ('add', 'sub', 'mul') else {'PmC': [iP, iC], 'PpCh': [iP, iC, ih], 'ChmP': [iP, iC, ih], 'omh': [ih], 'P': [iit, iu, ia], 'PpC': [iP, iC], 'OA': [ia], 'FE': [iF, iE], 'q': [iit] if qh else []}.get(kd, [])
            return ', '.join('x%d' % k for k in sorted(s))
        if 'W' in T and T['W'].n is not None:
            ix = {z[0]: i for i, z in enumerate(rec) if z[0] not in ('add', 'sub', 'mul', 'up')}
            cc = lambda *q: ', '.join('r%d' % z for z in cone([rec[i][3].i for i in q if isinstance(rec[i][3], G.Reg)] + us + [0, 1, 2]))
            tl = '''
    try simp only [%s, mul_one]
    field_simp
    simp only [%s]
    push_cast
    first
      | ring1
      | (ring_nf; simp only [Complex.I_sq, SEHV.Trace.I3, SEHV.Trace.I4, SEHV.Trace.I5, SEHV.Trace.I6]; ring1)'''
            cs1 = ', '.join('r%d' % z for z in cst)
            iW, a0, a1, a2_, i1, f1, e1, Eh, Fh = T['W'].n, ix['own0'], ix['own1'], ix['own2'], ix['i1'], ix['f1'], ix['e1'], ix['Eh'], ix['Fh']
            nsg = _neg_e(c, G)
            NEGW[0] = NEGW[0] or nsg
            wt = ('''  have he : own p0 p1 p2 y 1 = own p0 p1 p2 y 0 * X%d := by
    rw [← x%d, ← x%d, h%d, h%d, h%d]
    try simp only [%s]
    push_cast
    field_simp
''' if not nsg else '''  have he : own p0 p1 p2 y 1 = -(own p0 p1 p2 y 0 * X%d) := by
    rw [← x%d, ← x%d, h%d, h%d, h%d]
    try simp only [%s]
    push_cast
    first
      | (field_simp; done)
      | (field_simp; ring1)
''') % (i1, a1, a0, a1, a0, i1, cs1 or 'pow_one')
            wt += '  have hh : X%d * own p0 p1 p2 y 2 = -(X%d * X%d * X%d) := by\n    rw [← x%d, h%d, h%d, h%d, h%d, h%d]' % (iC, iP, f1, i1, a2_, iC, a2_, iP, f1, i1) + tl % (cs1, cc(iC, a2_, iP, f1, i1)) + '\n'
            wt += '  have hi : X%d * X%d = 1 := by\n    rw [h%d, h%d]\n    try simp only [%s]\n    push_cast\n    field_simp\n' % (e1, i1, e1, i1, cs1)
            for nm, i, j in (('hE', Eh, e1), ('hF', Fh, f1)):
                wt += '  have %s : X%d = X%d ^ 2 - 1 := by\n    rw [h%d, h%d]\n    simp only [%s, pow_one, one_mul, mul_one]\n    push_cast\n    ring1\n' % (nm, i, j, i, j, cc(i, j))
            WT = wt
        else:
            WT = None
        H.append('''  have hP : PP (cK .%s) (uf p0 p1 p2 : ℂ) (tf p0 p1 p2 : ℂ) (own p0 p1 p2 y 0) = X%d := by
    simp (config := { decide := true }) only [PP, cK, ↓reduceIte]
    simp only [%s]
    ring
  have hq : (Cf p0 p1 p2 : ℂ) * qq (cK .%s) (tf p0 p1 p2 : ℂ) = X%d := by
    simp (config := { decide := true }) only [qq, cK, ↓reduceIte]
    simp only [%s]
    ring
@@  have hN : NF %d (cK .%s) (uf p0 p1 p2 : ℂ) (Cf p0 p1 p2 : ℂ) (tf p0 p1 p2 : ℂ) (own p0 p1 p2 y) = X%d := by
    simp only [NF, ##, gg, hP, hq]
    simp only [%s]
    ring
  have hD : DF %d (cK .%s) (uf p0 p1 p2 : ℂ) (Cf p0 p1 p2 : ℂ) (tf p0 p1 p2 : ℂ) (own p0 p1 p2 y) = X%d := by
    simp only [DF, DD, AA, BB, gg, hP, hq]
    simp only [%s]
    ring''' % (cls, iP, xc(iP, ()), cls, iC, xc(iC, ()), f, cls, aN, xc(aN, (iP, iC) + ((iW,) if WT else ())), f, cls, aD, xc(aD, (iP, iC))))
        H[-1] = H[-1].replace('##', 'hW' if WT else 'NN, AA, BB, WW').replace('@@', '' if not WT else WT + '''  have hW : WW (cK .%s) (uf p0 p1 p2 : ℂ) (Cf p0 p1 p2 : ℂ) (tf p0 p1 p2 : ℂ) (own p0 p1 p2 y) = X%d := by
    simp only [WW, AA, BB, gg, hP, hq]
    refine (SEHV.Trace.W_coll _ _ _ _ _ _ _ _ _ _ he hh hi hE hF).trans ?_
    simp only [%s]
    ring
''' % (cls, iW, xc(iW, (iP, iC, i1, f1, e1, Eh, Fh))))
        if WT and nsg:
            H[-1] = H[-1].replace('(SEHV.Trace.W_coll ', '(W_collN ', 1)
        eN, eD = rec[nN][2], rec[nD][2]
        rho = {k: eD.get(k, 0) - eN.get(k, 0) for k in kind if kind[k] == '+'}
        neg = lambda e: {k: -a for k, a in e.items()}
        rh = mono(rho, nmr)
        tu = ', '.join(['r0', 'r1', 'r2'] + ['t_%s' % k for k in poly])
        H.append('''  refine ⟨%s, %s, ?_, ?_, ?_⟩
  · %s
    positivity
  · show rget (ceval env prog%d) %d = _
    rw [hR, hN, h%d]
    rw [%s] at *
    push_cast
    field_simp
  · show rget (ceval env prog%d) %d = _
    rw [hR, hD, h%d]
    rw [%s] at *
    field_simp''' % (mono(neg(eD), nmC), rh, '\n    '.join(['have g0 := hg.1', 'have g1 := hg.2.1'] + (['have g2 := Real.sqrt_pos.mpr hg.%s' % gix('p2'), 'have g3 := hg.%s' % gix('p2')] if 'rt' in kind else []) + (['have g2 := Real.sqrt_pos.mpr hg.%s' % gix('p0'), 'have g3 := Real.sqrt_pos.mpr hg.%s' % gix('p1')] if 'hs' in kind else (['have g2 := hg.%s' % gix('p2')] if 2 in ureg.values() and 'rt' not in kind else [])) + ['have q_%s := pos_%s p0 p1 p2 hg' % (k, k) for k in poly if kind[k] == '+']), f, iN, nN, 'r0', f, iD, nD, 'r0'))

        H[-1] = '''  refine ⟨%s, %s, ?_, ?_, ?_⟩
  · %s
    positivity
  · show rget (ceval env prog%d) %d = _
    rw [hR, hN, h%d]
    first
      | (push_cast; ring1)
      | (have w : ((%s : ℝ) : ℂ) = %s := by
          push_cast
          simp only [%s]
         rw [w, show %s = %s by simp only [%s]]
         first
           | (field_simp; done)
           | (field_simp; ring))
  · show rget (ceval env prog%d) %d = _
    rw [hR, hD, h%d]
    first
      | ring1
      | (rw [show %s = %s by simp only [%s]]
         first
           | (field_simp; done)
           | (field_simp; ring))''' % (mono(neg(eD), nmC), rh, '\n    '.join(['have g0 := hg.1', 'have g1 := hg.2.1'] + (['have g2 := Real.sqrt_pos.mpr hg.%s' % gix('p2'), 'have g3 := hg.%s' % gix('p2')] if 'rt' in kind else []) + (['have g2 := Real.sqrt_pos.mpr hg.%s' % gix('p0'), 'have g3 := Real.sqrt_pos.mpr hg.%s' % gix('p1')] if 'hs' in kind else (['have g2 := hg.%s' % gix('p2')] if 2 in ureg.values() and 'rt' not in kind else [])) + ['have q_%s := pos_%s p0 p1 p2 hg' % (k, k) for k in poly if kind[k] == '+']),
                                 f, iN, nN, rh, mono(rho, nmR), tu, mono(neg(eD), nmC), mono(neg(eD), nmR), tu, f, iD, nD, mono(neg(eD), nmC), mono(neg(eD), nmR), tu)
        B += '''theorem ref%d : SEHV.Trace.refOK prog%d 0 = true := by decide +kernel
theorem scale%d : %s %d .%s uf Cf tf GG own (fun v => rget (ceval v prog%d) %d) (fun v => rget (ceval v prog%d) %d) := by
  intro p0 p1 p2 y env hg e0 e1 e2 ey o0 o1 o2%s
  obtain ⟨R, hR, H⟩ := SEHV.Trace.regs env prog%d ref%d
%s
''' % (f, f, f, ('SEHV.TubeKill6.ScaleG6' if NEED6[0] else 'ScaleG') if nu == 6 else 'ScaleN %d' % nu, f, cls, f, iN, f, iD, ' o3 o4 o5' if NEED6[0] else '', f, f, '\n'.join(H))

        need = sorted(set(cone(outs, (iN, iD))) - {iN, iD})
        V = []
        for k in need:
            t = P[k]
            b = {'var': lambda: 'v %d' % t[1], 'cst': lambda: '((%d : ℤ) : ℂ) + ((%d : ℤ) : ℂ) * Complex.I' % (t[1], t[2]), 'cstD': lambda: '(((%d : ℤ) : ℂ) + ((%d : ℤ) : ℂ) * Complex.I) / 2 ^ %d' % (t[1], t[2], t[3]), 'kmul': lambda: '(((%d : ℤ) : ℂ) + ((%d : ℤ) : ℂ) * Complex.I) * R %d' % (t[2], t[3], t[1]),
                 'neg': lambda: '-R %d' % t[1]}.get(t[0], lambda: 'R %d %s R %d' % (t[1], {'add': '+', 'sub': '-', 'mul': '*'}.get(t[0]), t[2]))()
            V.append('  have r%d : R %d = %s := %s' % (k, k, b, ('H %d (by decide)' if t[0] != 'cstD' else '(H %d (by decide)).trans (SEHV.Trace.dyC_eq _ _ _)') % k))
        B += '''theorem val%d (v : ℕ → ℂ) (h : v 0 ≠ 0) : ∀ i < 4, rget (ceval v prog%d) (out%d.getD i 0) =
    outN (rget (ceval v prog%d) %d) (rget (ceval v prog%d) %d) v i := by
  intro i hi
  obtain ⟨R, hR, H⟩ := SEHV.Trace.regs v prog%d ref%d
%s
  simp only [hR]
  interval_cases i
%s
theorem ok%d : ProgOK prog%d := progOK_of _ (by decide +kernel)

''' % (f, f, f, f, iN, f, iD, f, f, '\n'.join(V), '\n'.join('  · show R %d = _\n    simp only [outN, %s]\n    push_cast\n    ring' % (z, ', '.join('r%d' % k for k in need)) for z in outs), f, f)
    A += '\n/-- the program and the registers of form `f` -/\nnoncomputable def progF (f : ℕ) : List Ins := match f with | 0 => prog0 | 1 => prog1 | 2 => prog2 | _ => prog3\n' \
         'noncomputable def outF (f : ℕ) : List ℕ := match f with | 0 => out0 | 1 => out1 | 2 => out2 | _ => out3\n\nend SEHV.CSP.%s\n' % name
    kl = ''.join('''  | %s => exact killGenG %d .%s _ _ _ _ pos_u _ _ _ scale%d prog%d out%d ok%d val%d ne_0 Kt hK hS hsub wd ts6 tsY c0 h0 c1 h1 c2 h2 st cenSt radN body outB neg cs hside h
''' % (f if f < 3 else '(n + 3)', f, cls, f, f, f, f, f) for f in range(4))
    B += '''section
variable (Kt : PK) (hK : LOK Kt) (hS : Kt.S = 64) (hsub : ∀ e ∈ M4, e ∈ MF Kt) (wd : ℕ) (ts6 tsY : List (ℕ × ℕ × ℕ))
  (c0 h0 c1 h1 c2 h2 : ℤ) (st : List (List ((ℕ × ℕ × ℕ) × ℤ))) (cenSt : List (List (ℕ × ℕ))) (radN : List ℕ) (body : List Ins) (outB : List ℕ)
  (cs : List (ℤ × ℤ × ℕ × ℕ)) (hside : sideOK h0 h1 h2 st = true)
include hK hS hsub hside
theorem killS (f : ℕ) (neg : Bool) (h : testP (progF f) (outF f) (if neg then 1 else 0) Kt hK wd ts6 c0 h0 c1 h1 c2 h2 st cenSt radN cs = true) :
    RG.RestBoxKillAll {g | g.1 ∈ sideSetG .%s uf Cf tf GG own neg Kt wd ts6 tsY c0 h0 c1 h1 c2 h2 cenSt radN body outB} := by
  match f with
%s/-- both sides on the mapped tube set: `phi = (1 / uf, Cf / uf, tf)`, `W = wCan own`, domain `GG` -/
theorem killTube (fA fB : ℕ) (hA : testP (progF fA) (outF fA) 0 Kt hK wd ts6 c0 h0 c1 h1 c2 h2 st cenSt radN cs = true)
    (hB : testP (progF fB) (outF fB) 1 Kt hK wd ts6 c0 h0 c1 h1 c2 h2 st cenSt radN cs = true) :
    RG.RestBoxKillAll {g | g.1 ∈ EKSL.TM.tubeSetG (C1PD.canCls .%s) (fun p0 p1 p2 => (1 / uf p0 p1 p2, Cf p0 p1 p2 / uf p0 p1 p2, tf p0 p1 p2))
      (fun p0 p1 p2 y => C1PD.wCan (own p0 p1 p2 y)) GG Kt wd ts6 tsY c0 h0 c1 h1 c2 h2 cenSt radN body outB} :=
  tubeSetG_of .%s uf Cf tf GG own Kt wd ts6 tsY c0 h0 c1 h1 c2 h2 cenSt radN body outB
    (killS Kt hK hS hsub wd ts6 tsY c0 h0 c1 h1 c2 h2 st cenSt radN body outB cs hside fA false hA)
    (killS Kt hK hS hsub wd ts6 tsY c0 h0 c1 h1 c2 h2 st cenSt radN body outB cs hside fB true hB)
end

end

end SEHV.CSG.%s

#print axioms SEHV.CSG.%s.killTube
''' % (cls, kl, cls, cls, name, name)
    if nu != 6:
        k = B.index('section\nvariable (Kt : PK)')
        Z = B[k:]
        for a_, b_ in (('killGenG ', 'killGenN %d ' % nu), ('testP (', 'testPN %d (' % nu), ('sideSetG .', 'sideSetN %d .' % nu), ('tubeSetG_of .', 'tubeSetN_of %d .' % nu), (' wd ts6 tsY c0', ' wd ts6 c0'),
                       ('(ts6 tsY : List', '(ts6 : List'), (' cenSt radN body outB', ' cenSt radN'), (' (body : List Ins) (outB : List ℕ)', '')):
            assert a_ in Z, a_
            Z = Z.replace(a_, b_)
        i1, i2 = Z.index('EKSL.TM.tubeSetG'), Z.index(' Kt wd ts6', Z.index('EKSL.TM.tubeSetG'))
        Z = Z[:i1] + 'tubeSetN %d .%s uf Cf tf GG own' % (nu, cls) + Z[i2:]
        B = B[:k] + Z
    if getattr(sp, 'canon', None):
        r2, r3, tt, G1, W1, pf = sp.canon
        B = B.replace('import SEHV.TubeKillGV1\n', 'import SEHV.TubeKillGV1\nimport SEHV.TubeCanonV1\n', 1)
        k = B.rindex('end\n\nend SEHV.CSG.')
        sd = ('sideSetG .%s uf Cf tf GG own neg Kt wd ts6 tsY c0 h0 c1 h1 c2 h2 cenSt radN body outB' if nu == 6 else 'SEHV.TubeKillN.sideSetN %d .%%s uf Cf tf GG own neg Kt wd ts6 c0 h0 c1 h1 c2 h2 cenSt radN' % nu) % cls
        B = B[:k] + '''/-- mass parameters, domain and canonical point of the chart -/
def r2C : ℝ → ℝ → ℝ → ℝ := %s
def r3C : ℝ → ℝ → ℝ → ℝ := %s
def tC : ℝ → ℝ → ℝ → ℝ := %s
def GC : ℝ → ℝ → ℝ → Prop := %s
def WC : ℝ → ℝ → ℝ → (ℕ → ℂ) → ℕ → ℂ := %s

/-- **the same kill in canonical form** (`SEHV.TubeKillG.canonSet`) -/
theorem toCanon (neg : Bool) (Kt : PK) (wd : ℕ) (ts6 tsY : List (ℕ × ℕ × ℕ)) (c0 h0 c1 h1 c2 h2 : ℤ) (cenSt : List (List (ℕ × ℕ))) (radN : List ℕ) (body : List Ins) (outB : List ℕ)
    (k : RG.RestBoxKillAll {g | g.1 ∈ %s}) :
    RG.RestBoxKillAll {g | g.1 ∈ SEHV.TubeKillG.canonSet %d .%s r2C r3C tC GC WC neg Kt wd ts6 c0 h0 c1 h1 c2 h2 cenSt radN} := by
  refine SEHV.TubeKillG.kill_canon %d .%s uf Cf tf r2C r3C tC GG GC own WC neg ?_ Kt wd ts6 c0 h0 c1 h1 c2 h2 cenSt radN k
%s

''' % (r2, r3, tt, G1, W1, sd, nu, cls, nu, cls, pf) + B[k:]
        B += '#print axioms SEHV.CSG.%s.toCanon\n' % name
    if getattr(sp, 'big', False):
        B = B.replace('import SEHV.TubeKillGV1\n', 'import SEHV.TubeKillGV1\nimport SEHV.TubeCongrV1\nimport EKSL.TubeBigV1\n', 1)
        k = B.rindex('end\n\nend SEHV.CSG.')
        B = B[:k] + '''/-- the same kill on the set with ekChart1's unknowns map `EKSL.TB.Fbig` (`SEHV.TubeKillH.sideSetO`, superset of TOGPK.zeroSet) -/
theorem toO (neg : Bool) (Kt : PK) (wd : ℕ) (ts6 tsY : List (ℕ × ℕ × ℕ)) (c0 h0 c1 h1 c2 h2 : ℤ) (cenSt : List (List (ℕ × ℕ))) (radN : List ℕ) (body : List Ins) (outB : List ℕ)
    (k : RG.RestBoxKillAll {g | g.1 ∈ sideSetG .%s uf Cf tf GG own neg Kt wd ts6 tsY c0 h0 c1 h1 c2 h2 cenSt radN body outB}) :
    RG.RestBoxKillAll {g | g.1 ∈ sideSetO .%s (fun _ _ _ y => EKSL.TB.Fbig y) neg Kt wd ts6 tsY c0 h0 c1 h1 c2 h2 cenSt radN body outB} :=
  side_congrO .%s uf Cf tf GG own (fun _ _ _ y => EKSL.TB.Fbig y) neg (fun u C t y h => ⟨⟨h, h, h⟩, by simp only [uf]; all_goals ring_nf, by simp only [Cf]; all_goals ring_nf, by simp only [tf]; all_goals ring_nf, by
    intro j hj
    interval_cases j <;> simp only [own, EKSL.TB.Fbig] <;> ring⟩) Kt wd ts6 tsY c0 h0 c1 h1 c2 h2 cenSt radN body outB k

''' % (cls, cls, cls) + B[k:]
        B += '#print axioms SEHV.CSG.%s.toO\n' % name
    if NEGW[0]:
        B = B.replace('noncomputable section\n\n', 'noncomputable section\n\n' + WCOLLN, 1)
    if NEED6[0]:
        assert nu == 6, 'ScaleG6 for 7 unknowns: not yet'
        B = B.replace('import SEHV.TubeKillGV1\n', 'import SEHV.TubeKillGV1\nimport SEHV.TubeKill6V1\n', 1)
        assert B.count('exact killGenG ') == 4
        B = B.replace('exact killGenG ', 'exact SEHV.TubeKill6.killGenG6 ')
    for d, t in (('CSP', A), ('CSG', B)):
        os.makedirs('%s/SEHV/%s' % (out, d), exist_ok=True)
        fn = '%s/SEHV/%s/%s.lean' % (out, d, name)
        with open('%s.tmp%d' % (fn, os.getpid()), 'w') as fh:
            fh.write(t)
        os.replace('%s.tmp%d' % (fn, os.getpid()), fn)
    print('wrote', name, 'instructions', ln)

if __name__ == '__main__':
    main()
