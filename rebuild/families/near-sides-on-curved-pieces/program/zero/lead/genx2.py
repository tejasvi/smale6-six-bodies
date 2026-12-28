import sys, os, json, math
from fractions import Fraction as Fr
from xl2 import *
PFX = C.KT.PF
def zi(x): return '%d' % x if x >= 0 else '(%d)' % x
def q(x): x = Fr(x); return '(%d : ℚ)' % x.numerator if x.denominator == 1 else '((%d : ℚ) / %d)' % (x.numerator, x.denominator)
def pcL(p): return '⟨%s⟩' % ', '.join(q(z) for z in p)
def sbL(b): return '⟨%s⟩' % ', '.join(str(int(z)) for z in b)
def moL(h): return '⟨%s, %s, %s, %s⟩' % (*[zi(int(z)) for z in h[0]], q(h[1]))
def prL(d): return '(%s, %s)' % (zi(d[0]), zi(d[1]))
def wnL(w): return '⟨%d, %s, %s, %s, %s, (%s, %s, %s), %d, %s, %s⟩' % (w['kd'], moL(w['hi']), *[prL(d) for d in w['d']], *[zi(z) for z in w['r']], w['q'], zi(w['wa']), zi(w['wb']))
def mqL(m): return '⟨%s, ⟨0, %s, %d⟩⟩' % (', '.join(zi(z) for z in m.x.e), ', '.join('%s, %s' % (zi(a), zi(b)) for a, b in zip(m.x.g.a, m.x.g.b)), m.x.g.r)
def e3L(e): return '(%s, %s, %s)' % tuple(zi(z) for z in e)
FMODS = json.load(open(os.path.dirname(os.path.abspath(__file__)) + '/fmods_c0.json'))
SO = ['set_option autoImplicit false', 'set_option maxRecDepth 100000', 'set_option linter.all false', 'set_option maxHeartbeats 0', 'set_option exponentiation.threshold 100000', '']
OPN = 'open MixHoTM.V0 MixHoTM.Sem MixHoTM.Eval MixHoTM.ChkE MixHoTM.KG MixHoTM.Chk MixHoTM.Kill MixTM5 MixTMS MixTMKitsW192 PK2'
def names(ID):
    cell, sd = ID.split('_'); X = cell + sd; fmod, kit, key = FMODS[X]; return dict(ID=ID, cell=cell, sd=sd, X=X, fmod=fmod, kit=kit, key=key, F='C1LT31.F.' + X, NS='C0XT.' + X, sdb='true' if sd == 'B' else 'false', arg='%s wd ts6 tsY cenSt radN body outB' % kit, GG='(fun p0 p1 p2 => GG p0 p1 p2 ∧ 0 < p2)')
def head(N, n, t): return ['/-! # %s.%s (W4; input 3, hEdgeF1): %s Standard axioms only. -/' % (N['NS'], n, t), '', 'namespace %s' % N['NS'], '', OPN, 'open C1LT31.MR.%s %s' % (N['key'], N['F']), 'open DBSWP DBSWP.SC DBSWP.WN DBSWP.TR C0X', 'open RKOMK2.H11RF (refI)', '']
def base(N):
    kit, F, sdb = N['kit'], N['F'], N['sdb']; hh = ' '.join(['(by norm_num [%s.TS])' % F] * 3); HF = '(C1LT31.PI.HFL TS L)'
    hY = '(C1LT31.PI.hYL TS L hL RG68.Z6 RG68.Z6 RG68.Z6 RG68.Z6 %s %s_lok rfl wd ts6 tsY cenSt radN rinN body outB\n      (fun p hp => C1LT31.PH.hYF TS RG68.Z6 RG68.Z6 RG68.Z6 RG68.Z6 %s %s_lok rfl wd ts6 tsY cenSt radN rinN body outB hlen hsgd (fun q => rfl) hloc ho hep hen\n        (fun l _ => rfl) (fun l _ => rfl) (fun l _ => rfl) (fun l _ => rfl) p hp))' % ((kit,) * 4)
    pre = '%s CC false (C1LT31.CE.soundE_of CC CCsound) TS ' + HF + ' %s %s %s_lok rfl wd ts6 tsY cenSt radN body outB %s\n    %s (fun p0 p1 p2 h => h)\n    %s\n    hrow r ePL B' % (sdb, kit, kit, hh, N['GG'], hY)
    I = '(inS CC TS %s %s .mix2 false r ePL B)' % (HF, sdb); com = '(hloc : HLoc) (hrow : HRow) (L : List C1LT31.PI.PE) (hL : L.all (C1LT31.PI.entOK TS) = true) (r : XGQ.P.Pc) (B : SB)'; bx = 'boxRN CC false TS %s %s r ePL B' % (HF, sdb)
    L = ['import %s' % N['fmod'], 'import C0X.FastV4', ''] + SO + head(N, 'Base', 'the data of side %s of %s for the leaves of C0X.PieceV4 in the plain chart.' % (N['sd'], N['cell']))
    L += ['/-- the zeros of the side whose point satisfies `W` -/', 'abbrev ZW (W : ℝ → ℝ → ℝ → Prop) : Set RG.BK := zS CC TS %s .mix2 %s %s W' % (sdb, N['arg'], N['GG']), 'abbrev Cl (W : ℝ → ℝ → ℝ → Prop) : Prop := RLF1.LeafCloseDXrG 0 (ZW W) (k0 .mix2)', '',
          'theorem mkW %s (fb : FB) (M : COLT.MQ) (eM : ℤ × ℤ × ℤ) (x2 : Fin 3 → Bool → H11E2S.C3F.Mo) (lit : Fin 3 → Bool → List Wn)' % com, '    (h : (%s && pieceTestWE fb (refI 3 %s) M eM x2 lit) = true) : Cl (Reg ePL B) := by' % (bx, I), '  rw [Bool.and_eq_true] at h', '  exact ' + pre % 'leafWESN' + ' fb 3 M eM x2 lit h.1 h.2', '',
          'theorem mkE %s (fb : FB) (k : Fin 3) (Mu : COLT.MQ) (n : LN) (N : NX) (M : COLT.MQ) (eM : ℤ × ℤ × ℤ) (x2 : Fin 3 → Bool → H11E2S.C3F.Mo) (lit : Fin 3 → Bool → List Wn)' % com, '    (h : (%s && pieceTestXE fb (refI 3 %s) k Mu n N M eM x2 lit) = true) : Cl (Reg ePL B) := by' % (bx, I), '  rw [Bool.and_eq_true] at h', '  exact ' + pre % 'leafXESN' + ' fb 3 k Mu n N M eM x2 lit h.1 h.2', '',
          'theorem mkX %s (fb : FB) (T0 : ℚ) (en : EnLit) (k : Fin 3) (Mu : COLT.MQ) (n : LN) (N : NX) (M : COLT.MQ) (eM : ℤ × ℤ × ℤ) (lit : Fin 3 → Bool → List Wn)' % com, '    (h : (%s && pieceTestX fb (refI 3 %s) T0 en k Mu n N M eM lit) = true) : Cl (Reg ePL B) := by' % (bx, I), '  rw [Bool.and_eq_true] at h', '  exact ' + pre % 'leafXSN' + ' fb 3 T0 en k Mu n N M eM lit h.1 h.2', '',
          'theorem mkR %s (k : Fin 3) (h : (%s && chkD (refI 3 %s) k) = true) : Cl (Reg ePL B) := by' % (com, bx, I), '  rw [Bool.and_eq_true] at h', '  exact ' + pre % 'leafDRSN' + ' 3 k h.1 h.2', '',
          'theorem mkD %s (k : Fin 3) (h : (boxOK CC TS %s r ePL B && chkD %s k) = true) : Cl (Reg ePL B) := by' % (com, HF, I), '  rw [Bool.and_eq_true] at h', '  exact ' + pre % 'leafDS' + ' k h.1 h.2', '', 'end %s' % N['NS'], '', '#print axioms %s.mkW' % N['NS'], '#print axioms %s.mkE' % N['NS'], '#print axioms %s.mkX' % N['NS'], '#print axioms %s.mkR' % N['NS'], '#print axioms %s.mkD' % N['NS']]
    return '\n'.join(L) + '\n'
def side_data(ID):
    st = load(LST[ID]); z = LST[ID].split(); sec = C.PH.section(z[4], z[0]); ts = XG.lean_list(sec, 'ts6'); return st, ts
def litL(nm, i, x, j='lits'): return ['def %s%s (j : Fin 3) (pos : Bool) : List Wn :=' % (nm, i), '  match j.val, pos with'] + ['  | %d, %s => [%s]' % (k[0], 'true' if k[1] else 'false', ', '.join(wnL(w) for w in ws)) for k, ws in sorted(x[j].items())] + ['  | _, _ => []']
def x2L(i, x): return ['def X%s (j : Fin 3) (pos : Bool) : H11E2S.C3F.Mo :=' % i, '  match j.val, pos with'] + ['  | %d, %s => %s' % (k[0], 'true' if k[1] else 'false', moL(m)) for k, m in sorted(x['x2'].items())] + ['  | _, _ => ⟨0, 0, 0, 1⟩']
def lnL(x):
    n, N = x['n'], x['N']; return '⟨%s⟩' % ', '.join(q(n[k]) for k in LNK), '⟨%s, %s, %s, %s⟩' % (', '.join(q(N[k]) for k in ('T1', 'M1', 'rho1', 'nu1', 'L0', 'cx')), zi(N['xi']), zi(N['xj']), e3L(x['e']))
def piece(N, st, ts, i, kind, B, r, x):

    chart, polys, rin, box, sd, cls = st; r = tuple(Fr(z) for z in r); I = PFX.ip2_of(r, ts); K = [C._pb(XG, 0, 0, 0, polys[j][0], polys[j][1], rin[j], rin[6 + j], r) for j in range(6)]; HF = '(C1LT31.PI.HFL TS L%s)' % i; IN = '(inS CC TS %s %s .mix2 false r%s ePL B%s)' % (HF, N['sdb'], i, i); bx = 'boxRN CC false TS %s %s r%s ePL B%s' % (HF, N['sdb'], i, i); a = 'hloc hrow L%s hL%s r%s B%s' % (i, i, i, i); hd = 'theorem p%s (hloc : HLoc) (hrow : HRow) : Cl (Reg ePL B%s) := ' % (i, i)
    L = ['def r%s : XGQ.P.Pc := %s' % (i, pcL(r)), 'def B%s : SB := %s' % (i, sbL(B)), 'def L%s : List C1LT31.PI.PE := [⟨%s, %s, [%s]⟩]' % (i, PFX.ip_lean(I), PFX.tab2_lean(I, ts), ', '.join(k.lean() for k in K)), 'theorem hL%s : L%s.all (C1LT31.PI.entOK TS) = true := by fastk' % (i, i)]
    if kind == 'D': return L + ['theorem t%s : (boxOK CC TS %s r%s ePL B%s && chkD %s %d) = true := by fastk' % (i, HF, i, i, IN, x), hd + 'mkD %s %d t%s' % (a, x, i), '']
    if kind == 'R': return L + ['theorem t%s : (%s && chkD (refI 3 %s) %d) = true := by fastk' % (i, bx, IN, x), hd + 'mkR %s %d t%s' % (a, x, i), '']
    L += ['def M%s : COLT.MQ := %s' % (i, mqL(x['MF']))] + litL('lit', i, x); eM = e3L(x['eM'])
    if kind == 'W': L += x2L(i, x); return L + ['theorem t%s : (%s && pieceTestWE .f%s (refI 3 %s) M%s %s X%s lit%s) = true := by fastk' % (i, bx, x['fb'], IN, i, eM, i, i), hd + 'mkW %s .f%s M%s %s X%s lit%s t%s' % (a, x['fb'], i, eM, i, i, i), '']
    X = x['x']; ln, nx = lnL(X); L += ['def U%s : COLT.MQ := %s' % (i, mqL(X['Mu'])), 'def n%s : LN := %s' % (i, ln), 'def N%s : NX := %s' % (i, nx)]
    if kind == 'E': L += x2L(i, x); return L + ['theorem t%s : (%s && pieceTestXE .f%s (refI 3 %s) %d U%s n%s N%s M%s %s X%s lit%s) = true := by fastk' % (i, bx, x['fb'], IN, X['k'], i, i, i, i, eM, i, i), hd + 'mkE %s .f%s %d U%s n%s N%s M%s %s X%s lit%s t%s' % (a, x['fb'], X['k'], i, i, i, i, eM, i, i, i), '']
    assert kind == 'X'; e = x['en'][1]; m = x['en'][2]; L += ['def e%s : EnLit := ⟨%s, %s, %s, %s, %s, %s, %s⟩' % (i, 'true' if e['z'] else 'false', q(e['kt']), q(e['t0']), q(e['x']), q(e['h2']), q(e['s']), ', '.join(zi(int(z)) for z in m))]
    return L + ['theorem t%s : (%s && pieceTestX .f%s (refI 3 %s) %s e%s %d U%s n%s N%s M%s %s lit%s) = true := by fastk' % (i, bx, x['fb'], IN, q(x['T0']), i, X['k'], i, i, i, i, eM, i), hd + 'mkX %s .f%s %s e%s %d U%s n%s N%s M%s %s lit%s t%s' % (a, x['fb'], q(x['T0']), i, X['k'], i, i, i, i, eM, i, i), '']
def module(N, nm, txt, body, thms): return '\n'.join(['import %s.Base' % N['NS'], ''] + SO + head(N, nm, txt) + body + ['end %s' % N['NS'], ''] + ['#print axioms %s.%s' % (N['NS'], t) for t in thms]) + '\n'
