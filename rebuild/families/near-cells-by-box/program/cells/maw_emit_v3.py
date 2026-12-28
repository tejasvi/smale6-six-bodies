import os as os_
ROOT_ = os_.path.abspath(__file__)
for _ in range(3):
    ROOT_ = os_.path.dirname(ROOT_)
import sys, os, json, subprocess
from fractions import Fraction as Fr
H = ROOT_ + '/program/cells/'
sys.path.insert(0, H)
sys.path += [H + 'ext_kt4f', H + 'ext_kt4f/pylib']
sys.set_int_max_str_digits(0)
import pairs9_v2 as P9
import pkl_rec_v1 as PR
import pkl_emit_v2 as PE
import light_rec_v3 as LR
import split_kill_v1 as SK
import split_fast_v1 as SF
import split_any_v1 as SA
import w_convert_v3 as WC
import macw1_trees_v1 as MT
import npamc_light_v2 as LV
import pickle
os.environ.setdefault('NPNP_KT4', H + 'ext_kt4f')
sys.path.append(H + 'ext_pair')
import pairkit_v1 as PK
B, E5, EM, SC = (P9.B, P9.E5, P9.EM, P9.SC)
KEYS9 = P9.KEYS9
G = ROOT_ + '/data/start/'
B5 = [0, 1, 2, 3, 4, 2, 4, 2, 4]
USED = (0, 1, 2, 3, 4, 7, 8)
HD = 'set_option autoImplicit false\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n'
KF = 'NPAMH1.BNRU.kfQI2BU'
MENU7 = B.MENU6U + ['TL%d' % c for c in range(32)]

def W(out, mod, s):
    p = os.path.join(out, *mod.split('.')) + '.lean'
    os.makedirs(os.path.dirname(p), exist_ok=True)
    open(p, 'w').write(s)

def specs():
    TR = json.load(open(G + 'bulk/in/gen_NR_MM_K.json'))
    UG = json.load(open(G + 'bulk/in/gen_NR_MM_B2U_v1.json'))
    K5 = LV.keys_of('NPAMH1.FQI2.kfQI2')
    S = {}
    for a in range(5):
        S[a] = tuple(K5[a][:4]) + (list(LV.MENU8), list(K5[a][4]))
    for a, bk in ((7, 'PNeP'), (8, 'PNf')):
        s = B.b2u_spec(TR, UG, bk)
        k = dict(s['kills'])
        if a == 7:
            k.update(MT.tl_menu())
        S[a] = (s['rows'], s['ex'], s['ey'], s['eL'], MENU7 if a == 7 else list(B.MENU6U), [k[n] for n in (MENU7 if a == 7 else B.MENU6U)])
    return S

def kd(a):
    return 'MACW1.KPX.kfPNePX' if a == 7 else '(%s ⟨%d, by decide⟩)' % (KF, a)
PKIND = (1, 2, 7)

def mode_kit(out, roots):
    S = specs()
    mods = []
    s = 'import KT4L.Defs\n\n' + HD + '\n/-! # MACW1K.K (maw_emit_v1): light keys of the kinds 0 .. 4, 7 (longer menu), 8 of NPAMH1.BNRU.kfQI2BU -/\n\nnamespace MACW1K.K\nopen KT4L\n\nnoncomputable section\n\n'
    for a in USED:
        r, ex, ey, eL, names, ks = S[a]
        s += '/-- kind %d = %s, menu %s -/\ndef k%d : Key where\n  F := [%s]\n  ex := %s\n  ey := %s\n  eL := %s\n  K := [%s]\n\n' % (a, KEYS9[a], ' '.join(names), a, ',\n    '.join((LV.le(t) for t in r)), LV.le(ex), LV.le(ey), LV.le(eL), ',\n    '.join((LV.le(t) for t in ks)))
    for a in USED:
        s += '/-- kind %d, rows without factors 1 and summands 0 (the rows of the certificate program) -/\ndef j%d : Key where\n  F := [%s]\n  ex := .cst 0 0\n  ey := .cst 0 0\n  eL := .cst 0 0\n  K := []\n\n' % (a, a, ',\n    '.join((LV.le(fold(t)) for t in S[a][0])))
    W(out, 'MACW1K.K', s + 'end\n\nend MACW1K.K\n')
    mods.append('L MACW1K.K')
    for a in USED:
        cf = None
        for rd in roots:
            d = rd + '/wbc/cert/'
            for f in sorted(os.listdir(d)):
                if f.startswith(KEYS9[a] + '_') and f.endswith('_W0.json') and f[len(KEYS9[a]) + 1:-8].isdigit():
                    cf = d + f
                    break
            if cf:
                break
        assert cf, ('no certificate for kind', a)
        subprocess.run([sys.executable, '-I', '-B', H + 'ext_kt4f/pkl_emit_v2.py', out, 'MACW1K', 'Ch%d' % a, 'Tst%d' % a, cf], check=True)
        mods += ['L MACW1K.Ch%d' % a, 'L MACW1K.Ch%dJ' % a, 'L MACW1K.Ch%dJ_ok' % a, 'H MACW1K.Ch%dH' % a]
    for a in PKIND:
        cf = '%s/pairchart_kind%d.json' % (out, a)
        assert os.path.exists(cf), cf
        subprocess.run([sys.executable, '-I', '-B', H + 'ext_kt4f/pkl_emit_v2.py', out, 'MACW1P', 'Pa%d' % a, 'TstP%d' % a, cf], check=True)
        mods += ['L MACW1P.Pa%d' % a, 'L MACW1P.Pa%dJ' % a, 'L MACW1P.Pa%dJ_ok' % a, 'H MACW1P.Pa%dH' % a]
    W(out, 'MACW1P.CP', '\n'.join(['import NPNP.Pair12V1', 'import MACW1K.K'] + ['import MACW1P.Pa%d' % a for a in PKIND]) + '\n\n' + HD + '\n/-! # MACW1P.CP: the pair programs are the twelve pinned pair rows of the light keys -/\n\n' + '\n'.join(('namespace MACW1P.CP%d\n%s\nend MACW1P.CP%d\n' % (a, '\n'.join(PK.heavy_link('MACW1P.Pa%d' % a, 'MACW1K.K.k%d' % a)), a) for a in PKIND)))
    mods.append('H MACW1P.CP')
    s = '\n'.join(['import MACW1.GlueKV1', 'import MACW1.FoldV1', 'import NPTL1.CEEqV1', 'import MACW1K.K'] + ['import MACW1K.Ch%d' % a for a in USED]) + '\n\n' + HD + '\n/-! # MACW1K.CE (maw_emit_v1): the light keys are the kinds; chart rows; kill equations for the whole menus -/\n\nnamespace MACW1K.CE\n\nopen HA1.GK L8B.F1.Iv\n\n'
    for a in USED:
        K, Kd = ('MACW1K.K.k%d' % a, kd(a))
        n = len(S[a][5])
        s += 'theorem E%d : KT4B.KeyEq %s %s :=\n  ⟨rfl, rfl, NPTL1.CEQ.rows_eq_of_all 7 (fun r => KT4B.toCE (KT4L.acc (KT4L.LE.cst 0 0) %s.F r)) (fun r => %s.F r) (by decide +kernel),\n   NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel), NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel), NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)⟩\n\n' % (a, Kd, K, K, Kd)
        s += 'theorem rows%d : NPAPK.rowsOK 7 MACW1K.Ch%d.body MACW1K.Ch%d.outB ((List.range 7).map (fun r => KT4B.toCE (KT4L.acc (KT4L.LE.cst 0 0) MACW1K.K.j%d.F r))) = true := by decide +kernel\n\n' % (a, a, a, a)
        s += 'theorem FD%d : ∀ r < 7, MACW1.FD.fold (KT4B.toCE (KT4L.acc (KT4L.LE.cst 0 0) %s.F r)) = KT4B.toCE (KT4L.acc (KT4L.LE.cst 0 0) MACW1K.K.j%d.F r) :=\n  NPTL1.CEQ.rows_eq_of_all 7 (fun r => MACW1.FD.fold (KT4B.toCE (KT4L.acc (KT4L.LE.cst 0 0) %s.F r))) (fun r => KT4B.toCE (KT4L.acc (KT4L.LE.cst 0 0) MACW1K.K.j%d.F r)) (by decide +kernel)\n\n' % (a, K, a, K, a)
        s += 'theorem KX%d : ∀ c < %d, KT4B.toCE (KT4X.kill %s c) = %s.kill c :=\n  NPTL1.CEQ.rows_eq_of_all %d (fun c => KT4B.toCE (KT4X.kill %s c)) (fun c => %s.kill c) (by decide +kernel)\n\n' % (a, n, K, Kd, n, K, Kd)
    W(out, 'MACW1K.CE', s + 'end MACW1K.CE\n\n#print axioms MACW1K.CE.E7\n#print axioms MACW1K.CE.KX7\n#print axioms MACW1K.CE.rows7\n')
    mods.append('H MACW1K.CE')
    open(out + '/KIT_MODULES.txt', 'w').write('\n'.join(mods) + '\n')
    print('KIT', len(mods), 'modules')

def fold(e):
    if e[0] in ('cst', 'var'):
        return e
    x = [fold(t) for t in e[1:]]
    one = lambda t: t[0] == 'cst' and int(t[1]) == SC and (int(t[2]) == 0)
    zero = lambda t: t[0] == 'cst' and int(t[1]) == 0 and (int(t[2]) == 0)
    if e[0] == 'add':
        return x[1] if zero(x[0]) else x[0] if zero(x[1]) else ['add'] + x
    if e[0] == 'sub':
        return x[0] if zero(x[1]) else ['sub'] + x
    if e[0] == 'mul':
        return x[1] if one(x[0]) else x[0] if one(x[1]) else ['mul', x[1], x[0]] if x[1][0] == 'cst' else ['mul'] + x
    return [e[0]] + x

def exact_kill(DC, tree):
    dev, c = WC.killval(DC, WC.KO.tup(tree), WC.envX4W)
    return dev / c if c > 0 else 99.0

def choose(root, box):
    g = P9.setup(*box)
    pl = pickle.load(open(root + '/plan.pkl', 'rb'))
    assert pl['plan']['ok'], pl['plan']['left']
    S = specs()
    out = []
    for c, a, d in sorted(pl['entries'], key=lambda e: (e[1], 'pair' in e[2], e[0])):
        names, ks = (S[a][4], S[a][5])
        lab = '%s_%d' % c
        if 'pair' in d:
            m = pl['pairs'][d['pair']]['R']['mem'][d['s']]
            q = m['kill']
            kc = names.index(q)
            tag = lambda T: ('leaf', T[1], T[2], q) if T[0] == 'leaf' else ('cut', T[1], T[2], tag(T[3]), tag(T[4]))
            kl = ('whole', kc) if m['parts'] == 1 else ('parts', tag(m['tree']), names, m['parts'])
            out.append((a, lab, None, None, m['DC'], m['P'], m['h'], m['U'], m['rect'], kl, (d['pair'], d['s'])))
            continue
        f = d.get('file') or '%s/wbc/cert/%s_%d_%s.json' % (root, KEYS9[a], c[1], 'W0' if d['result'] == 'whole_8585' else 'W1')
        C = json.load(open(f))
        DC, P, h, U = PR.cert_record(C)
        q = d.get('kill_name') or ''
        if d['kill'] == 'whole':
            kc = names.index(q)
            r = exact_kill(DC, ks[kc])
            assert r < 0.998, ('exact exclusion', c, q, r)
            kl = ('whole', kc)
        else:
            K = SF.Kills(dict(zip(names, ks)))
            ra = SA.tree_any(DC, K)
            assert ra, ('parts', c)
            kl = ('parts', ra[0], names, ra[1])
        out.append((a, lab, f, C, DC, P, h, U, PR.rects(DC), kl, None))
    return (g, out, pl['pairs'])

def split_text(DC, T, names):
    L = []

    def go(T):
        if T[0] == 'leaf':
            L.append('noncomputable def p%d : KT4L.Rec := %s\n' % (len(L), SK.rec_text(SK.part(DC, T[1], T[2]))))
            return '(.leaf %d p%d)' % (names.index(T[3]), len(L) - 1)
        x, y = (go(T[3]), go(T[4]))
        return '(.cut %d (nat_lit %d) %s %s)' % (T[1], T[2] + SK.OW, x, y)
    t = go(T)
    return ''.join(L) + 'noncomputable def tr : KT4S.PT := %s\n' % t

def mode_root(out, root, name, box, rmin, per=10):
    w0, w1, q0, q1, t0, t1 = box
    g, cl, prs = choose(root, box)
    K = len(cl)
    assert K >= 120, K
    M = 'MACWR.' + name
    mods = []
    lo = [q0 ** 6 * w0 ** 6, 1 / q1 ** 6, t0 ** 3]
    hi = [q1 ** 6 * w1 ** 6, 1 / q0 ** 6, t1 ** 3]
    pc, h = ([], [])
    for t in range(3):
        a_, b_ = (lo[t].numerator * SC // lo[t].denominator, (hi[t].numerator * SC + hi[t].denominator - 1) // hi[t].denominator)
        pc.append((a_ + b_) // 2)
        h.append((b_ - a_ + 1) // 2 + 4)
    recs = [{'key': KEYS9[c[0]], 'idx': c[1], 'D': c[4], 'Q': [], 'rect': c[8]} for c in cl]
    E5.FAMB = {'PNf', 'PNf_B2QR', 'PNf_B2U'}
    E5.sh_tree = lambda e, Q: e
    E5.posT4 = lambda DC, e: (lambda dc: (dc[1] > 0 and dc[0] < 0.998 * dc[1], 0))(WC.killval(DC, e, WC.envX4W))
    W0 = complex(recs[0]['D']['cR'][0], recs[0]['D']['cI'][0]) / SC
    D4U, CS4, ELL4, aU, info = E5.u4_record(lo, hi, pc, h, W0, recs, [B5[c[0]] for c in cl], rmin)
    PH = [E5.ePhG(E5.e4W(b), E5.e4CW(b, D4U, CS4), aU) for b in range(5)]
    W(out, M + '.P', 'import KT4L.Defs\n\n' + HD + '\nnamespace %s.P\nopen KT4L\n\n' % M + ''.join(('/-- phase expression of the root for the base kind %d -/\nnoncomputable def ph%d : LE := %s\n\n' % (b, b, LR.le(WC.KO.tup(PH[b]))) for b in range(5))) + 'end %s.P\n' % M)
    mods.append('L %s.P' % M)
    groups = []
    for a in USED:
        x = [i for i, c in enumerate(cl) if c[0] == a and c[10] is None]
        groups += [(a, x[s:s + per]) for s in range(0, len(x), per)]
    where = {}
    ng = len(groups)
    for k, p in enumerate(prs):
        n = ng + k
        a = p['a']
        ix = sorted([i for i, c in enumerate(cl) if c[10] and c[10][0] == k], key=lambda i: -cl[i][10][1])
        assert len(ix) == 2, ix
        q = '%s.L%d' % (M, n)
        ch = 'MACW1P.Pa%d' % a
        C = p['C']
        key = 'MACW1K.K.k%d' % a
        ph = '%s.P.ph%d' % (M, B5[a])
        s = ['import PKL.CertF', 'import PKL.RecL', 'import KT4S.SplitL', 'import NPNP.TwoL', 'import %s' % ch, 'import %sJ' % ch, 'import MACW1K.K', 'import %s.P' % M, '', HD, '/-! # %s (maw_emit_v2): pair certificate of %s and %s in kind %d = %s -/' % (q, cl[ix[0]][1], cl[ix[1]][1], a, KEYS9[a]), '', 'namespace %s' % q, 'open MixTM5 MixTMKitsW192', '']
        s += PE.cert_lean(C, k, M, ch) + PK.light_two(k, q, C, p['R'])
        for i in ix:
            _, lab, _, _, DC, P, hh, U, rect, kl, (_, sg) = cl[i]
            x = 'P' if sg > 0 else 'M'
            s += ['namespace R%d' % i, 'noncomputable def r : KT4L.Rec := ⟨nat_lit 0x%x, nat_lit 0x%x, [%s], []⟩' % (P, hh, ',\n  '.join(('nat_lit 0x%x' % u for u in U))), 'noncomputable def b : Nat := nat_lit 0x%x' % LR.pack_rect(rect), 'theorem cv : PKL.convOK K%d %d %d C%d.pcs (List.replicate 7 []) Q%d.st%s Q%d.rd%s r = true := by decide +kernel' % (C['LR'], C['DC'], C['wd'], k, k, x, k, x)]
            if kl[0] == 'whole':
                s.append('theorem ts : PKL.tstA %s r [KT4X.kill %s %d, %s] b = true := by decide +kernel' % (key, key, kl[1], ph))
            else:
                s += [split_text(DC, kl[1], kl[2]), 'theorem ts : PKL.tstA %s r [%s] b = true := by decide +kernel' % (key, ph), 'theorem pt : KT4S.posS (KT4X.kill %s) r tr = true := by decide +kernel' % key]
            s += ['end R%d' % i, '']
            where[i] = n
        W(out, q, '\n'.join(s + ['end %s' % q]) + '\n')
        mods.append('L ' + q)
    for n, (a, ix) in enumerate(groups):
        q = '%s.L%d' % (M, n)
        ch = 'MACW1K.Ch%d' % a
        s = ['import PKL.CertF', 'import PKL.RecL', 'import KT4S.SplitL', 'import %s' % ch, 'import %sJ' % ch, 'import MACW1K.K', 'import %s.P' % M, '', HD, '/-! # %s (maw_emit_v1): kind %d = %s, certificates and light records -/' % (q, a, KEYS9[a]), '', 'namespace %s' % q, 'open MixTM5 MixTMKitsW192', '']
        for i in ix:
            _, idx, f, C, DC, P, hh, U, rect, kl, _ = cl[i]
            k = 'MACW1K.K.k%d' % a
            ph = '%s.P.ph%d' % (M, B5[a])
            s += ['/-! class %s in kind %s -/' % (idx, KEYS9[a])] + PE.cert_lean(C, i, M, ch)
            s += ['namespace R%d' % i, 'noncomputable def r : KT4L.Rec := ⟨nat_lit 0x%x, nat_lit 0x%x, [%s], []⟩' % (P, hh, ',\n  '.join(('nat_lit 0x%x' % u for u in U))), 'noncomputable def b : Nat := nat_lit 0x%x' % LR.pack_rect(rect), 'theorem cv : PKL.convOK K%d %d %d C%d.pcs C%d.parSt C%d.cenSt C%d.rinN r = true := by decide +kernel' % (C['LR'], C['DC'], C['wd'], i, i, i, i)]
            if kl[0] == 'whole':
                s.append('theorem ts : PKL.tstA %s r [KT4X.kill %s %d, %s] b = true := by decide +kernel' % (k, k, kl[1], ph))
            else:
                s += [split_text(DC, kl[1], kl[2]), 'theorem ts : PKL.tstA %s r [%s] b = true := by decide +kernel' % (k, ph), 'theorem pt : KT4S.posS (KT4X.kill %s) r tr = true := by decide +kernel' % k]
            s += ['end R%d' % i, '']
            where[i] = n
        W(out, q, '\n'.join(s + ['end %s' % q]) + '\n')
        mods.append('L ' + q)
    ql = EM.qlean
    b6 = tuple((ql(x) for x in box))
    il, il2, il3 = (EM.ilist, EM.ilist2, EM.ilist3)
    L = ['import MACW1.PairRV1', 'import NPTL1.CEEqV1', 'import HKD.P43.Row', 'import NPTL1.CertO43EV1', 'import O3P1.TM4.U4ProvV1', 'import %s.P' % M, '', HD, '/-! # %s.UD (maw_emit_v1): order-4 u-tube, radius %.4g , of the root w [%s, %s], q [%s, %s], t [%s, %s] -/' % ((M, info['R']) + tuple(box)), '', 'namespace %s' % M, '', 'open HA1.GK L8B.F1.Iv', '', 'def csL : List NPAMMF1.CU4.Mono := [%s]' % ', '.join(('⟨%d, %d, %d, %d, %d⟩' % m for m in CS4)), 'def cs : List NPAMMF1.CU4.Mono := csL', '', 'theorem hcs : NPAMMF1.CU4.csOK cs = true := by decide', '', 'def u4pcL : List Int := %s' % il(D4U['pc']), 'def u4hL : List Int := %s' % il(D4U['h']), 'def u4VL : List (List Int) := %s' % il2(D4U['V']), 'def u4YL : List (List Int) := %s' % il2(D4U['Y']), 'def u4Y1L : List (List (List Int)) := %s' % il3(D4U['Y1']), '', 'def D4 : HA1.GK.TM2.KDataT :=', '  { k := 3, n := 1, F := fun _ => CHTail.GK.csubst (NPAMMF1.CU4.shU cs) NPAMM1.FNR.FUQ,', '    pc := fun t => u4pcL.getD t 0, h := fun t => u4hL.getD t 0,', '    cR := fun j => (%s : List Int).getD j 0, cI := fun j => (%s : List Int).getD j 0,' % (il(D4U['cR']), il(D4U['cI'])), '    V := fun a t => (u4VL.getD a []).getD t 0,', '    rR := fun j => (%s : List Int).getD j 0, rI := fun j => (%s : List Int).getD j 0,' % (il(D4U['rR']), il(D4U['rI'])), '    Y := fun a c => (u4YL.getD a []).getD c 0,', '    Y1 := fun t a c => ((u4Y1L.getD t []).getD a []).getD c 0 }', '', 'def ellL : List Int := %s' % il(ELL4), 'def ell : Nat → Int := fun a => ellL.getD a 0', '', 'theorem hok : HKD.P43C.ellOK4PPE D4 ell = true := by decide +kernel', '', 'theorem hUq : ∀ q : Nat → ℝ, HA1.GK.qOK D4.k D4.h q → ∀ w1 w2 : ℂ,', '    D4.toKDataA.inX q 0 (w1 - NPAMMF1.CU4.PcVal D4.pc cs q) → D4.toKDataA.inX q 0 (w2 - NPAMMF1.CU4.PcVal D4.pc cs q) →', '    NPAMM1.FNR.FUQ.eval (D4.toKDataA.envR q (fun _ => w1)) = 0 →', '    NPAMM1.FNR.FUQ.eval (D4.toKDataA.envR q (fun _ => w2)) = 0 → w1 = w2 :=', '  O3P1.TM4.U4.uuniq_of_ellOK4PPE D4 ell hok rfl NPAMM1.FNR.FUQ (NPAMMF1.CU4.PcVal D4.pc cs)', '    (NPAMMF1.CU4.hsub_U4 D4 cs NPAMM1.FNR.FUQ rfl rfl rfl)', '', 'def aU : Int := %d' % aU, '', '/-- the u-tube with its facts -/', 'def ud : MACW1.GL.UT %s %s %s %s %s %s where' % b6, '  hB := by decide +kernel', '  hw0 := by norm_num', '  D4 := D4', '  cs := cs', '  hcs := hcs', '  hk4 := rfl', '  hn4 := rfl', '  hUq := hUq', '  hqUc := by decide +kernel', '  aU := aU', '  haU := by decide', '  hrR := by decide +kernel', '  hrI := by decide +kernel', '  hR0 := by decide +kernel', '  hI0 := by decide +kernel', '']
    L += ['theorem PH%d : KT4B.toCE %s.P.ph%d = ud.ph %d := NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)' % (b, M, b, b) for b in range(5)] + ['', 'end %s' % M, '']
    W(out, M + '.UD', '\n'.join(L).replace('\ndef ', '\nnoncomputable def '))
    mods.append('H %s.UD' % M)
    for k, p in enumerate(prs):
        n = ng + k
        a = p['a']
        C = p['C']
        q, hq, ch = ('%s.L%d' % (M, n), '%s.H%d' % (M, n), 'MACW1P.Pa%d' % a)
        key, Kd, b = ('MACW1K.K.k%d' % a, kd(a), B5[a])
        ix = sorted([i for i, c in enumerate(cl) if c[10] and c[10][0] == k], key=lambda i: -cl[i][10][1])
        L = ['import NPNP.Pair12V1', 'import NPNP.KitsV1', 'import PKL.CertFS', 'import MixTMKitLok192V1', 'import MACW1K.CE', 'import MACW1P.CP', 'import %sH' % ch, 'import %sJ_ok' % ch, 'import %s.UD' % M, 'import %s' % q, '', 'set_option autoImplicit false', 'set_option linter.all false', 'set_option maxRecDepth 1000000', '', 'namespace %s' % hq, 'open MixTM5 MixTMS MixTMKitsW192 MixHoTM.Sem MixHoTM.KG MixHoTM.Chk', ''] + PK.heavy_tube(k, ch, q, C) + PK.heavy_ex(k, C, key, 'MACW1P.CP%d' % a, q, '%s.R%d' % (q, ix[0]), '%s.R%d' % (q, ix[1]))
        for i in ix:
            kl, sg = (cl[i][9], cl[i][10][1])
            r = '%s.R%d' % (q, i)
            es = '[KT4X.kill %s %d, %s.P.ph%d]' % (key, kl[1], M, b) if kl[0] == 'whole' else '[%s.P.ph%d]' % (M, b)
            mem = '(List.Mem.tail _ (List.Mem.head _))' if kl[0] == 'whole' else '(List.Mem.head _)'
            L += ['namespace R%d' % i, 'noncomputable def D : O3P1.TM4.KDataTC := KT4B.toD %s %s.r' % (key, r), 'theorem tst : PKL.Tst %s %s.r %s %s.b := PKL.tstA_facts %s.ts' % (key, r, es, r, r), 'theorem ex : PKL.EncS %s %s.r := exs%d.%d' % (key, r, k, 1 if sg > 0 else 2)]
            if kl[0] == 'whole':
                L.append('theorem ga : MACW1.RK.RecGA %s D.pc D.h D := MACW1.GL.recGA_of_tst MACW1K.CE.E%d (List.Mem.head _) (MACW1K.CE.KX%d %d (by decide)) ex tst' % (Kd, a, a, kl[1]))
            else:
                L.append('theorem ga : MACW1.RK.RecGA %s D.pc D.h D := MACW1.GL.recGA_of_parts MACW1K.CE.E%d ex tst %s.pt (fun c hc => MACW1K.CE.KX%d c ((by decide : ∀ c ∈ KT4S.labs %s.tr, c < %d) c hc))' % (Kd, a, r, a, r, len(kl[2])))
            L += ['noncomputable def e : MACW1.GL.Ent %s.ud := MACW1.GL.Ent.ofGA %s.ud ⟨%d, by decide⟩ %s rfl rfl rfl rfl ga' % (M, M, a, Kd), '  (by show KT4Y.PosP D (%s.ud.ph %d); rw [← %s.PH%d]; exact tst.pos _ %s) (KT4Y.rcZ %s.b) (PKL.rect_X MACW1K.CE.E%d tst) (by decide +kernel)' % (M, b, M, b, mem, r, a), 'end R%d' % i, '']
        W(out, hq, '\n'.join(L + ['end %s' % hq]) + '\n')
        mods.append('H ' + hq)
    for n, (a, ix) in enumerate(groups):
        q, hq, ch = ('%s.L%d' % (M, n), '%s.H%d' % (M, n), 'MACW1K.Ch%d' % a)
        k, Kd, b = ('MACW1K.K.k%d' % a, kd(a), B5[a])
        L = ['import PKL.CertFS', 'import MixTMKitLok192V1', 'import MACW1K.CE', 'import %sH' % ch, 'import %sJ_ok' % ch, 'import %s.UD' % M, 'import %s' % q, '', 'set_option autoImplicit false', 'set_option linter.all false', 'set_option maxRecDepth 1000000', '', 'namespace %s' % hq, 'open MixTM5 MixTMS MixTMKitsW192 MixHoTM.Sem MixHoTM.KG MixHoTM.Chk', '']
        for i in ix:
            _, idx, f, C, DC, P, hh, U, rect, kl, _ = cl[i]
            r = '%s.R%d' % (q, i)
            L += ['/-! class %s in kind %s -/' % (idx, KEYS9[a])] + PE.heavy_lean(C, i, q, ch)
            es = '[KT4X.kill %s %d, %s.P.ph%d]' % (k, kl[1], M, b) if kl[0] == 'whole' else '[%s.P.ph%d]' % (M, b)
            mem = '(List.Mem.tail _ (List.Mem.head _))' if kl[0] == 'whole' else '(List.Mem.head _)'
            L += ['namespace R%d' % i, 'noncomputable def D : O3P1.TM4.KDataTC := KT4B.toD %s %s.r' % (k, r), 'theorem tst : PKL.Tst %s %s.r %s %s.b := PKL.tstA_facts %s.ts' % (k, r, es, r, r), 'theorem ex : PKL.EncS %s %s.r := MACW1.FD.encS_fold MACW1K.CE.FD%d (PKL.exS_of_cert MACW1K.K.j%d %s.r K%d_lok MACW1K.CE.rows%d htube%d %s.cv)' % (k, r, a, a, r, C['LR'], a, i, r)]
            if kl[0] == 'whole':
                L.append('theorem ga : MACW1.RK.RecGA %s D.pc D.h D := MACW1.GL.recGA_of_tst MACW1K.CE.E%d (List.Mem.head _) (MACW1K.CE.KX%d %d (by decide)) ex tst' % (Kd, a, a, kl[1]))
            else:
                L.append('theorem ga : MACW1.RK.RecGA %s D.pc D.h D := MACW1.GL.recGA_of_parts MACW1K.CE.E%d ex tst %s.pt (fun c hc => MACW1K.CE.KX%d c ((by decide : ∀ c ∈ KT4S.labs %s.tr, c < %d) c hc))' % (Kd, a, r, a, r, len(kl[2])))
            L += ['noncomputable def e : MACW1.GL.Ent %s.ud := MACW1.GL.Ent.ofGA %s.ud ⟨%d, by decide⟩ %s rfl rfl rfl rfl ga' % (M, M, a, Kd), '  (by show KT4Y.PosP D (%s.ud.ph %d); rw [← %s.PH%d]; exact tst.pos _ %s) (KT4Y.rcZ %s.b) (PKL.rect_X MACW1K.CE.E%d tst) (by decide +kernel)' % (M, b, M, b, mem, r, a), 'end R%d' % i, '']
        W(out, hq, '\n'.join(L + ['end %s' % hq]) + '\n')
        mods.append('H ' + hq)
    e = lambda i: '%s.H%d.R%d.e' % (M, where[i], i)
    c4 = (E5._TC, E5._TC2)
    L = ['\n'.join(('import %s.H%d' % (M, n) for n in range(ng + len(prs)))), '', HD, '/-! # %s.Piece (maw_emit_v1, maCross2): near piece of MM on the whole root w [%s, %s], q [%s, %s], t [%s, %s]; 120 classes from whole-root certificates -/' % ((M,) + tuple(box)), '', 'namespace %s' % M, '', 'open HA1.GK L8B.F1.Iv HA1.GK.TM2 HRA1.RA NPAL1.RAG NPAMM1.FNR NPAMH1.BNR NPAMH1.BNRU NPAMH1.PBL NPAMH1.PBLU', '', 'noncomputable section', '', 'def LNL : List Int := %s' % il(c4[0][0]), 'def LDL : List Int := %s' % il(c4[0][1]), 'def LN2L : List Int := %s' % il(c4[1][0]), 'def LD2L : List Int := %s' % il(c4[1][1]), '', 'def pc : MACW1.GL.PC %s %s %s %s %s %s where' % b6, '  L := fun k => LNL.getD k 0', '  D := fun k => LDL.getD k 0', '  hD := by decide +kernel', '  hBt := by decide +kernel', '  ln56 := %d' % g['ln56'], '  ld56 := %d' % g['ld56'], '  hld56 := by decide', '  hB56 := by decide +kernel', '  L2 := fun k => LN2L.getD k 0', '  D2 := fun k => LD2L.getD k 0', '  hD2 := by decide +kernel', '  hBt2 := by decide +kernel', '  kap := %d' % g['KAP'], '  hkap := by decide +kernel', '  hn1 := %d' % g['hn1'], '  hd1 := %d' % g['hd1'], '  hn0 := %d' % g['hn0'], '  hd0 := %d' % g['hd0'], '  hhd1 := by decide', '  hhn1 := by decide', '  hBp1 := by decide +kernel', '  hhd0 := by decide', '  hhn0 := by decide', '  hBp0 := by decide +kernel', '', 'def EL : List (MACW1.GL.Ent ud) := [%s]' % ', '.join((e(i) for i in range(K))), 'def ent : Fin %d → MACW1.GL.Ent ud := fun i => EL.getD i.val %s' % (K, e(0)), '', 'def check (i j : Nat) : Bool := MACW1.PR.chk2 pc (EL.getD i %s).tg (EL.getD j %s).tg (EL.getD i %s).R (EL.getD j %s).R' % ((e(0),) * 4), '', 'theorem pairsOK : pairsB %d check = true := by decide +kernel' % K, '', '/-- **the near piece of the root** -/', 'def piece : RGK1.D3G.PieceC (CHTail.LC.LeadCoreS 1) :=', '  MACW1.PR.pieceE2 ud pc %d ent (fun i j h => pairs_of_pairsB %d check pairsOK i j h) (by norm_num)' % (K, K), '', 'end', '', 'end %s' % M, '', '#print axioms %s.piece' % M, '']
    W(out, M + '.Piece', '\n'.join(L))
    mods.append('H %s.Piece' % M)
    open(os.path.join(out, 'MACWR', name, 'MODULES.txt'), 'w').write('\n'.join(mods) + '\n')
    print('ROOT', name, 'classes', K, 'kinds', {KEYS9[a]: sum((1 for c in cl if c[0] == a)) for a in USED}, 'parts', [(KEYS9[c[0]], c[1], c[9][3]) for c in cl if c[9][0] == 'parts'], 'pairs', [(p['a'], p['C']['DC'], p['C']['LR']) for p in prs], 'u radius', info['R'], 'spread', round(info['spread'], 5), 'modules', len(mods))
if __name__ == '__main__':
    if sys.argv[1] == 'kit':
        mode_kit(sys.argv[2], sys.argv[3:])
    else:
        mode_root(sys.argv[2], sys.argv[3], sys.argv[4], [Fr(x) for x in sys.argv[5:11]], float(sys.argv[11]) if len(sys.argv) > 11 else 0.12)
