import os as os_
ROOT_ = os_.path.abspath(__file__)
for _ in range(3):
    ROOT_ = os_.path.dirname(ROOT_)
import sys, os, json, pickle
from fractions import Fraction as Fr
H = ROOT_ + '/program/cells/'
sys.path.insert(0, H)
import maw_emit_v3 as M
P9, PR, PE, LR, WC, PK, B5, KEYS9, SC, HD, W, kd = (M.P9, M.PR, M.PE, M.LR, M.WC, M.PK, M.B5, M.KEYS9, M.SC, M.HD, M.W, M.kd)
E5, EM = (M.E5, M.EM)

def entry(c, a, d, pairs, S, SA=M.SA, SF=M.SF):
    names, ks = (S[a][4], S[a][5])
    r = dict(c=c, lab='%s_%d' % c, a=a)
    if 'pair' in d:
        m = pairs[d['pair']]['R']['mem'][d['s']]
        q = m['kill']
        tag = lambda T: ('leaf', T[1], T[2], q) if T[0] == 'leaf' else ('cut', T[1], T[2], tag(T[3]), tag(T[4]))
        r.update(DC=m['DC'], P=m['P'], h=m['h'], U=m['U'], rect=m['rect'], kl=('whole', names.index(q)) if m['parts'] == 1 else ('parts', tag(m['tree']), names, m['parts']), pair=d['pair'], s=d['s'])
        return r
    C = json.load(open(d['file']))
    DC, P, h, U = PR.cert_record(C)
    q = d.get('kill_name') or ''
    if d['kill'] == 'whole':
        kc = names.index(q)
        x = M.exact_kill(DC, ks[kc])
        assert x < 0.998, ('exact exclusion', c, q, x)
        kl = ('whole', kc)
    else:
        ra = SA.tree_any(DC, SF.Kills(dict(zip(names, ks))))
        assert ra, ('parts', c)
        kl = ('parts', ra[0], names, ra[1])
    r.update(DC=DC, P=P, h=h, U=U, rect=PR.rects(DC), kl=kl, C=C)
    return r

def rec_lines(e, i, key, ph, cv):
    s = ['namespace R%d' % i, 'noncomputable def r : KT4L.Rec := ⟨nat_lit 0x%x, nat_lit 0x%x, [%s], []⟩' % (e['P'], e['h'], ',\n  '.join(('nat_lit 0x%x' % u for u in e['U']))), 'noncomputable def b : Nat := nat_lit 0x%x' % LR.pack_rect(e['rect']), cv]
    if e['kl'][0] == 'whole':
        s.append('theorem ts : PKL.tstA %s r [KT4X.kill %s %d, %s] b = true := by decide +kernel' % (key, key, e['kl'][1], ph))
    else:
        s += [M.split_text(e['DC'], e['kl'][1], e['kl'][2]), 'theorem ts : PKL.tstA %s r [%s] b = true := by decide +kernel' % (key, ph), 'theorem pt : KT4S.posS (KT4X.kill %s) r tr = true := by decide +kernel' % key]
    return s + ['end R%d' % i, '']

def light_single(out, q, MN, a, es):
    ch, key, ph = ('MACW1K.Ch%d' % a, 'MACW1K.K.k%d' % a, '%s.P.ph%d' % (MN, B5[a]))
    s = ['import PKL.CertF', 'import PKL.RecL', 'import KT4S.SplitL', 'import %s' % ch, 'import %sJ' % ch, 'import MACW1K.K', 'import %s.P' % MN, '', HD, '/-! # %s (maw_emit_v4): kind %d = %s, certificates and light records -/' % (q, a, KEYS9[a]), '', 'namespace %s' % q, 'open MixTM5 MixTMKitsW192', '']
    for i, e in enumerate(es):
        C = e['C']
        s += ['/-! class %s in kind %s -/' % (e['lab'], KEYS9[a])] + PE.cert_lean(C, i, MN, ch) + rec_lines(e, i, key, ph, 'theorem cv : PKL.convOK K%d %d %d C%d.pcs C%d.parSt C%d.cenSt C%d.rinN r = true := by decide +kernel' % (C['LR'], C['DC'], C['wd'], i, i, i, i))
    W(out, q, '\n'.join(s + ['end %s' % q]) + '\n')

def light_pair(out, q, MN, p, es):
    a, C = (p['a'], p['C'])
    ch, key, ph = ('MACW1P.Pa%d' % a, 'MACW1K.K.k%d' % a, '%s.P.ph%d' % (MN, B5[a]))
    s = ['import PKL.CertF', 'import PKL.RecL', 'import KT4S.SplitL', 'import NPNP.TwoL', 'import %s' % ch, 'import %sJ' % ch, 'import MACW1K.K', 'import %s.P' % MN, '', HD, '/-! # %s (maw_emit_v4): pair certificate of %s and %s in kind %s -/' % (q, es[0]['lab'], es[1]['lab'], KEYS9[a]), '', 'namespace %s' % q, 'open MixTM5 MixTMKitsW192', ''] + PE.cert_lean(C, 0, MN, ch) + PK.light_two(0, q, C, p['R'])
    for i, e in enumerate(es):
        x = 'P' if e['s'] > 0 else 'M'
        s += rec_lines(e, i, key, ph, 'theorem cv : PKL.convOK K%d %d %d C0.pcs (List.replicate 7 []) Q0.st%s Q0.rd%s r = true := by decide +kernel' % (C['LR'], C['DC'], C['wd'], x, x))
    W(out, q, '\n'.join(s + ['end %s' % q]) + '\n')
OPT = ['', 'set_option autoImplicit false', 'set_option linter.all false', 'set_option maxRecDepth 1000000', '']

def heavy(out, q, g, MN, a, es, p=None):
    key, Kd, b = ('MACW1K.K.k%d' % a, kd(a), B5[a])
    ch = ('MACW1P.Pa%d' if p else 'MACW1K.Ch%d') % a
    L = (['import NPNP.Pair12V1', 'import NPNP.KitsV1', 'import MACW1P.CP'] if p else []) + ['import PKL.CertFS', 'import MixTMKitLok192V1', 'import MACW1K.CE', 'import %sH' % ch, 'import %sJ_ok' % ch, 'import %s.UD' % MN, 'import %s' % q] + OPT + ['namespace %s' % g, 'open MixTM5 MixTMS MixTMKitsW192 MixHoTM.Sem MixHoTM.KG MixHoTM.Chk', '']
    if p:
        L += PK.heavy_tube(0, ch, q, p['C']) + PK.heavy_ex(0, p['C'], key, 'MACW1P.CP%d' % a, q, q + '.R0', q + '.R1')
    for i, e in enumerate(es):
        r, kl = ('%s.R%d' % (q, i), e['kl'])
        one = kl[0] == 'whole'
        esl = '[KT4X.kill %s %d, %s.P.ph%d]' % (key, kl[1], MN, b) if one else '[%s.P.ph%d]' % (MN, b)
        mem = '(List.Mem.tail _ (List.Mem.head _))' if one else '(List.Mem.head _)'
        L += ['/-! class %s in kind %s -/' % (e['lab'], KEYS9[a])] + ([] if p else PE.heavy_lean(e['C'], i, q, ch)) + ['namespace R%d' % i, 'noncomputable def D : O3P1.TM4.KDataTC := KT4B.toD %s %s.r' % (key, r), 'theorem tst : PKL.Tst %s %s.r %s %s.b := PKL.tstA_facts %s.ts' % (key, r, esl, r, r)]
        L.append('theorem ex : PKL.EncS %s %s.r := exs0.%d' % (key, r, 1 if e['s'] > 0 else 2) if p else 'theorem ex : PKL.EncS %s %s.r := MACW1.FD.encS_fold MACW1K.CE.FD%d (PKL.exS_of_cert MACW1K.K.j%d %s.r K%d_lok MACW1K.CE.rows%d htube%d %s.cv)' % (key, r, a, a, r, e['C']['LR'], a, i, r))
        L.append('theorem ga : MACW1.RK.RecGA %s D.pc D.h D := MACW1.GL.recGA_of_tst MACW1K.CE.E%d (List.Mem.head _) (MACW1K.CE.KX%d %d (by decide)) ex tst' % (Kd, a, a, kl[1]) if one else 'theorem ga : MACW1.RK.RecGA %s D.pc D.h D := MACW1.GL.recGA_of_parts MACW1K.CE.E%d ex tst %s.pt (fun c hc => MACW1K.CE.KX%d c ((by decide : ∀ c ∈ KT4S.labs %s.tr, c < %d) c hc))' % (Kd, a, r, a, r, len(kl[2])))
        L += ['theorem phPos : KT4Y.PosP D (NPAMMF1.UFV.ePhG (NPAMH1.UFN4.eW4K %d) (NPAMH1.UFN4.eCW4K %s.D4.toKDataA %s.cs %d) %s.aU) := by rw [← %s.PH%d]; exact tst.pos _ %s' % (b, MN, MN, b, MN, MN, b, mem), 'theorem rect : HKD.PTC.rectOKC D 7 (KT4Y.rcZ %s.b) = true := PKL.rect_X MACW1K.CE.E%d tst' % (r, a), 'end R%d' % i, '']
    W(out, g, '\n'.join(L + ['end %s' % g]) + '\n')

def mode_sub(out, root, name, box, rmin, per=10):
    d = pickle.load(open(root + '/sub.pkl', 'rb'))
    assert d['sub']['ok'] or os.environ.get('SUB_PARTIAL'), d['sub']['left'][:3]
    S = M.specs()
    MN = 'MACWR.' + name
    mods = []
    ql = EM.qlean
    g0 = P9.setup(*box)
    base = [entry(c, a, e, d['basepairs'], S) for c, a, e in d['base']]
    bx = [dict(box=tuple(b['box']), pairs=b['pairs'], es=[entry(c, a, e, b['pairs'], S) for c, a, e in b['near']]) for b in d['boxes']]
    assert all((len(base) + len(b['es']) == 120 for b in bx)), [len(base) + len(b['es']) for b in bx]
    w0, w1, q0, q1, t0, t1 = box
    lo = [q0 ** 6 * w0 ** 6, 1 / q1 ** 6, t0 ** 3]
    hi = [q1 ** 6 * w1 ** 6, 1 / q0 ** 6, t1 ** 3]
    pc, h = ([], [])
    for t in range(3):
        a_, b_ = (lo[t].numerator * SC // lo[t].denominator, (hi[t].numerator * SC + hi[t].denominator - 1) // hi[t].denominator)
        pc.append((a_ + b_) // 2)
        h.append((b_ - a_ + 1) // 2 + 4)
    al = base + [e for b in bx for e in b['es']]
    recs = [{'key': KEYS9[e['a']], 'idx': e['lab'], 'D': e['DC'], 'Q': [], 'rect': e['rect']} for e in al]
    E5.FAMB = {'PNf', 'PNf_B2QR', 'PNf_B2U'}
    E5.sh_tree = lambda e, Q: e
    E5.posT4 = lambda DC, e: (lambda dc: (dc[1] > 0 and dc[0] < 0.998 * dc[1], 0))(WC.killval(DC, e, WC.envX4W))
    D4U, CS4, ELL4, aU, info = E5.u4_record(lo, hi, pc, h, complex(base[0]['DC']['cR'][0], base[0]['DC']['cI'][0]) / SC, recs, [B5[e['a']] for e in al], rmin)
    PH = [E5.ePhG(E5.e4W(b), E5.e4CW(b, D4U, CS4), aU) for b in range(5)]
    W(out, MN + '.P', 'import KT4L.Defs\n\n' + HD + '\nnamespace %s.P\nopen KT4L\n\n' % MN + ''.join(('/-- phase expression of the root for the base kind %d -/\nnoncomputable def ph%d : LE := %s\n\n' % (b, b, LR.le(WC.KO.tup(PH[b]))) for b in range(5))) + 'end %s.P\n' % MN)
    mods.append('L %s.P' % MN)
    at = {}
    hv = []

    def emit(es, prs, pre, who):
        n = 0
        for a in M.USED:
            x = [e for e in es if e['a'] == a and 'pair' not in e]
            for s in range(0, len(x), per):
                q = '%s.%s%d' % (MN, pre, n)
                light_single(out, q, MN, a, x[s:s + per])
                mods.append('L ' + q)
                hv.append((q, a, x[s:s + per], None))
                n += 1
                at.update({(who, e['c']): (q, i) for i, e in enumerate(x[s:s + per])})
        for k, p in enumerate(prs):
            x = sorted([e for e in es if e.get('pair') == k], key=lambda e: -e['s'])
            if not x:
                continue
            assert len(x) == 2, x
            q = '%s.%s%d' % (MN, pre, n)
            light_pair(out, q, MN, p, x)
            mods.append('L ' + q)
            hv.append((q, p['a'], x, p))
            n += 1
            at.update({(who, e['c']): (q, i) for i, e in enumerate(x)})
    emit(base, d['basepairs'], 'L', None)
    for k, b in enumerate(bx):
        emit(b['es'], b['pairs'], 'N%d_' % k, k)
    il, il2, il3 = (EM.ilist, EM.ilist2, EM.ilist3)
    b6 = tuple((ql(x) for x in box))
    ud = lambda src: ['  D4 := %sD4' % src, '  cs := %scs' % src, '  hcs := %shcs' % src, '  hk4 := rfl', '  hn4 := rfl', '  hUq := %shUq' % src, '  hqUc := by decide +kernel', '  aU := %saU' % src, '  haU := by decide', '  hrR := by decide +kernel', '  hrI := by decide +kernel', '  hR0 := by decide +kernel', '  hI0 := by decide +kernel', '']
    L = ['import MACW1.PairRV1', 'import NPTL1.CEEqV1', 'import HKD.P43.Row', 'import NPTL1.CertO43EV1', 'import O3P1.TM4.U4ProvV1', 'import %s.P' % MN, '', HD, '/-! # %s.UD (maw_emit_v4): order-4 u-tube, radius %.4g , of the root w [%s, %s], q [%s, %s], t [%s, %s] -/' % ((MN, info['R']) + tuple(box)), '', 'namespace %s' % MN, '', 'open HA1.GK L8B.F1.Iv', '', 'def csL : List NPAMMF1.CU4.Mono := [%s]' % ', '.join(('⟨%d, %d, %d, %d, %d⟩' % m for m in CS4)), 'def cs : List NPAMMF1.CU4.Mono := csL', '', 'theorem hcs : NPAMMF1.CU4.csOK cs = true := by decide', '', 'def u4pcL : List Int := %s' % il(D4U['pc']), 'def u4hL : List Int := %s' % il(D4U['h']), 'def u4VL : List (List Int) := %s' % il2(D4U['V']), 'def u4YL : List (List Int) := %s' % il2(D4U['Y']), 'def u4Y1L : List (List (List Int)) := %s' % il3(D4U['Y1']), '', 'def D4 : HA1.GK.TM2.KDataT :=', '  { k := 3, n := 1, F := fun _ => CHTail.GK.csubst (NPAMMF1.CU4.shU cs) NPAMM1.FNR.FUQ,', '    pc := fun t => u4pcL.getD t 0, h := fun t => u4hL.getD t 0,', '    cR := fun j => (%s : List Int).getD j 0, cI := fun j => (%s : List Int).getD j 0,' % (il(D4U['cR']), il(D4U['cI'])), '    V := fun a t => (u4VL.getD a []).getD t 0,', '    rR := fun j => (%s : List Int).getD j 0, rI := fun j => (%s : List Int).getD j 0,' % (il(D4U['rR']), il(D4U['rI'])), '    Y := fun a c => (u4YL.getD a []).getD c 0,', '    Y1 := fun t a c => ((u4Y1L.getD t []).getD a []).getD c 0 }', '', 'def ellL : List Int := %s' % il(ELL4), 'def ell : Nat → Int := fun a => ellL.getD a 0', '', 'theorem hok : HKD.P43C.ellOK4PPE D4 ell = true := by decide +kernel', '', 'theorem hUq : ∀ q : Nat → ℝ, HA1.GK.qOK D4.k D4.h q → ∀ w1 w2 : ℂ,', '    D4.toKDataA.inX q 0 (w1 - NPAMMF1.CU4.PcVal D4.pc cs q) → D4.toKDataA.inX q 0 (w2 - NPAMMF1.CU4.PcVal D4.pc cs q) →', '    NPAMM1.FNR.FUQ.eval (D4.toKDataA.envR q (fun _ => w1)) = 0 →', '    NPAMM1.FNR.FUQ.eval (D4.toKDataA.envR q (fun _ => w2)) = 0 → w1 = w2 :=', '  O3P1.TM4.U4.uuniq_of_ellOK4PPE D4 ell hok rfl NPAMM1.FNR.FUQ (NPAMMF1.CU4.PcVal D4.pc cs)', '    (NPAMMF1.CU4.hsub_U4 D4 cs NPAMM1.FNR.FUQ rfl rfl rfl)', '', 'def aU : Int := %d' % aU, '', '/-- the u-tube with its facts, whole root -/', 'def ud : MACW1.GL.UT %s %s %s %s %s %s where' % b6, '  hB := by decide +kernel', '  hw0 := by norm_num'] + ud('')
    L += ['theorem PH%d : KT4B.toCE %s.P.ph%d = NPAMMF1.UFV.ePhG (NPAMH1.UFN4.eW4K %d) (NPAMH1.UFN4.eCW4K D4.toKDataA cs %d) aU := NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)' % (b, MN, b, b, b) for b in range(5)] + ['', 'end %s' % MN, '']
    W(out, MN + '.UD', '\n'.join(L).replace('\ndef ', '\nnoncomputable def '))
    mods.append('H %s.UD' % MN)
    for q, a, x, p in hv:
        g = '%s.G_%s' % (MN, q.split('.')[-1])
        heavy(out, q, g, MN, a, x, p)
        mods.append('H ' + g)
    for k, b in enumerate(bx):
        SK_ = '%s.S%d' % (MN, k)
        g = P9.setup(*b['box'])
        s6 = tuple((ql(x) for x in b['box']))
        cl = sorted([(e['a'], e['lab'], None if any((e is z for z in base)) else k, e) for e in base + b['es']], key=lambda y: (y[0], y[1]))
        im = sorted({'%s.G_%s' % (MN, at[wh, e['c']][0].split('.')[-1]) for _, _, wh, e in cl})
        L = ['import %s' % m for m in im] + OPT + ['/-! # %s.E (maw_emit_v4): the 120 classes on the box w [%s, %s], q [%s, %s], t [%s, %s] -/' % ((SK_,) + b['box']), '', 'namespace %s' % SK_, '', 'open HA1.GK L8B.F1.Iv', '', '/-- the u-tube of the root on this box -/', 'noncomputable def ud : MACW1.GL.UT %s %s %s %s %s %s where' % s6, '  hB := by decide +kernel', '  hw0 := by norm_num'] + ud(MN + '.')
        for i, (a, lab, wh, e) in enumerate(cl):
            q, j = at[wh, e['c']]
            G = '%s.G_%s.R%d' % (MN, q.split('.')[-1], j)
            L += ['/-- class %s -/' % lab, 'noncomputable def e%d : MACW1.GL.Ent ud := MACW1.GL.Ent.ofGA ud ⟨%d, by decide⟩ %s rfl rfl rfl rfl %s.ga (by show KT4Y.PosP %s.D (ud.ph %d); exact %s.phPos) (KT4Y.rcZ %s.R%d.b) %s.rect (by decide +kernel)' % (i, a, kd(a), G, G, B5[a], G, q, j, G)]
        W(out, SK_ + '.E', '\n'.join(L + ['', 'end %s' % SK_]) + '\n')
        mods.append('H %s.E' % SK_)
        c4 = (E5._TC, E5._TC2)
        K = len(cl)
        L = ['import %s.E' % SK_, '', HD, '/-! # %s.Piece (maw_emit_v4, maCross2): near piece of MM on the box w [%s, %s], q [%s, %s], t [%s, %s] of the root %s -/' % ((SK_,) + b['box'] + (name,)), '', 'namespace %s' % SK_, '', 'open HA1.GK L8B.F1.Iv HA1.GK.TM2 HRA1.RA NPAL1.RAG NPAMM1.FNR NPAMH1.BNR NPAMH1.BNRU NPAMH1.PBL NPAMH1.PBLU', '', 'noncomputable section', '', 'def LNL : List Int := %s' % il(c4[0][0]), 'def LDL : List Int := %s' % il(c4[0][1]), 'def LN2L : List Int := %s' % il(c4[1][0]), 'def LD2L : List Int := %s' % il(c4[1][1]), '', 'def pc : MACW1.GL.PC %s %s %s %s %s %s where' % s6, '  L := fun k => LNL.getD k 0', '  D := fun k => LDL.getD k 0', '  hD := by decide +kernel', '  hBt := by decide +kernel', '  ln56 := %d' % g['ln56'], '  ld56 := %d' % g['ld56'], '  hld56 := by decide', '  hB56 := by decide +kernel', '  L2 := fun k => LN2L.getD k 0', '  D2 := fun k => LD2L.getD k 0', '  hD2 := by decide +kernel', '  hBt2 := by decide +kernel', '  kap := %d' % g['KAP'], '  hkap := by decide +kernel', '  hn1 := %d' % g['hn1'], '  hd1 := %d' % g['hd1'], '  hn0 := %d' % g['hn0'], '  hd0 := %d' % g['hd0'], '  hhd1 := by decide', '  hhn1 := by decide', '  hBp1 := by decide +kernel', '  hhd0 := by decide', '  hhn0 := by decide', '  hBp0 := by decide +kernel', '', 'def EL : List (MACW1.GL.Ent ud) := [%s]' % ', '.join(('e%d' % i for i in range(K))), 'def ent : Fin %d → MACW1.GL.Ent ud := fun i => EL.getD i.val e0' % K, '', 'def check (i j : Nat) : Bool := MACW1.PR.chk2 pc (EL.getD i e0).tg (EL.getD j e0).tg (EL.getD i e0).R (EL.getD j e0).R', '', 'theorem pairsOK : pairsB %d check = true := by decide +kernel' % K, '', '/-- **the near piece on the box** -/', 'def piece : RGK1.D3G.PieceC (CHTail.LC.LeadCoreS 1) :=', '  MACW1.PR.pieceE2 ud pc %d ent (fun i j h => pairs_of_pairsB %d check pairsOK i j h) (by norm_num)' % (K, K), '', 'end', '', 'end %s' % SK_, '', '#print axioms %s.piece' % SK_, '']
        W(out, SK_ + '.Piece', '\n'.join(L))
        mods.append('H %s.Piece' % SK_)
    open(os.path.join(out, 'MACWR', name, 'MODULES.txt'), 'w').write('\n'.join(mods) + '\n')
    json.dump([[str(v) for v in b['box']] for b in bx], open(os.path.join(out, 'MACWR', name, 'BOXES.json'), 'w'))
    print('SUBROOT', name, 'boxes', len(bx), 'base', len(base), 'near', len(bx[0]['es']) if bx else 0, 'u radius', info['R'], 'spread', round(info['spread'], 5), 'modules', len(mods))
if __name__ == '__main__':
    mode_sub(sys.argv[2], sys.argv[3], sys.argv[4], [Fr(x) for x in sys.argv[5:11]], float(sys.argv[11]) if len(sys.argv) > 11 else 0.12)
