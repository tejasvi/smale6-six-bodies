import eb_leaf_v1 as E1
import eb_leaf_v2 as E2
lst_ = lambda v: '[%s]' % ', '.join(('%d' % x for x in v))
sym = ''
DEF = {'R': 'S0EREC.EA.RootSymPA', 'E': 'S0EREC.BlkSymP', 'CR': 'S0EREC.EA.ClsSymRP', 'CL': 'S0EREC.EA.ClsSymLP', 'KR': 'S0EREC.EA.KillSymRP', 'KL': 'S0EREC.EA.KillSymLP'}
T = {k: {} for k in DEF}

def S(k, pat):
    return '%s.%s%d' % (sym, k, T[k][pat])

def cls_def(nm, c, k):
    t = k['test']
    assert c['ok'] and k['kill'] and (t[0] in (3, 4)), (nm, k['kill'], t)
    s = 0 if k['seed'] is None else E2.enc_list([E2.enc_compD(E2.slots(k['seed']['re'])), E2.enc_compD(E2.slots(k['seed']['im']))])
    return 'noncomputable def %s : EBCls := decCl %s ⟨%d, %d, %d, %d⟩ %s' % ((nm, E2.nat(E2.tube_nat(c))) + tuple(t) + (E2.nat(s),))

def leaf(o, lab, rec, kill):
    assert rec['kind'] == 'n3_E_chartA_tube' and rec['layout']['SC'] == 60 and (rec['layout']['s'] == 184) and (rec['layout']['d'] == 6) and rec['root_tube']['ok'] and rec['E_block']['ok']
    b, ks = (rec['box'], {c['key']: c for c in kill['classes']})
    R = sorted((c for c in rec['classes'] if c['chart'] == 'A_reg'), key=lambda c: c['c'])
    Q = sorted((c for c in rec['classes'] if c['chart'] == 'A_light'), key=lambda c: c['c'])
    assert len(R) == 2 and len(Q) == 3 and (len(rec['classes']) == 5)
    ba = [E1.z60(v) for v in (b['ec'][0], b['ec'][1], b['er'], b['mc'][0], b['mc'][1], b['mr'], b['Ac'], b['rA'])]
    rt, bl = (rec['root_tube'], rec['E_block'])
    rc, rr, bc, br = (tuple(rt['cexp']), tuple(rt['rexp']), tuple(bl['cexp']), tuple(bl['rexp']))
    N = [('a%d' % i, c, 'A_reg', 'R') for i, c in enumerate(R)] + [('l%d' % i, c, 'A_light', 'L') for i, c in enumerate(Q)]
    o += ['namespace %s' % lab, '', 'def ba : List Int := %s' % lst_(ba), 'noncomputable def r : EBTube := decT 8 %s' % E2.nat(E2.tube_nat(rt)), 'noncomputable def e : EBTube := decT 6 %s' % E2.nat(E2.tube_nat(bl)), 'def ec : List (Int × Int) := [%s]' % ', '.join(('(%d, %d)' % (c['re'][0], c['im'][0]) for c in bl['cen']))]
    o += [cls_def(nm, c, ks['%s_c%d' % (ch, c['c'])]) for nm, c, ch, _ in N]
    o += ['noncomputable def csR : List EBCls := [a0, a1]', 'noncomputable def csL : List EBCls := [l0, l1, l2]', 'def wsR : List Nat := %s' % lst_(E1.witnesses(R)), 'def wsL : List Nat := %s' % lst_(E1.witnesses(Q)), '']
    o += ['theorem hr : rootFA ba r = true := by decide +kernel', 'theorem he : (blkF e ec && ebContainOK r e ec) = true := by decide +kernel']
    o += ['theorem h%s : clsF%s ba r %s = true := by decide +kernel' % (nm, X, nm) for nm, _, _, X in N]
    o += ['theorem hd : sepA ba [a0, a1] [l0, l1, l2] wsR wsL = true := by decide +kernel', 'theorem ok : eaRecDOK ba r e ec csR csL wsR wsL = true := recA_of_parts hr he ha0 ha1 hl0 hl1 hl2 hd']
    o += ['theorem xr : r.cexp = %s ∧ r.rexp = %s := by decide +kernel' % (lst_(rc), lst_(rr)), 'theorem xe : e.cexp = %s ∧ e.rexp = %s := by decide +kernel' % (lst_(bc), lst_(br))]
    o += ['theorem x%s : %s.t.cexp = %s ∧ %s.t.rexp = %s := by decide +kernel' % (nm, nm, lst_(c['cexp']), nm, lst_(c['rexp'])) for nm, c, _, _ in N]
    o += ['theorem symR : RootSymA r := rootSymA_of %s xr.1 xr.2' % S('R', (rc, rr)), 'theorem symE : BlkSym e := blkSym_of %s xe.1 xe.2' % S('E', (bc, br))]
    for X, cs in (('R', 'csR'), ('L', 'csL')):
        M = [x for x in N if x[3] == X]
        pat = ' | '.join(('rfl' for _ in M))
        for th, dd, f in (('symC', 'ClsSym', lambda nm, c: 'clsSym%s_of %s xr.1 x%s.1 x%s.2' % (X, S('C' + X, (rc, tuple(c['cexp']), tuple(c['rexp']))), nm, nm)), ('symK', 'KillSym', lambda nm, c: 'killSym%s_of %s xr.1 x%s.1' % (X, S('K' + X, (rc, tuple(c['cexp']))), nm))):
            o += ['theorem %s%s : ∀ c ∈ %s, %s%s r c := by' % (th, X, cs, dd, X), '  intro c hc', '  simp only [%s, List.mem_cons, List.not_mem_nil, or_false] at hc' % cs, '  rcases hc with %s' % pat]
            o += ['  · exact %s' % f(nm, c) for nm, c, _, _ in M]
    o += ['', 'end %s' % lab, '']
