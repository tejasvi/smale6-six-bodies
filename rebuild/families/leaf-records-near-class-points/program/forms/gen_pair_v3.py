import gzip, json, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import eb_leaf_v1 as E1
import eb_leaf_v2 as E
UN = ['xi', 't', 'e12', 'e13', 'kap']
CUT = (28, 16384)
PAT = {}
lst = lambda v: '[%s]' % ', '.join(('%d' % x for x in v))

def sym(k, *pat):
    return 'SymPairs.' + PAT['sym']['%s %s' % (k, json.dumps([list(p) for p in pat]))]

def leaf(o, lab, rec, kill):
    assert rec['kind'] == 'n3_E_chartB_pair' and rec['version'] == 2 and (rec['layout'] == dict(n=3, d=6, N=16, SC=60, s=184))
    r, e, p, S = (rec['root_tube'], rec['E_block'], rec['pair'], rec['singles'])
    assert r['ok'] and e['ok'] and p['ok'] and (len(S) == 3) and all((c['ok'] for c in S))
    kp, ks = (kill['pair'], {k['key']: k for k in kill['singles']['classes']})
    assert kp['kill'] == 'T4' and kp['test'][0] == 4 and (kp['test'][1] == 0) and (kp['test'][3] == 0) and (kp['seed'] is None) and kp['eval_ok']
    rc, rr = (r['cexp'], r['rexp'])
    o += ['namespace %s' % lab, '', 'def bx : List Int := %s' % E.E.ints(E.E.box(rec['box'])), 'noncomputable def r : EBTube := decT 8 %s' % E.nat(E.tube_nat(r)), 'noncomputable def e : EBTube := decT 6 %s' % E.nat(E.tube_nat(e)), 'def ec : List (Int × Int) := [%s]' % ', '.join(('(%d, %d)' % (c['re'][0], c['im'][0]) for c in e['cen']))]
    cs = []
    for c in S:
        k = ks['c%d' % c['c']]
        t = k['test']
        assert k['kill'] and t[0] in (3, 4)
        s = 0 if k['seed'] is None else E.enc_list([E.enc_compD(E.slots(k['seed']['re'])), E.enc_compD(E.slots(k['seed']['im']))])
        o.append('noncomputable def c_%d : EBCls := decCl %s ⟨%d, %d, %d, %d⟩ %s' % ((c['c'], E.nat(E.tube_nat(c))) + tuple(t) + (E.nat(s),)))
        cs.append('c_%d' % c['c'])
    wm = {m['c']: UN.index(m['coord']) for m in rec['disj']['member'] if m['ok']}
    lL = kp['test'][2] - (kp['test'][2] >> CUT[0]) - CUT[1]
    assert lL > 0
    pt = dict(rexp=[0] * 10, cexp=[0] * 10, cen=p['cen'], rad=p['rad'], Y=p['Y'])
    o += ['noncomputable def cs : List EBCls := [%s]' % ', '.join(cs), 'def ws : List Nat := %s' % lst(E.E.witnesses(S)), 'noncomputable def d : EPairD := decP .%s %s (%d) (%d, %d) %d %s' % (p['g'], lst(p['rexp']), p['se'], p['c0q'][0], p['c0q'][1], lL, E.nat(E.tube_nat(pt))), 'def wp : List Nat := %s' % lst([wm[c['c']] for c in S]), '']
    L = '[%s]' % ', '.join(cs)
    o += ['theorem hr : rootF bx r = true := by decide +kernel', 'theorem he : (blkF e ec && ebContainOK r e ec) = true := by decide +kernel']
    o += ['theorem h%s : clsF bx r %s = true := by decide +kernel' % (c, c) for c in cs]
    o += ['theorem hd : (%s.all (fun c => D3PTM.EBD.ecOK (ebEC c)) && D3PTM.EBD.disjOKE (%s.map ebEC) ws) = true := by decide +kernel' % (L, L), 'theorem hs : ebPairSide bx r d = true := by decide +kernel', 'theorem ht : pairTubeF (d.cs r).toChartSpec d.p d.Y (ebCPins bx r) = true := by decide +kernel', 'theorem hk : pairKillF (d.kp r) ((ebEKillPairBO d.g).getD 0 0) ((ebEKillPairBO d.g).getD 1 0) d.p (ebCPins bx r) %d = true := by decide +kernel' % lL, 'theorem hsp : spAll d.p cs wp = true := by decide +kernel', 'theorem ok : ebPairRecOK bx r e ec cs ws d wp = true := pairRec_of_parts (rec_of_parts3 hr he %s hd) hs ht rfl hk hsp' % ' '.join(('h' + c for c in cs))]
    o += ['theorem xr : r.cexp = %s ∧ r.rexp = %s := by decide +kernel' % (lst(rc), lst(rr)), 'theorem xe : e.cexp = %s ∧ e.rexp = %s := by decide +kernel' % (lst(e['cexp']), lst(e['rexp']))]
    o += ['theorem x%s : %s.t.cexp = %s ∧ %s.t.rexp = %s := by decide +kernel' % (n, n, lst(c['cexp']), n, lst(c['rexp'])) for n, c in zip(cs, S)]
    o += ['theorem symR : RootSym r := rootSym_of %s xr.1 xr.2' % sym('R', rc, rr), 'theorem symE : BlkSym e := blkSym_of %s xe.1 xe.2' % sym('E', e['cexp'], e['rexp'])]
    hd = ['  intro c hc', '  simp only [cs, List.mem_cons, List.not_mem_nil, or_false] at hc', '  rcases hc with rfl | rfl | rfl']
    o += ['theorem symC : ∀ c ∈ cs, ClsSym r c := by'] + hd + ['  · exact clsSym_of %s xr.1 x%s.1 x%s.2' % (sym('C', rc, c['cexp'], c['rexp']), n, n) for n, c in zip(cs, S)]
    o += ['theorem symK : ∀ c ∈ cs, KillSym r c := by'] + hd + ['  · exact killSym_of %s xr.1 x%s.1' % (sym('K', rc, c['cexp']), n) for n, c in zip(cs, S)]
    Z = ''.join(('1' if x == 0 else '0' for x in list(rc) + [0] * 5 + list(p['rexp'])))
    o += ['theorem symP : PairSymB d.g (d.Z r) := pairSym_of PairSym.%s rfl xr.1 rfl (by decide +kernel)' % PAT['pair']['%s %s' % (p['g'], Z)], '', 'end %s' % lab, '']
THS = ('ok', 'symR', 'symE', 'symC', 'symK', 'symP')
