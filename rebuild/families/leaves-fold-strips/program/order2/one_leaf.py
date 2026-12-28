#!/usr/bin/env python3
"""one_leaf.py KIT.json RECORDS.jsonl LINE MOD OUTDIR: the ten modules of ONE leaf with models of order 2: data, sign tables, edge pieces and the assembly."""
import sys, os, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import hc2_ftile_emit_v1 as E1

HDR = ['set_option autoImplicit false', 'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0', 'set_option Elab.async false', '']
OPENS = 'open HA1.GK HA1.GK.TM2 L8B.F1.Iv CU.Fold'


def main():
    kitf, recs, line, mod, outdir = sys.argv[1], sys.argv[2], int(sys.argv[3]), sys.argv[4], sys.argv[5]
    kit = json.load(open(kitf))
    KN, kitmod, dmods, RT = kit['kit'], kit['kit_module'], list(kit['data_modules']), kit['R']
    kC, nC, ps, xs = int(kit['kC']), int(kit['nC']), int(kit['ps']), int(kit['xs'])
    CHK, psi1, psi2 = list(kit['checks']), kit['psi1'], kit['psi2']
    K, N = kC + 2, nC
    iu, iv = kC, kC + 1
    NF = 2 * K + 4 * N + 2 * K * N + 2 * N * N + 2 * N * N * K
    NPF = 4 + 2 * N
    r = json.loads(open(recs).read().splitlines()[line - 1])
    assert r['status'] == 'ok', r.get('status')
    W = int(r['W'])
    allf = E1.unpack(int(r['P']), W, NF + 2 * N)
    assert allf[NF:] == list(r['ell']), 'ell mismatch'
    Ylo = list(r['Ylo'])
    assert len(Ylo) == 2 * N
    P0, W0 = E1.pack_auto(allf + Ylo, W)
    assert E1.unpack(P0, W0, NF + 4 * N) == allf + Ylo
    pc, h = allf[:K], allf[K:2 * K]
    Vt = [allf[2 * K + 4 * N + K * a: 2 * K + 4 * N + K * a + K] for a in range(2 * N)]
    assert all(v[iu] == 0 and v[iv] == 0 for v in Vt), 'V cols of the fold slots must vanish'
    edges = r['edges']
    pieces, offs = [], {}
    for name, s, f in (('L', iu, iv), ('R', iu, iv), ('B', iv, iu), ('T', iv, iu)):
        e = edges[name]
        assert e['s'] == s and e['f'] == f, (name, e['s'], e['f'])
        sgn = -1 if name in ('L', 'B') else 1
        assert e['pin'] == pc[s] + sgn * h[s], (name, 'pin')
        lo, hi = pc[f] - h[f], pc[f] + h[f]
        assert e['lo'] == lo and e['hi'] == hi
        ps_ = e['pieces']
        assert E1.chain_ok(lo, hi, [(p['c'], p['hw']) for p in ps_]), ('chain', name)
        offs[name] = (len(pieces), len(ps_))
        for p in ps_:
            assert p['t'] is not None and len(p['t']) == 2 * N
            pieces.append([p['c'], p['hw'], p['cr'], p['ci']] + list(p['t']))
    flat = [x for p in pieces for x in p]
    PP, WP = E1.pack_auto(flat, 96)
    assert E1.unpack(PP, WP, len(flat)) == flat
    SL, X0f, box = r['S'], r['X0f'], r['box']
    assert len(SL) == N
    Pf = r.get('Pfold', r.get('Pf'))
    assert Pf is not None, 'fold polynomial missing'
    ck = r['checks']
    assert int(r.get('m', 0)) == 0 and not r.get('ea') and not r.get('eb'), 'parameter cuts (m > 0) not supported by v1'
    assert len(CHK) >= 2, 'need >= 2 checks for the rcases pattern'
    R2 = int(r['R2'] if 'R2' in r else ck['R2'])
    for nm in ('ball', 'root', 'sep2', 'sep3', 'h1', 'kill', 'killW'):
        if nm in ck:
            v = ck[nm]
            assert (v[0] if isinstance(v, list) else v), ('check mirror failed', nm)
    stamp = time.strftime('%Y-%m-%d', time.gmtime())
    pl = lambda nm: '[%s]' % ', '.join('pieceT %d' % (offs[nm][0] + j) for j in range(offs[nm][1]))
    gen = '(line %d, kit %s)' % (line, KN)
    G = 'K35SW.G'
    files = {}
    files[mod + 'D'] = '\n'.join([
        'import TM2GK.Pack', 'import C147LB.PosTcV1', 'import C147LB.KrawTEllV1', 'import CUFoldTightV1', 'import CUFoldFastV3',
        'import K35SW.GCEXV1'] + ['import %s' % x for x in dmods] + [''] + HDR + [
        '/-! # %sD %s: data of ONE generic SWAP leaf (no decides); k %d, n %d, fold slots %d / %d.' % (mod, gen, K, N, iu, iv),
        'box (centre, half-width): %s +- %s. Edge pieces L %d, R %d, B %d, T %d. -/' % (
            box.get('pc'), box.get('hw'), offs['L'][1], offs['R'][1], offs['B'][1], offs['T'][1]),
        '', 'namespace %s' % mod, '', OPENS, '',
        'noncomputable def P0 : Nat := %d' % P0,
        'noncomputable def PP : Nat := %d' % PP,
        'noncomputable def X0f : CE := %s' % X0f,
        'noncomputable def SL : List CE := [%s]' % ', '.join(SL),
        'noncomputable def Sm (j : Nat) : CE := SL.getD j (.cst 0 0)',
        'noncomputable def Pf : CE := %s' % Pf,
        'def R2t : Int := %d' % R2,
        'noncomputable def Fw (i : Nat) : CE := %s.FwX %d %d %d %d %s X0f Sm i' % (G, kC, nC, ps, xs, RT),
        'noncomputable def Hw : CE := %s.Hw %d %d Pf Sm' % (G, kC, ps),
        'noncomputable def D0 : KDataT := DofPcs %d %d %d (%s.FTX %d %d %d %d %s X0f Sm) P0' % (K, N, W0, G, kC, nC, ps, xs, RT),
        'noncomputable def ell0 (a : Nat) : Int := pk %d P0 (%d + a)' % (W0, NF),
        'noncomputable def Ylo0 (a : Nat) : Int := pk %d P0 (%d + a)' % (W0, NF + 2 * N),
        'noncomputable def pieceT (j : Nat) : EPieceT :=',
        '  ⟨⟨pk %d PP (%d * j), pk %d PP (%d * j + 1), pk %d PP (%d * j + 2), pk %d PP (%d * j + 3)⟩,' % (
            WP, NPF, WP, NPF, WP, NPF, WP, NPF),
        '   (List.range %d).map (fun a => pk %d PP (%d * j + 4 + a))⟩' % (2 * N, WP, NPF),
        'noncomputable def PL : List EPieceT := %s' % pl('L'),
        'noncomputable def PR : List EPieceT := %s' % pl('R'),
        'noncomputable def PB : List EPieceT := %s' % pl('B'),
        'noncomputable def PT : List EPieceT := %s' % pl('T'),
        '', 'end %s' % mod, ''])

    def part(suffix, what, thms, extra_imports=()):
        files[mod + suffix] = '\n'.join(['import %sD' % mod] + ['import %s' % x for x in extra_imports] + [''] + HDR + [
            '/-! # %s%s %s: %s -/' % (mod, suffix, gen, what), '', 'namespace %s' % mod, '', OPENS, ''] + thms + ['', 'end %s' % mod, ''])
    part('E', 'the KrawT ellOK decide (packed engine HKD.PKE5)',
         ['theorem D0_ell : C147LB.ellOK D0 ell0 = true := HKD.PKE5.ellOK_of_ellOKP D0 ell0 (by decide +kernel)'],
         extra_imports=('HKD.PKE5',))
    part('Y', 'the Ylo decide (packed engine, CUFoldFastV3)',
         ['theorem D0_Ylo : ∀ a < 2 * D0.n, Ylo0 a ≤ tmag D0.k D0.h (D0.YF a) := CU.Fold.hYlo_of_YloP D0 Ylo0 (by decide +kernel)'])
    part('S', 'side checks (fold-slot V columns, holo / avoids, shift / fold / X0f trees, chains)', [
        'theorem D0_V : ∀ j < 2 * D0.n, D0.V j %d = 0 ∧ D0.V j %d = 0 := by decide +kernel' % (iu, iv),
        'theorem D0_Fw : ∀ i < D0.n, (Fw i).holo = true ∧ avoids %d (Fw i) = true ∧ avoids %d (Fw i) = true := by decide +kernel' % (iu, iv),
        'theorem D0_Hw : Hw.holo = true ∧ avoids %d Hw = true ∧ avoids %d Hw = true := by decide +kernel' % (iu, iv),
        'theorem D0_S : ∀ t < %d, %s.onlyPW %d %d (%s.Wv %d %d) (Sm t) = true := by decide +kernel' % (nC, G, kC, ps, G, kC, nC),
        'theorem D0_X : %s.onlyP %d %d X0f = true := by decide +kernel' % (G, kC, ps),
        'theorem D0_P : %s.realP %d %d Pf = true := by decide +kernel' % (G, kC, ps),
        'theorem D0_cL : chainOK (D0.pc %d - D0.h %d) (D0.pc %d + D0.h %d) (PL.map EPieceT.g) = true := by decide +kernel' % (iv, iv, iv, iv),
        'theorem D0_cR : chainOK (D0.pc %d - D0.h %d) (D0.pc %d + D0.h %d) (PR.map EPieceT.g) = true := by decide +kernel' % (iv, iv, iv, iv),
        'theorem D0_cB : chainOK (D0.pc %d - D0.h %d) (D0.pc %d + D0.h %d) (PB.map EPieceT.g) = true := by decide +kernel' % (iu, iu, iu, iu),
        'theorem D0_cT : chainOK (D0.pc %d - D0.h %d) (D0.pc %d + D0.h %d) (PT.map EPieceT.g) = true := by decide +kernel' % (iu, iu, iu, iu)])
    for nm, s, sg, f in (('L', iu, '-', iv), ('R', iu, '+', iv), ('B', iv, '-', iu), ('T', iv, '+', iu)):
        o, n_ = offs[nm]
        args = 'D0 %d %d Hw ell0 Ylo0 %d (D0.pc %d %s D0.h %d) %d' % (iu, iv, s, s, sg, s, f)
        thms = []
        for j in range(n_):
            thms += ['theorem D0_%s%d : pieceOKT %s (pieceT %d) = true :=' % (nm, j, args, o + j),
                     '  CU.Fold.pieceOKT_of_F3 %s (pieceT %d) (by decide +kernel)' % (args, o + j)]
        thms += ['theorem D0_%s : piecesOKT %s P%s = true := by' % (nm, args, nm),
                 '  unfold piecesOKT P%s' % nm,
                 '  simp only [List.all_cons, List.all_nil, %s, Bool.and_true]' % ', '.join('D0_%s%d' % (nm, j) for j in range(n_))]
        part('P' + nm, 'edge %s pieces (one decide per piece, packed engine)' % nm, thms)
    chk = lambda tree: 'C147LB.posTc D0 (%s.chkX %d %d %d %d X0f Pf Sm %s) = true' % (G, kC, nC, ps, xs, tree)
    thms = []
    for i, tree in enumerate(CHK):
        thms += ['theorem D0_c%d : %s :=' % (i, chk(tree)), '  HKD.PKTc5.posTc_of_posTcP _ _ (by decide +kernel)']
    thms += ['theorem D0_k1 : %s :=' % chk(psi1), '  HKD.PKTc5.posTc_of_posTcP _ _ (by decide +kernel)',
             'theorem D0_k2 : %s :=' % chk(psi2), '  HKD.PKTc5.posTc_of_posTcP _ _ (by decide +kernel)']
    part('C', 'the kit checks and kills on the leaf datum (posTc, HKD.PKTc5)', thms)
    chkT = ['theorem D0_chk : ∀ e ∈ %s.checks R2t, C147LB.posTc D0 (%s.chkX %d %d %d %d X0f Pf Sm e) = true := by' % (KN, G, kC, nC, ps, xs),
             '  intro e he',
             '  change e ∈ [%s] at he' % ', '.join(CHK),
             '  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he',
             '  rcases he with %s' % ' | '.join(['rfl'] * len(CHK))]
    chkT += ['  · exact D0_c%d' % i for i in range(len(CHK))] + ['']
    files[mod] = '\n'.join(['import %s%s' % (mod, x) for x in ('E', 'Y', 'S', 'PL', 'PR', 'PB', 'PT', 'C')] +
                           ['import K35SW.GKitXV1', 'import %s' % kitmod, ''] + HDR + [
        '/-! # %s %s: assembly of ONE generic SWAP leaf (no decides): tileOK, T0 : %s.SwapTileX %s, ok : %s.SwapTileOKX. -/' % (
            mod, gen, G, KN, G), '',
        'namespace %s' % mod, '', OPENS, ''] + chkT + [
        'theorem tileOK : TileOK D0 %d %d Fw Hw where' % (iu, iv),
        '  hok := C147LB.kcheckT_of_ellOK _ _ D0_ell',
        '  hiu := by decide +kernel',
        '  hiv := by decide +kernel',
        '  huv := by decide',
        '  hhu := by decide +kernel',
        '  hhv := by decide +kernel',
        '  hV := D0_V',
        '  hF := fun _ _ => rfl',
        '  hFw := D0_Fw',
        '  hHw := D0_Hw',
        '',
        'noncomputable def T0 : %s.SwapTileX %s where' % (G, KN),
        '  D := D0', '  X0f := X0f', '  S := Sm', '  P := Pf', '  m := 0', '  ea := ![]', '  eb := ![]', '  R2 := R2t',
        '  ell := ell0', '  Ylo := Ylo0', '  PL := PL', '  PR := PR', '  PB := PB', '  PT := PT',
        '',
        'theorem ok : %s.SwapTileOKX %s T0 where' % (G, KN),
        '  hk := rfl', '  hn := rfl', '  tile := tileOK', '  hS := D0_S', '  hX := D0_X', '  hP := D0_P', '  hell := D0_ell',
        '  hYlo := D0_Ylo', '  pL := D0_L', '  pR := D0_R', '  pB := D0_B', '  pT := D0_T', '  cL := D0_cL', '  cR := D0_cR',
        '  cB := D0_cB', '  cT := D0_cT', '  hchk := D0_chk', '  kill1 := D0_k1', '  kill2 := D0_k2',
        '', 'end %s' % mod, '', '#print axioms %s.ok' % mod, ''])
    order = [mod + 'D'] + [mod + x for x in ('E', 'Y', 'S', 'PL', 'PR', 'PB', 'PT', 'C')] + [mod]
    for m in order:
        if os.path.exists(os.path.join(outdir, m + '.lean')):
            sys.exit('refusing existing ' + m)
    for m in order:
        with open(os.path.join(outdir, m + '.lean'), 'x') as fo:
            fo.write(files[m])
    print(json.dumps(dict(mod=mod, modules=order, pieces={k: v[1] for k, v in offs.items()}, W0=W0, WP=WP, K=K, N=N)))


if __name__ == '__main__':
    main()
