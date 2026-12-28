"""the Lean text of a join, one kernel evaluation a row"""
import os, sys


def main():
    (bp, bm, ep, em, jp, jm, tab1, tab2, lay1, lay2, k1, k2, outdir) = sys.argv[1:14]
    k1, k2 = int(k1), int(k2)
    test = os.environ.get('TEST', '0') == '1'
    mode = os.environ.get('MODE', 'su')
    assert mode in ('su', 's'), mode
    if not test:
        assert k1 + k2 >= 120, (k1, k2)
    path = os.path.join(outdir, jm + '.lean')
    if os.path.exists(path):
        sys.exit('refusing to overwrite ' + path)
    B = '%s.D3PTMT.%s.' % (bp, bm)
    E = '%s.D3PTMT.%s.' % (ep, em)
    ns = '%s.D3PTMJ.%s' % (jp, jm)
    s = 'import %s.%sV1\nimport %s.%sV1\nimport SPSP1.D3PTMJoinNBGEcPV1\n\n' % (bp, bm, ep, em)
    s += 'set_option autoImplicit false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n'
    s += ('/-! # %s.%s (gen/emit_join_nbgec_v1.py, MODE %s%s): the label E2-LOW join piece of base label root %s.%s\n'
          '(%d tubes) and E2-LOW label root %s.%s (%d tubes) (SPSP1.D3PTMJoinNBGEcPV1). -/\n\n') % (
        jp, jm, mode, ', TEST' if test else '', bp, bm, k1, ep, em, k2)
    s += 'namespace %s\n\nopen PTM PTMCore1 SPSP1.D3PTM\n\n' % ns
    ck, xd1, xd2 = '%s.ckT' % tab2, '%s.xdT' % tab1, '%s.xdT' % tab2
    for i in range(k1):
        s += 'theorem cr%d : crossXCRowB %s %sR %d %s %sR %s %s %s = true := by decide +kernel\n\n' % (
            i, lay1, B, i, lay2, E, ck, xd1, xd2)
    s += 'theorem cross_ok : crossXCB %s %sR %s %sR %s %s %s = true :=\n  crossXCB_of_rows (fun i hi => match i, hi with\n' % (
        lay1, B, lay2, E, ck, xd1, xd2)
    for i in range(k1):
        s += '    | %d, _ => cr%d\n' % (i, i)
    s += '    | n + %d, h => absurd h (by rw [%shlen]; omega))\n\n' % (k1, B)
    s += ('/-- the last-coordinate map of the sig box into the base box, `t = sig^2`: `phi = [c2^2 - 2^60 c1, 2 c2 h2, h2^2]` -/\n'
          'def PHI : List ℤ := [%sCS.getD 2 0 * %sCS.getD 2 0 - 2 ^ 60 * %sCS.getD 2 0, 2 * %sCS.getD 2 0 * ((%sHS.getD 2 0 : ℕ) : ℤ),\n'
          '  ((%sHS.getD 2 0 : ℕ) : ℤ) * ((%sHS.getD 2 0 : ℕ) : ℤ)]\n\n') % (E, E, B, E, E, E, E)
    s += ('/-- the powers `phi^k`, `k ≤ d` -/\n'
          'def PW : List (List ℤ) := (List.range (%s.d + 1)).map (fun k => Nat.iterate (convL PHI) k [1])\n\n') % lay1
    s += 'theorem disc_ok : discNEB %s %sCS %sHS %sRU %s %sCS %sHS %sRU PW = true := by decide +kernel\n\n' % (
        lay1, B, B, B, lay2, E, E, E)
    args = ('  %s %s %s rfl rfl rfl (fun _ h => h) rfl rfl rfl %slay_ok %slay_ok rfl rfl %sbox_ok %sbox_ok rfl rfl\n'
            '    %sR %sRU %sside_ok %smenu_ok %schunk_all %stubeU_ok rfl %sKSM %sKNM %sSGM %ssep_ok %ssepS_ok %shks_ok\n'
            '    %sR %sRU %sside_ok %smenu_ok %schunk_all %stubeU_ok rfl %sKSM %sKNM %sSGM %ssep_ok %ssepS_ok %shks_ok\n'
            '    cross_ok rfl rfl rfl PW disc_ok') % (('joinPieceNBGEcsu' if mode == 'su' else 'joinPieceNBGEc', tab1, tab2,
                                                    B, E, B, E) + (B,) * 12 + (E,) * 12)
    core = 'D3ASM1.Core.LeadCoreSU 1' if mode == 'su' else 'CHTail.LC.LeadCoreS 1'
    if test:
        s += ('/-- **the joined near piece**, TEST form (count left as hypothesis; %d tubes) -/\n'
              'noncomputable def pieceT (hK : 120 ≤ %sR.length + %sR.length) : RGK1.D3G.PieceC (%s) :=\n'
              '%s hK\n\n') % (k1 + k2, B, E, core, args)
        names = ['cross_ok', 'disc_ok', 'pieceT']
    else:
        s += 'theorem count_ok : 120 ≤ %sR.length + %sR.length := by\n  rw [%shlen, %shlen]\n  all_goals decide\n\n' % (
            B, E, B, E)
        s += ('/-- **the joined near piece** (base root + E2 root, count %d) -/\n'
              'noncomputable def piece : RGK1.D3G.PieceC (%s) :=\n%s count_ok\n\n') % (k1 + k2, core, args)
        names = ['cross_ok', 'disc_ok', 'count_ok', 'piece']
    s += 'end %s\n\n' % ns
    for nm in names:
        s += '#print axioms %s.%s\n' % (ns, nm)
    with open(path, 'x') as f:
        f.write(s)
    print('WROTE', path, len(s), 'TEST' if test else '')


if __name__ == '__main__':
    main()
