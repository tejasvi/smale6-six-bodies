"""the Lean text of a joined piece with the tubes of a third chart, one kernel evaluation a row"""
import os, sys


def rows(prefix, n, stmt, hlen):
    s = ''
    for i in range(n):
        s += 'theorem %s%d : %s %d = true := by decide +kernel\n\n' % (prefix, i, stmt, i)
    return s


def comb(name, prefix, n, stmt_ok, lemma, hlen):
    s = 'theorem %s : %s = true :=\n  %s (fun i hi => match i, hi with\n' % (name, stmt_ok, lemma)
    for i in range(n):
        s += '    | %d, _ => %s%d\n' % (i, prefix, i)
    s += '    | n + %d, h => absurd h (by rw [%s]; omega))\n\n' % (n, hlen)
    return s


def recargs(X):
    return ('%sR %sRU %sside_ok %smenu_ok %schunk_all %stubeU_ok rfl %sKSM %sKNM %sSGM %ssep_ok %ssepS_ok %shks_ok' %
            tuple([X] * 12))


def main():
    a = sys.argv[1:]
    mode = os.environ.get('MODE', 'su')
    test = os.environ.get('TEST', '0') == '1'
    assert mode in ('su', 's'), mode
    core = 'D3ASM1.Core.LeadCoreSU 1' if mode == 'su' else 'CHTail.LC.LeadCoreS 1'
    if not a or a[0] not in ('i', 'ii'):
        print(__doc__)
        sys.exit(2)
    if a[0] == 'i':
        (_, limp, lns, wimp, wns, wtk, tab, lay, k, op, om, outdir) = a[:12]
        k = int(k)
        L, W = lns + '.', wns + '.'
        imports = [limp, wimp, 'MMNEAR1.KJoinNBGWV1', 'MMNEAR1.KJoinRowsV1']
        head = 'route i (one label record + W): leaf %s (%d tubes), W %s' % (lns, k, wns)
        body = rows('mg_', k, 'MMNEAR1.KJoin.magOneB %s %sR %swW' % (lay, L, W), L + 'hlen')
        body += comb('mag_ok', 'mg_', k, 'MMNEAR1.KJoin.magRowB %s %sR %swW' % (lay, L, W), 'MMNEAR1.KJoin.magRowB_of_rows',
                     L + 'hlen')
        cnt_stmt = ('116 ≤ %sR.length' % L, '120 ≤ %sR.length + %sT.K' % (L, W))
        cnt_rw = ('%shlen' % L, '%shlen, %s%s' % (L, W, wtk))
        fn = 'MMNEAR1.KJoin.pieceNBGWsu' if mode == 'su' else 'MMNEAR1.KJoin.pieceNBGW'
        call = ('  %s %s rfl %slay_ok rfl %sbox_ok rfl\n    %s\n    %sT %swW %shW5 mag_ok') % (
            fn, tab, L, L, recargs(L), W, W, W)
    else:
        (_, bp, bm, ep, em, jimp, jns, wimp, wns, wtk, tab1, tab2, lay1, lay2, k1, k2, op, om, outdir) = a[:19]
        k1, k2 = int(k1), int(k2)
        Bn, En, J, W = '%s.D3PTMT.%s.' % (bp, bm), '%s.D3PTMT.%s.' % (ep, em), jns + '.', wns + '.'
        imports = [jimp, wimp, 'MMNEAR1.KJoinNBGWV1', 'MMNEAR1.KJoinRowsV1']
        head = 'route ii (label E2-LOW join + W): base %s (%d), E2-LOW %s (%d), join %s, W %s' % (Bn[:-1], k1, En[:-1], k2,
                                                                                           jns, wns)
        body = rows('m1_', k1, 'MMNEAR1.KJoin.magOneB %s %sR %swW' % (lay1, Bn, W), Bn + 'hlen')
        body += comb('m1_ok', 'm1_', k1, 'MMNEAR1.KJoin.magRowB %s %sR %swW' % (lay1, Bn, W), 'MMNEAR1.KJoin.magRowB_of_rows',
                     Bn + 'hlen')
        body += rows('m2_', k2, 'MMNEAR1.KJoin.magOneNsB %s %sR %s.ckT %swW' % (lay2, En, tab2, W), En + 'hlen')
        body += comb('m2_ok', 'm2_', k2, 'MMNEAR1.KJoin.magRowNsB %s %sR %s.ckT %swW' % (lay2, En, tab2, W),
                     'MMNEAR1.KJoin.magRowNsB_of_rows', En + 'hlen')
        cnt_stmt = ('116 ≤ %sR.length + %sR.length' % (Bn, En), '120 ≤ %sR.length + %sR.length + %sT.K' % (Bn, En, W))
        cnt_rw = ('%shlen, %shlen' % (Bn, En), '%shlen, %shlen, %s%s' % (Bn, En, W, wtk))
        fn = 'MMNEAR1.KJoin.joinPieceNBGEcWsu' if mode == 'su' else 'MMNEAR1.KJoin.joinPieceNBGEcW'
        call = ('  %s %s %s rfl rfl rfl (fun _ h => h) rfl rfl rfl %slay_ok %slay_ok rfl rfl %sbox_ok %sbox_ok rfl rfl\n'
                '    %s\n    %s\n    %scross_ok rfl rfl rfl %sPW %sdisc_ok %sT %swW %shW5 m1_ok m2_ok') % (
            fn, tab1, tab2, Bn, En, Bn, En, recargs(Bn), recargs(En), J, J, J, W, W, W)
    path = os.path.join(outdir, om + '.lean')
    if os.path.exists(path):
        sys.exit('refusing to overwrite ' + path)
    ns = '%s.D3PTMWP.%s' % (op, om)
    s = ''.join('import %s\n' % x for x in imports)
    s += '\nset_option autoImplicit false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n'
    s += '/-! # %s.%s (mmNear1 tools/emit_pm_wpiece_v1.py, MODE %s%s): %s -/\n\n' % (op, om, mode, ', TEST' if test else '',
                                                                                  head)
    s += 'namespace %s\n\nopen PTM PTMCore1 SPSP1.D3PTM\n\n' % ns
    s += body
    if test:
        s += ('noncomputable def pieceT (hK : %s) (hKV : %s) : RGK1.D3G.PieceC (%s) :=\n%s hK hKV\n\n') % (
            cnt_stmt[0], cnt_stmt[1], core, call)
        names = ['mag_ok' if a[0] == 'i' else 'm1_ok', 'pieceT']
    else:
        s += 'theorem count116 : %s := by\n  rw [%s]\n  all_goals decide\n\n' % (cnt_stmt[0], cnt_rw[0])
        s += 'theorem count120 : %s := by\n  rw [%s]\n  all_goals decide\n\n' % (cnt_stmt[1], cnt_rw[1])
        s += 'noncomputable def piece : RGK1.D3G.PieceC (%s) :=\n%s count116 count120\n\n' % (core, call)
        names = ['mag_ok' if a[0] == 'i' else 'm1_ok', 'count116', 'count120', 'piece']
    s += 'end %s\n\n' % ns
    for nm in names:
        s += '#print axioms %s.%s\n' % (ns, nm)
    with open(path, 'x') as f:
        f.write(s)
    print('WROTE', path, len(s))


if __name__ == '__main__':
    main()
