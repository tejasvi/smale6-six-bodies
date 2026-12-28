"""e5fb_emitw2x_v1 (= e5fb_emitw2_v1 (checker V2, e5fb_v15 twin with E5_LARGE_T=1, chkFT2 / FT2, wc nodes) for boxes
written with LITERAL rect / rhom fields, for instance W1DX_xE5.B1 / B2 (definitionally HpExt3.E5FL.litBox ..)).

Table row: name, e5ints (13 ints: xl xh tl th Ucr Uci rU u2r u2i ru2 u3r u3i ru3; only tl is used by the twin, with 2 tl / (5 PR) = rhom
exactly), boxrect (the E5Box rect, 4 rationals), rhom (rational, the box literal), cell (the target cell, 4 rationals with cell * 2^48 integral).
Writes under SRC/HE5W/: NAME_D.lean (def BDn), NAME_M<k>.lean (chunk packs, decide +kernel), NAME.lean (assembly):
  theorem noFaceC : E5NoFaceC (litBox <boxrect> <ints> <rhom>) <cell literals>
and NAME.manifest.json.  usage: python3 -I e5fb_emitw2x_v1.py TABLE NAME SRC N [LB] [maxnodes]"""
import sys, os, json
from fractions import Fraction as Fr
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import e5fb_emitw2_v1 as W2  # noqa: E402  (sets E5_LARGE_T=1, E5_VC=0; F = e5fb_v15, M = e5fb_emit_v1)

F, M, li, P = W2.F, W2.M, W2.li, W2.P


def lq(s):
    q = Fr(s)
    assert q.denominator > 1 and q.numerator > 0, s
    return '(%d / %d)' % (q.numerator, q.denominator)


def main():
    table, name, src, N = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4])
    LB = int(sys.argv[5]) if len(sys.argv) > 5 else 80
    maxn = int(sys.argv[6]) if len(sys.argv) > 6 else 400000
    rec, bd, root, cen = F.load_box(table, name, P)
    g = F.Gen(P, bd, cen, maxnodes=maxn)
    g.rootw = [max(root[2 * i + 1] - root[2 * i], 1) for i in range(6)]
    g.w3root = (root[9] - root[8]) * (root[11] - root[10])
    t = g.run(root)
    if g.fail:
        raise SystemExit('generator FAIL leaves: %d' % g.fail)
    assert F.chkFT(P, bd, root, t), 'python recheck failed'
    xl, xh, tl, th, Ucr, Uci, rU, u2r, u2i, ru2, u3r, u3i, ru3 = rec['e5ints']
    Rlo, Rhi = bd[4], bd[5]
    rhom = Fr(rec['rhom'])
    assert Fr(Rlo, 1 << P) <= rhom <= Fr(Rhi, 1 << P), 'rhom bracket'
    assert Fr(2 * tl, 5) / (1 << 36) == rhom, 'twin rhom (2 tl / 5 PR) differs from the box literal'
    cell = [Fr(c) for c in rec['cell']]
    cell48 = [c * (1 << P) for c in cell]
    assert all(c.denominator == 1 for c in cell48)
    a2, b2, a3, b3 = root[:4]
    assert [a2, b2, a3, b3] == [int(c) for c in cell48]
    brect = [Fr(c) for c in rec['boxrect']]
    assert brect[0] <= cell[0] and cell[1] <= brect[1] and brect[2] <= cell[2] and cell[3] <= brect[3], 'cell inside the box rect'
    chunks = []
    sk = W2.cut(P, bd, root, t, N, chunks)
    ns = 'HE5W.%s' % name
    d = os.path.join(src, 'HE5W')
    os.makedirs(d, exist_ok=True)
    hdr = ['set_option autoImplicit false', 'set_option maxRecDepth 200000', 'set_option maxHeartbeats 0', '']
    ints9 = ' '.join(li(v) for v in (Ucr, Uci, rU, u2r, u2i, ru2, u3r, u3i, ru3))
    L = ['import HpExt3.E5FaceDefsV2', ''] + hdr + ['namespace %s' % ns, '', 'open HpExt3.E5F', '',
         '/-- the integer data of %s at 2^48 (= HpExt3.E5FW.bdW %s %d %d) -/' % (name, ints9, Rlo, Rhi),
         'def BDn : BD := %s' % M.r_bd(bd), '', 'end %s' % ns]
    open(os.path.join(d, '%s_D.lean' % name), 'w').write('\n'.join(L) + '\n')
    mods = ['%s_D' % ns]
    packs = []
    cur = []; curn = 0
    for k, (bx, st, n) in enumerate(chunks):
        if cur and curn + n > LB:
            packs.append(cur); cur = []; curn = 0
        cur.append(k); curn += n
    if cur:
        packs.append(cur)
    where = {}
    for mi, ks in enumerate(packs):
        mn = '%s_M%03d' % (ns, mi)
        L = ['import %s_D' % ns, ''] + hdr + ['namespace %s' % mn, '', 'open HpExt3.E5F HpExt3.E5F2 %s' % ns, '']
        for k in ks:
            bx, st, n = chunks[k]
            assert F.chkFT(P, bd, bx, st)
            L.append('-- chunk %d: %d leaves' % (k, n))
            L.append('theorem ck%03d : chkFT2 48 BDn %s %s = true := by decide +kernel' % (k, M.r_bx(bx), W2.r_ft2(st)))
            L.append('')
            where[k] = '%s.ck%03d' % (mn, k)
        L.append('end %s' % mn)
        open(os.path.join(d, '%s_M%03d.lean' % (name, mi)), 'w').write('\n'.join(L) + '\n')
        mods.append(mn)
    # assembly
    B = 'HpExt3.E5FL.litBox %s %s %s' % (' '.join(lq(c) for c in rec['boxrect']), ints9, lq(rec['rhom']))
    bdw = 'HpExt3.E5FW.bdW %s %d %d' % (ints9, Rlo, Rhi)
    L = ['import HpExt3.E5FaceLitV1', 'import HpExt3.E5FaceV2'] + ['import %s' % m for m in mods] + [''] + hdr + \
        ['noncomputable section', '', 'namespace %s' % ns, '',
         'open HpExt3.E5F HpExt3.E5F2 HpExt3.E5FW HpExt3.E5FL HpZ1.E5PieceV1 HpZ1.E5PieceNoFaceV2', '',
         '/-- w1strip1 %s (definitionally the box it was made for; bridge by `rfl`) -/' % rec['src'],
         'abbrev Bx : E5Box := %s' % B, '',
         'theorem bd_eq : %s = BDn := rfl' % bdw, '',
         'theorem rhom_lo : ((%d : ℕ) : ℝ) / 2 ^ 48 ≤ (%s : ℝ) := by norm_num' % (Rlo, lq(rec['rhom'])),
         'theorem rhom_hi : (%s : ℝ) ≤ ((%d : ℕ) : ℝ) / 2 ^ 48 := by norm_num' % (lq(rec['rhom']), Rhi), '',
         'theorem hl : BLink 48 Bx BDn := by',
         '  rw [← bd_eq]; exact blink_lit _ _ _ _ %s _ %d %d rhom_lo rhom_hi' % (ints9, Rlo, Rhi), '']
    cnt = [0]

    def emit(node):
        if node[0] == 'K':
            _, k, bx = node
            nm = 'cv_k%02d' % k
            L.append('theorem %s : Cover 48 Bx %s := cover_of_chk2 48 Bx BDn hl _ _ %s' % (nm, M.r_bx(bx), where[k]))
            return nm
        if node[0] == 'S':
            _, i, m, bx, a, b = node
            na = emit(a); nb_ = emit(b)
            cnt[0] += 1
            nm = 'cv_s%04d' % cnt[0]
            L.append('theorem %s : Cover 48 Bx %s :=' % (nm, M.r_bx(bx)))
            L.append('  cover_split_lit 48 Bx _ %d %s _ _ (by decide) (by decide) %s %s' % (i, li(m), na, nb_))
            return nm
        if node[0] == 'W':
            _, D2, bx, nbx, ch = node
            nc = emit(ch)
            cnt[0] += 1
            nm = 'cv_w%04d' % cnt[0]
            L.append('theorem %s : Cover 48 Bx %s :=' % (nm, M.r_bx(bx)))
            L.append('  cover_wc_lit 48 Bx BDn hl _ %d %s (by decide +kernel) (by decide +kernel) %s' % (D2, M.r_bx(nbx), nc))
            return nm
        _, ld, bx, nbx, ch = node
        nc = emit(ch)
        cnt[0] += 1
        nm = 'cv_c%04d' % cnt[0]
        L.append('theorem %s : Cover 48 Bx %s :=' % (nm, M.r_bx(bx)))
        L.append('  cover_loc2_lit 48 Bx BDn hl _ %s %s (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) %s' % (
            M.r_ld(ld), M.r_bx(nbx), nc))
        return nm

    top = emit(sk)
    cl = [lq(c) for c in rec['cell']]
    L += ['',
          'theorem root_eq : rootBX BDn %s %s %s %s = %s := by decide' % (li(a2), li(b2), li(a3), li(b3), M.r_bx(root)), '',
          '/-- **E5NoFaceC on the cell of %s** (cell x2 [%s, %s], x3 [%s, %s]). -/' % ((name,) + tuple(rec['cell'])),
          'theorem noFaceC : E5NoFaceC Bx (%s : ℝ) (%s : ℝ) (%s : ℝ) (%s : ℝ) := by' % tuple(cl),
          '  have hC : Cover 48 Bx (rootBX BDn %s %s %s %s) := by' % (li(a2), li(b2), li(a3), li(b3)),
          '    rw [root_eq]; exact %s' % top,
          '  exact noFaceC_of_cover 48 Bx BDn hl %s %s %s %s hC _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)' % (
              li(a2), li(b2), li(a3), li(b3)),
          '', 'end %s' % ns, '', '#print axioms %s.noFaceC' % ns]
    open(os.path.join(d, '%s.lean' % name), 'w').write('\n'.join(L) + '\n')
    mods.append(ns)
    man = dict(name=name, p=P, leaves=F.count_leaves(t), chunks=len(chunks), packs=len(packs), skeleton=cnt[0], modules=mods,
               ints=dict(e5ints=rec['e5ints'], Rlo=Rlo, Rhi=Rhi, root=list(root), cell48=[a2, b2, a3, b3]),
               cell=rec['cell'], boxrect=rec['boxrect'], rhom=rec['rhom'], stats=dict(g.stats))
    json.dump(man, open(os.path.join(d, '%s.manifest.json' % name), 'w'), indent=1)
    print('%s leaves %d chunks %d skeleton %d modules %d' % (name, man['leaves'], len(chunks), cnt[0], len(mods)), flush=True)


if __name__ == '__main__':
    main()
