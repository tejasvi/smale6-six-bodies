"""e5fb_emitw2_v1 (= e5fb_emitw_v2 for the LARGE-t checker V2: e5fb_v15 twin with E5_LARGE_T=1, chkFT2 / FT2, wc nodes): per-box Lean emitter for the plain-E5 face checker on the Wmm boxes.

For box NAME of the E5PF table it generates the tree (e5fb_v10 twin, p = 48), rechecks it in Python, cuts it into chunks of
<= N leaves, packs the chunks into modules of <= LB leaves and writes (under SRC/HE5W/, own top-level package so that the
output root never shadows another one on LEAN_PATH):
  NAME_D.lean          data: def BDn : BD (= HpExt3.E5FW.bdW .. at 2^48)
  NAME_M<k>.lean       chunk pack k: theorems ck<j> : chkFT 48 BDn <box> <subtree> = true := by decide +kernel
  NAME.lean            assembly: Cover facts (cover_of_chk / cover_split_lit / cover_loc_lit) and
                       theorem noFaceC : E5NoFaceC (wmmBox .. ((2 * tl : Int) : ℝ) / (5 * PR)) (xLo / scR) .. (yHi / scR)
                       (the hNF form of E5PF.pf_wmm; xLo .. yHi = the cell at 2^80).
Also writes NAME.manifest.json (modules in build order, leaf / chunk counts, ints).
usage: python3 -I e5fb_emitw_v2.py TABLE NAME SRC N [LB] [maxnodes]"""
import sys, os, json
from fractions import Fraction as Fr
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import os as _os
_os.environ['E5_LARGE_T'] = '1'
_os.environ['E5_VC'] = '0'
import e5fb_v15 as F  # noqa: E402
import e5fb_emit_v1 as M  # noqa: E402

P = 48


def li(v):
    return M.li(v)


def cut(p, bd, bx, t, N, chunks):
    """skeleton term (python tuple) with chunk references"""
    n = F.count_leaves(t)
    if n <= N or t[0] == 'L':
        k = len(chunks)
        chunks.append((bx, t, n))
        return ('K', k, bx)
    if t[0] == 'S':
        _, i, m, a, b = t
        bl = F.setHi(bx, i, m); br = F.setLo(bx, i, m)
        return ('S', i, m, bx, cut(p, bd, bl, a, N, chunks), cut(p, bd, br, b, N, chunks))
    if t[0] == 'W':
        _, D2, ch = t
        nb = F.wcBox(p, bd, bx, D2)
        return ('W', D2, bx, nb, cut(p, bd, nb, ch, N, chunks))
    _, ld, ch = t
    G = F.prog(p, bd, bx, ld)
    nb = F.locBox(p, bx, G, F.comb(p, G, ld[17:21]))
    return ('C', ld, bx, nb, cut(p, bd, nb, ch, N, chunks))


def r_ft2(t):
    if t[0] == 'L':
        return '(.leaf %s)' % M.r_ld(t[1])
    if t[0] == 'S':
        _, i, m, a, b = t
        return '(.split %d %s %s %s)' % (i, M.li(m), r_ft2(a), r_ft2(b))
    if t[0] == 'W':
        _, D2, ch = t
        return '(.wc %d %s)' % (D2, r_ft2(ch))
    _, ld, ch = t
    return '(.loc %s %s)' % (M.r_ld(ld), r_ft2(ch))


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
    assert 5 * Rlo <= 2 * tl * 4096 <= 5 * Rhi
    cell80 = [Fr(c) * (1 << 80) for c in rec['cell']]
    assert all(c.denominator == 1 for c in cell80)
    xLo, xHi, yLo, yHi = [int(c) for c in cell80]
    a2, b2, a3, b3 = root[:4]
    assert a2 * (1 << 32) <= xLo and xHi <= b2 * (1 << 32) and a3 * (1 << 32) <= yLo and yHi <= b3 * (1 << 32)
    chunks = []
    sk = cut(P, bd, root, t, N, chunks)
    ns = 'HE5W.%s' % name
    d = os.path.join(src, 'HE5W')
    os.makedirs(d, exist_ok=True)
    hdr = ['set_option autoImplicit false', 'set_option maxRecDepth 200000', 'set_option maxHeartbeats 0', '']
    # data module
    L = ['import HpExt3.E5FaceDefsV2', ''] + hdr + ['namespace %s' % ns, '', 'open HpExt3.E5F', '',
         '/-- the integer data of %s at 2^48 (= HpExt3.E5FW.bdW %s) -/' % (name, ' '.join(li(v) for v in (Ucr, Uci, rU, u2r, u2i, ru2, u3r, u3i, ru3, Rlo, Rhi))),
         'def BDn : BD := %s' % M.r_bd(bd), '', 'end %s' % ns]
    open(os.path.join(d, '%s_D.lean' % name), 'w').write('\n'.join(L) + '\n')
    mods = ['%s_D' % ns]
    # pack consecutive chunks into modules of <= LB leaves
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
            L.append('theorem ck%03d : chkFT2 48 BDn %s %s = true := by decide +kernel' % (k, M.r_bx(bx), r_ft2(st)))
            L.append('')
            where[k] = '%s.ck%03d' % (mn, k)
        L.append('end %s' % mn)
        open(os.path.join(d, '%s_M%03d.lean' % (name, mi)), 'w').write('\n'.join(L) + '\n')
        mods.append(mn)
    # assembly
    B = 'HpB2WmmGlue.wmmBox %s (((2 * %s : Int) : ℝ) / (5 * HpureHRBoxAffBase.PR))' % (
        ' '.join(li(v) for v in (xl, xh, tl, th, Ucr, Uci, rU, u2r, u2i, ru2, u3r, u3i, ru3)), li(tl))
    bdw = 'HpExt3.E5FW.bdW %s %d %d' % (' '.join(li(v) for v in (Ucr, Uci, rU, u2r, u2i, ru2, u3r, u3i, ru3)), Rlo, Rhi)
    L = ['import HpExt3.E5FaceWmmV1', 'import HpExt3.E5FaceV2'] + ['import %s' % m for m in mods] + [''] + hdr + \
        ['noncomputable section', '', 'namespace %s' % ns, '',
         'open HpExt3.E5F HpExt3.E5F2 HpExt3.E5FW HpZ1.E5PieceV1 HpZ1.E5PieceNoFaceV2', '',
         'abbrev Bx : E5Box := %s' % B, '',
         'theorem bd_eq : %s = BDn := rfl' % bdw, '',
         'theorem rhom_lo : 5 * ((%d : ℕ) : Int) ≤ 2 * %s * 4096 := by decide' % (Rlo, li(tl)),
         'theorem rhom_hi : 2 * %s * 4096 ≤ 5 * ((%d : ℕ) : Int) := by decide' % (li(tl), Rhi), '',
         'theorem hl : BLink 48 Bx BDn := by',
         '  obtain ⟨r1, r2⟩ := rhom_link %s %d %d rhom_lo rhom_hi' % (li(tl), Rlo, Rhi),
         '  rw [← bd_eq]; exact blink_W %s _ %d %d r1 r2' % (' '.join(li(v) for v in (xl, xh, tl, th, Ucr, Uci, rU, u2r, u2i, ru2, u3r, u3i, ru3)), Rlo, Rhi), '']
    cnt = [0]

    def emit(node):
        """returns the name of a theorem `Cover 48 Bx <box>`"""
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
    L += ['',
          'theorem root_eq : rootBX BDn %s %s %s %s = %s := by decide' % (li(a2), li(b2), li(a3), li(b3), M.r_bx(root)), '',
          '/-- **E5NoFaceC on the cell of %s** (the `hNF` input of `E5PF.pf_wmm`). -/' % name,
          'theorem noFaceC : E5NoFaceC Bx (((%s : ℤ) : ℝ) / HpureTM3SoundV3.scR) (((%s : ℤ) : ℝ) / HpureTM3SoundV3.scR)' % (li(xLo), li(xHi)),
          '    (((%s : ℤ) : ℝ) / HpureTM3SoundV3.scR) (((%s : ℤ) : ℝ) / HpureTM3SoundV3.scR) := by' % (li(yLo), li(yHi)),
          '  have hC : Cover 48 Bx (rootBX (%s) %s %s %s %s) := by' % (bdw, li(a2), li(b2), li(a3), li(b3)),
          '    rw [bd_eq, root_eq]; exact %s' % top,
          '  exact noFaceC_wmm %s %d %d %s %s %s %s %s %s %s %s rhom_lo rhom_hi hC (by decide) (by decide) (by decide) (by decide)' % (
              ' '.join(li(v) for v in (xl, xh, tl, th, Ucr, Uci, rU, u2r, u2i, ru2, u3r, u3i, ru3)), Rlo, Rhi,
              li(a2), li(b2), li(a3), li(b3), li(xLo), li(xHi), li(yLo), li(yHi)),
          '', 'end %s' % ns, '', '#print axioms %s.noFaceC' % ns]
    open(os.path.join(d, '%s.lean' % name), 'w').write('\n'.join(L) + '\n')
    mods.append(ns)
    man = dict(name=name, p=P, leaves=F.count_leaves(t), chunks=len(chunks), packs=len(packs), skeleton=cnt[0], modules=mods,
               ints=dict(e5ints=rec['e5ints'], Rlo=Rlo, Rhi=Rhi, root=list(root), cell80=[xLo, xHi, yLo, yHi]),
               stats=dict(g.stats))
    json.dump(man, open(os.path.join(d, '%s.manifest.json' % name), 'w'), indent=1)
    print('%s leaves %d chunks %d skeleton %d modules %d' % (name, man['leaves'], len(chunks), cnt[0], len(mods)), flush=True)


if __name__ == '__main__':
    main()
