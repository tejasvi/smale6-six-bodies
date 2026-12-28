"""e5fb_emitw2pr_v1 = e5fb_emitw2p_v1 with an optional INDEPENDENT rhom: a row field "rr" sets
rhom = E5PF.rhomW rr = ((2 rr : Int) : R) / (5 PR) (twin bracket and Lean statement; the 13 box ints keep their tl), concluded by
HpExt3.E5FWR.noFaceC_wmmR. Without "rr" it is exactly e5fb_emitw2p_v1. Base text: e5fb_emitw2p_v1 (2026-12-11) = e5fb_emitw2_v1 (checker V2, wmmBox / noFaceC_wmm form) with a PARALLEL generator: the root cell is
first split at integer midpoints NX2 x NX3 times (x2, x3; powers of 2; the same 'S' nodes the generator itself makes, so the Lean skeleton
uses cover_split_lit as usual), every sub-box is generated in its own process (Gen with the ORIGINAL root widths), and the per-chunk exact
rechecks run in parallel too. Output files are identical in form to e5fb_emitw2_v1.
usage: python3 -I e5fb_emitw2p_v1.py TABLE NAME SRC N [LB] [maxnodes per sub-box] [NX2] [NX3] [NPROC]"""
import sys, os, json, math
from multiprocessing import Pool
from fractions import Fraction as Fr
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import e5fb_emitw2_v1 as W2  # noqa: E402  (sets E5_LARGE_T=1, E5_VC=0; F = e5fb_v15, M = e5fb_emit_v1)

F, M, li, P = W2.F, W2.M, W2.li, W2.P
G = {}


def init(bd, cen, root, maxn):
    G.update(bd=bd, cen=cen, root=root, maxn=maxn)


def gen_sub(bx):
    bd, cen, root, maxn = G['bd'], G['cen'], G['root'], G['maxn']
    g = F.Gen(P, bd, cen, maxnodes=maxn)
    g.rootw = [max(root[2 * i + 1] - root[2 * i], 1) for i in range(6)]
    g.w3root = (root[9] - root[8]) * (root[11] - root[10])
    t = g.run(bx)
    return t, g.fail, dict(g.stats)


def chk_chunk(arg):
    bx, st = arg
    return F.chkFT(P, G['bd'], bx, st)


def forced(bx, dims):
    """forced binary splits: dims = list of coordinate indices (one per halving); returns (skeleton, sub-boxes in order)"""
    if not dims:
        return ('X', bx), [bx]
    i = dims[0]
    m = (bx[2 * i] + bx[2 * i + 1]) // 2
    assert bx[2 * i] < m < bx[2 * i + 1]
    a, la = forced(F.setHi(bx, i, m), dims[1:])
    b, lb = forced(F.setLo(bx, i, m), dims[1:])
    return ('S', i, m, a, b), la + lb


def fill(sk, subs, it):
    if sk[0] == 'X':
        return subs[next(it)]
    _, i, m, a, b = sk
    ta = fill(a, subs, it)
    tb = fill(b, subs, it)
    return ('S', i, m, ta, tb)


def main():
    table, name, src, N = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4])
    LB = int(sys.argv[5]) if len(sys.argv) > 5 else 80
    maxn = int(sys.argv[6]) if len(sys.argv) > 6 else 1000000
    NX2 = int(sys.argv[7]) if len(sys.argv) > 7 else 2
    NX3 = int(sys.argv[8]) if len(sys.argv) > 8 else 4
    NPROC = int(sys.argv[9]) if len(sys.argv) > 9 else NX2 * NX3
    rec, bd, root, cen = F.load_box(table, name, P)
    rr = rec.get('rr', rec['e5ints'][2])
    if rr != rec['e5ints'][2]:
        rq = Fr(2 * rr, 5) * (1 << (P - 36))
        Rlo_, Rhi_ = math.floor(rq), math.ceil(rq)
        bd = (bd[0], bd[1], bd[2], bd[3], Rlo_, Rhi_)
        root = tuple(root[:4]) + (-Rhi_, Rhi_, -Rhi_, Rhi_) + tuple(root[8:])
    G.update(bd=bd, cen=cen, root=root, maxn=maxn)
    dims = []
    k = NX2
    while k > 1:
        dims.append(0); k //= 2
    k = NX3
    while k > 1:
        dims.append(1); k //= 2
    assert 2 ** dims.count(0) == NX2 and 2 ** dims.count(1) == NX3
    sk, boxes = forced(root, dims)
    with Pool(NPROC, initializer=init, initargs=(bd, cen, root, maxn)) as pool:
        res = pool.map(gen_sub, boxes, chunksize=1)
    fails = sum(r[1] for r in res)
    if fails:
        raise SystemExit('generator FAIL leaves: %d' % fails)
    stats = {}
    for r in res:
        for kk, v in r[2].items():
            stats[kk] = stats.get(kk, 0) + v
    stats['FORCED_SPLITS'] = len(boxes) - 1
    t = fill(sk, [r[0] for r in res], iter(range(len(res))))
    xl, xh, tl, th, Ucr, Uci, rU, u2r, u2i, ru2, u3r, u3i, ru3 = rec['e5ints']
    Rlo, Rhi = bd[4], bd[5]
    assert 5 * Rlo <= 2 * rr * 4096 <= 5 * Rhi
    cell80 = [Fr(c) * (1 << 80) for c in rec['cell']]
    assert all(c.denominator == 1 for c in cell80)
    xLo, xHi, yLo, yHi = [int(c) for c in cell80]
    a2, b2, a3, b3 = root[:4]
    assert a2 * (1 << 32) <= xLo and xHi <= b2 * (1 << 32) and a3 * (1 << 32) <= yLo and yHi <= b3 * (1 << 32)
    chunks = []
    skel = W2.cut(P, bd, root, t, N, chunks)
    with Pool(NPROC, initializer=init, initargs=(bd, cen, root, maxn)) as pool:
        ok = pool.map(chk_chunk, [(bx, st) for (bx, st, n) in chunks], chunksize=8)
    assert all(ok), 'python recheck failed on %d chunks' % ok.count(False)
    ns = 'HE5W.%s' % name
    d = os.path.join(src, 'HE5W')
    os.makedirs(d, exist_ok=True)
    hdr = ['set_option autoImplicit false', 'set_option maxRecDepth 200000', 'set_option maxHeartbeats 0', '']
    L = ['import HpExt3.E5FaceDefsV2', ''] + hdr + ['namespace %s' % ns, '', 'open HpExt3.E5F', '',
         '/-- the integer data of %s at 2^48 (= HpExt3.E5FW.bdW %s) -/' % (name, ' '.join(li(v) for v in (Ucr, Uci, rU, u2r, u2i, ru2, u3r, u3i, ru3, Rlo, Rhi))),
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
            L.append('-- chunk %d: %d leaves' % (k, n))
            L.append('theorem ck%03d : chkFT2 48 BDn %s %s = true := by decide +kernel' % (k, M.r_bx(bx), W2.r_ft2(st)))
            L.append('')
            where[k] = '%s.ck%03d' % (mn, k)
        L.append('end %s' % mn)
        open(os.path.join(d, '%s_M%03d.lean' % (name, mi)), 'w').write('\n'.join(L) + '\n')
        mods.append(mn)
    B = 'HpB2WmmGlue.wmmBox %s (((2 * %s : Int) : ℝ) / (5 * HpureHRBoxAffBase.PR))' % (
        ' '.join(li(v) for v in (xl, xh, tl, th, Ucr, Uci, rU, u2r, u2i, ru2, u3r, u3i, ru3)), li(rr))
    bdw = 'HpExt3.E5FW.bdW %s %d %d' % (' '.join(li(v) for v in (Ucr, Uci, rU, u2r, u2i, ru2, u3r, u3i, ru3)), Rlo, Rhi)
    L = ['import HpExt3.E5FaceWmmV1', 'import HpExt3.E5FaceWmmRV1', 'import HpExt3.E5FaceV2'] + ['import %s' % m for m in mods] + [''] + hdr + \
        ['noncomputable section', '', 'namespace %s' % ns, '',
         'open HpExt3.E5F HpExt3.E5F2 HpExt3.E5FW HpExt3.E5FWR HpZ1.E5PieceV1 HpZ1.E5PieceNoFaceV2', '',
         'abbrev Bx : E5Box := %s' % B, '',
         'theorem bd_eq : %s = BDn := rfl' % bdw, '',
         'theorem rhom_lo : 5 * ((%d : ℕ) : Int) ≤ 2 * %s * 4096 := by decide' % (Rlo, li(rr)),
         'theorem rhom_hi : 2 * %s * 4096 ≤ 5 * ((%d : ℕ) : Int) := by decide' % (li(rr), Rhi), '',
         'theorem hl : BLink 48 Bx BDn := by',
         '  obtain ⟨r1, r2⟩ := rhom_link %s %d %d rhom_lo rhom_hi' % (li(rr), Rlo, Rhi),
         '  rw [← bd_eq]; exact blink_W %s _ %d %d r1 r2' % (' '.join(li(v) for v in (xl, xh, tl, th, Ucr, Uci, rU, u2r, u2i, ru2, u3r, u3i, ru3)), Rlo, Rhi), '']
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

    top = emit(skel)
    L += ['',
          'theorem root_eq : rootBX BDn %s %s %s %s = %s := by decide' % (li(a2), li(b2), li(a3), li(b3), M.r_bx(root)), '',
          '/-- **E5NoFaceC on the cell of %s** (the `hNF` input of `E5PF.pf_wmm`). -/' % name,
          'theorem noFaceC : E5NoFaceC Bx (((%s : ℤ) : ℝ) / HpureTM3SoundV3.scR) (((%s : ℤ) : ℝ) / HpureTM3SoundV3.scR)' % (li(xLo), li(xHi)),
          '    (((%s : ℤ) : ℝ) / HpureTM3SoundV3.scR) (((%s : ℤ) : ℝ) / HpureTM3SoundV3.scR) := by' % (li(yLo), li(yHi)),
          '  have hC : Cover 48 Bx (rootBX (%s) %s %s %s %s) := by' % (bdw, li(a2), li(b2), li(a3), li(b3)),
          '    rw [bd_eq, root_eq]; exact %s' % top,
          '  exact noFaceC_wmmR %s %s %d %d %s %s %s %s %s %s %s %s rhom_lo rhom_hi hC (by decide) (by decide) (by decide) (by decide)' % (
              ' '.join(li(v) for v in (xl, xh, tl, th, Ucr, Uci, rU, u2r, u2i, ru2, u3r, u3i, ru3)), li(rr), Rlo, Rhi,
              li(a2), li(b2), li(a3), li(b3), li(xLo), li(xHi), li(yLo), li(yHi)),
          '', 'end %s' % ns, '', '#print axioms %s.noFaceC' % ns]
    open(os.path.join(d, '%s.lean' % name), 'w').write('\n'.join(L) + '\n')
    mods.append(ns)
    man = dict(name=name, p=P, leaves=F.count_leaves(t), chunks=len(chunks), packs=len(packs), skeleton=cnt[0], modules=mods,
               ints=dict(e5ints=rec['e5ints'], Rlo=Rlo, Rhi=Rhi, root=list(root), cell80=[xLo, xHi, yLo, yHi]),
               stats=stats, forced=dict(NX2=NX2, NX3=NX3), rr=rr)
    json.dump(man, open(os.path.join(d, '%s.manifest.json' % name), 'w'), indent=1)
    print('%s leaves %d chunks %d skeleton %d modules %d' % (name, man['leaves'], len(chunks), cnt[0], len(mods)), flush=True)


if __name__ == '__main__':
    main()
