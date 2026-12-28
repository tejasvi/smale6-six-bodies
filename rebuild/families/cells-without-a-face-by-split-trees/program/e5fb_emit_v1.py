"""e5fb_emit_v1: Lean term rendering for HpExt3.E5F data (BD / BX / LD / FT) from the e5fb_v10 twin,
plus a test-module writer.  usage: python3 -I e5fb_emit_v1.py TABLE NAME OUT.lean [p]"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import e5fb_v10 as F  # noqa: E402


def li(v):
    return '(%d)' % v if v < 0 else '%d' % v


def r_sq(s):
    return '⟨%s⟩' % ', '.join(li(v) for v in s)


def r_bd(bd):
    sW2, sW3, s02, s03, Rlo, Rhi = bd
    return '⟨%s, %s, %s, %s, %d, %d⟩' % (r_sq(sW2), r_sq(sW3), r_sq(s02), r_sq(s03), Rlo, Rhi)


def r_bx(bx):
    return '⟨%s⟩' % ', '.join(li(v) for v in bx)


def r_ld(ld):
    assert len(ld) == 23
    return '⟨%s⟩' % ', '.join(li(v) for v in ld)


def r_ft(t):
    if t[0] == 'L':
        return '(.leaf %s)' % r_ld(t[1])
    if t[0] == 'S':
        _, i, m, a, b = t
        return '(.split %d %s %s %s)' % (i, li(m), r_ft(a), r_ft(b))
    _, ld, ch = t
    return '(.loc %s %s)' % (r_ld(ld), r_ft(ch))


def first_leaves(p, bd, bx, t, out, nmax):
    """collect (box, ld) of the first nmax leaves (boxes as the checker sees them)"""
    if len(out) >= nmax:
        return
    if t[0] == 'L':
        out.append((bx, t[1]))
        return
    if t[0] == 'S':
        _, i, m, a, b = t
        first_leaves(p, bd, F.setHi(bx, i, m), a, out, nmax)
        first_leaves(p, bd, F.setLo(bx, i, m), b, out, nmax)
        return
    _, ld, ch = t
    G = F.prog(p, bd, bx, ld)
    nb = F.locBox(p, bx, G, F.comb(p, G, ld[17:21]))
    first_leaves(p, bd, nb, ch, out, nmax)


def main():
    table, name, out = sys.argv[1], sys.argv[2], sys.argv[3]
    p = int(sys.argv[4]) if len(sys.argv) > 4 else 48
    rec, bd, root, cen = F.load_box(table, name, p)
    g = F.Gen(p, bd, cen, maxnodes=200000)
    g.rootw = [max(root[2 * i + 1] - root[2 * i], 1) for i in range(6)]
    g.w3root = (root[9] - root[8]) * (root[11] - root[10])
    t = g.run(root)
    assert F.chkFT(p, bd, root, t)
    leaves = []
    first_leaves(p, bd, root, t, leaves, 400)
    # pick one leaf of each kind 3 / 4 and print a reference value
    L = ['import HpExt3.E5FaceDefsV1', '', 'set_option autoImplicit false', 'set_option maxRecDepth 100000', '',
         'namespace HpExt3.E5FTest', '', 'open HpExt3.E5F RGB1.SK2', '',
         'def P : ℕ := %d' % p, 'def BDt : BD := %s' % r_bd(bd), 'def ROOT : BX := %s' % r_bx(root), '']
    refs = []
    for kind in (3, 4, 2, 0, 1):
        for bx, ld in leaves:
            if ld[0] == kind:
                G = F.prog(p, bd, bx, ld)
                E = F.comb(p, G, ld[17:21])
                refs.append((kind, bx, ld, E[0], E[8], F.leafChk(p, bd, bx, ld)))
                break
    for j, (kind, bx, ld, e0, s4, ok) in enumerate(refs):
        L.append('def bx%d : BX := %s' % (j, r_bx(bx)))
        L.append('def ld%d : LD := %s' % (j, r_ld(ld)))
        L.append('-- python: kind %d leafChk %s  E.l0 = %s  E.s4 = %s' % (kind, ok, e0, s4))
        L.append('#eval leafChk P BDt bx%d ld%d' % (j, j))
        L.append('#eval (let E := combE P (prog P BDt bx%d ld%d) ld%d.c5a ld%d.c5b ld%d.c6a ld%d.c6b; (E.l0.a, E.l0.b, E.l0.r, E.s4.a, E.s4.b, E.s4.r))' % (j, j, j, j, j, j))
        L.append('')
    L.append('def TREE : FT := %s' % r_ft(t))
    L.append('#eval chkFT P BDt ROOT TREE')
    L.append('')
    # kernel timing on the first leaf of kind 3
    L.append('theorem k_leaf : leafChk P BDt bx0 ld0 = true := by decide +kernel')
    L.append('')
    L.append('end HpExt3.E5FTest')
    open(out, 'w').write('\n'.join(L) + '\n')
    print('wrote', out, 'leaves', F.count_leaves(t), 'refs', len(refs))


if __name__ == '__main__':
    main()
