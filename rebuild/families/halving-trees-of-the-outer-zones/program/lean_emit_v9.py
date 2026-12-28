"""Prints the Lean files of one tree of the kind Z4M."""
import sys, os, pickle
sys.set_int_max_str_digits(0)


def rl(v):
    return '⟨%d, %d⟩' % (max(v, 0), max(-v, 0))


def blit(box):
    (C0, H0), (C1, H1), (C2, H2), (C3, H3), (C4, H4), (C5, H5) = box
    return '⟨%s, %s, %s, %s, %s, %s, %d, %d, %d, %d, %d, %d⟩' % (rl(C0), rl(C1), rl(C2), rl(C3), rl(C4), rl(C5), H0, H1, H2, H3, H4, H5)


def tcs(b):
    return 'true' if b else 'false'


def main():
    pkl, root, cpm = sys.argv[1], sys.argv[2], int(sys.argv[3])
    rootmode = sys.argv[4] if len(sys.argv) > 4 else 'cell'
    res = pickle.load(open(pkl, 'rb'))
    k, j = res['k'], res['j']
    chunks = res['chunks']
    bad = [c for c in chunks if c['reserved'] and not c.get('corner')]
    if bad:
        print('REFUSED: %d chunks contain pending (MOD / corner-placeholder) leaves' % len(bad)); sys.exit(3)
    pre = os.environ.get('PREFIX', 'H4BH1.E4L')
    ZF = os.environ.get('ZONEFN', 'HE2B.MF.mfOK6'); ZS = os.environ.get('ZONESOUND', 'HE2B.MF.mfOK6_sound')
    MF = os.environ.get('MODFN', 'H4BH1.ModDispV2.modD2'); MS = os.environ.get('MODSOUND', '(H4BH1.ModDispSoundV2.modD2_sound HE4B.cornS_sound)')
    ZMOD = os.environ.get('ZONEDEFMOD', 'HE2B.MF.DefsV6'); ZSMOD = os.environ.get('ZONESOUNDMOD', 'HE2B.MF.SoundV6')
    MMOD = os.environ.get('MODDEFMOD', 'H4BH1.ModDispV2'); MSMOD = os.environ.get('MODSOUNDMOD', 'H4BH1.ModDispSoundV2')
    HYP = os.environ.get('CELLHYP', '')
    Z4M = os.environ.get('Z4M', '0') == '1'
    CHK = ('chk7 %s %s HE2B.Z4M.outZC' if Z4M else 'chk7 %s %s H4BH1.NoModV1.noOut') % (ZF, MF)
    ns = '%s.C%d_%d' % (pre, k, j)
    d = os.path.join(root, *pre.split('.'), 'C%d_%d' % (k, j))
    os.makedirs(d, exist_ok=True)
    # groups in preorder: ('M', [chunks]) runs of normal chunks (<= cpm each), ('R', [corner chunk indices])
    groups = []; corner_list = []
    for c in chunks:
        if c.get('corner'):
            if groups and groups[-1][0] == 'R':
                groups[-1][1].append(len(corner_list))
            else:
                groups.append(('R', [len(corner_list)]))
            corner_list.append(c)
        else:
            if groups and groups[-1][0] == 'M' and len(groups[-1][1]) < cpm:
                groups[-1][1].append(c)
            else:
                groups.append(('M', [c]))
    mods = [g for g in groups if g[0] == 'M']
    # chunk modules
    mi = 0; gname = []
    for g in groups:
        if g[0] == 'R':
            gname.append(None); continue
        cs = g[1]
        L = ['import H4BH1.Chk7V1', 'import H4BH1.NoModV1'] + (['import HE2B.Z4M.OutCDefsV1'] if Z4M else []) + ['import %s' % ZMOD] + (['import %s' % MMOD] if MMOD != 'H4BH1.NoModV1' else []) + [
             '', 'set_option maxRecDepth 100000', 'set_option Elab.async false', 'set_option maxHeartbeats 0', '', 'namespace %s.M%d' % (ns, mi), '', 'open HE4B H4BH1.Chk7V1', '']
        for i, c in enumerate(cs):
            L.append('noncomputable def S%d : Nat := %d' % (i, c['stream']))
            L.append('theorem t%d : (%s %d [] %s %s S%d).1 = true := by decide +kernel' % (i, CHK, c['nodes'] + 1, blit(c['box']), tcs(c['tc']), i))
        L.append('def L : List (Bool × Box6) := [' + ', '.join('(%s, %s)' % (tcs(c['tc']), blit(c['box'])) for c in cs) + ']')
        L += ['', 'end %s.M%d' % (ns, mi), '']
        open(os.path.join(d, 'M%d.lean' % mi), 'w').write('\n'.join(L))
        gname.append(mi); mi += 1
    sk = res['skel']
    rootexpr = (('(HE2B.Z4M.zcellBox %d %d)' if Z4M else '(H4BH1.CoverV2.cellBox %d %d)') % (k, j)) if rootmode == 'cell' else blit(sk['root'])
    imps = ['import H4BH1.AssemblyV5', 'import HE4B.E4LeafSoundV1', 'import HE4BH2.CornSoundV1', 'import %s' % ZSMOD] + (['import %s' % MSMOD] if MSMOD else []) + \
           ['import %s.M%d' % (ns, m) for m in range(mi)]
    if Z4M:
        imps = imps + ['import H4BH1.Z4MGlueV1']
    L = imps + ['', 'set_option maxRecDepth 100000', 'set_option Elab.async false', 'set_option maxHeartbeats 0', '', 'namespace %s.Cell' % ns, '',
                'open HE4B H4BH1.AssemblyV1 H4BH1.AssemblyV3 H4BH1.AssemblyV4 H4BH1.Chk7V1' + (' H4BH1.Z4MGlueV1' if Z4M else ''), '']
    L.append('def CL : List (Bool × Box6) := [' + ', '.join('(%s, %s)' % (tcs(c['tc']), blit(c['box'])) for c in corner_list) + ']')
    leafok = 'HE4B.E4LeafSound.leafYF6_ok'
    gl = []; gp = []
    for gi, g in enumerate(groups):
        if g[0] == 'M':
            m = gname[gi]; cs = g[1]
            terms = [('chunkZ_of' if Z4M else 'chunk7_of') + ' %s %s %s %s %s %d %s %s %s.M%d.S%d %s.M%d.t%d' % (ZF, MF, leafok, ZS, MS, c['nodes'] + 1, blit(c['box']), tcs(c['tc']), ns, m, i, ns, m, i)
                     for i, c in enumerate(cs)]
            nest = 'trivial'
            for t in reversed(terms):
                nest = '⟨%s, %s⟩' % (t, nest)
            L.append('theorem allE%d%s : %s %s.M%d.L := %s' % (m, (' ' + HYP) if HYP else '', 'AllEmptyZ' if Z4M else 'AllEmpty', ns, m, nest))
            gl.append('%s.M%d.L' % (ns, m)); gp.append(('(allE%d hc)' % m) if HYP else ('allE%d' % m))
        else:
            idx = g[1]
            L.append('def R%d : List (Bool × Box6) := [' % gi + ', '.join('(%s, %s)' % (tcs(corner_list[i]['tc']), blit(corner_list[i]['box'])) for i in idx) + ']')
            terms = ['hcor' + '.2' * i + '.1' for i in idx]
            nest = 'trivial'
            for t in reversed(terms):
                nest = '⟨%s, %s⟩' % (t, nest)
            L.append('theorem allR%d (hcor : AllEmpty CL) : AllEmpty R%d := %s' % (gi, gi, nest))
            gl.append('R%d' % gi); gp.append('(allR%d hcor)' % gi)
    app = gl[-1]; proof = gp[-1]
    for i in range(len(gl) - 2, -1, -1):
        app = '%s ++ (%s)' % (gl[i], app)
        proof = ('allEmptyZ_append' if Z4M else 'allEmpty_append') + ' %s (%s)' % (gp[i], proof)
    L.append('noncomputable def SK : Nat := %d' % sk['stream'])
    L.append('theorem skel : (%s %d (%s) %s false SK).1 = true := by decide +kernel' % (CHK, sk['nodes'] + 1, app, rootexpr))
    L.append('theorem cell%s%s : %s %s :=' % ((' ' + HYP) if HYP else '', ' (hcor : AllEmpty CL)' if corner_list else '', 'HE2B.Z4M.ZEmpty' if Z4M else 'BoxEmptyC false', rootexpr))
    L.append('  ' + ('cellZ_of_skel' if Z4M else 'cell7_of_skel') + ' %s %s %s %s %s %d (%s) %s SK skel (%s)' % (ZF, MF, leafok, ZS, MS, sk['nodes'] + 1, app, rootexpr, proof))
    L += ['', 'end %s.Cell' % ns, '', '#print axioms %s.Cell.cell' % ns, '']
    open(os.path.join(d, 'Cell.lean.part'), 'w').write('\n'.join(L))
    os.replace(os.path.join(d, 'Cell.lean.part'), os.path.join(d, 'Cell.lean'))   # atomic: Cell.lean appears complete, after every M file
    print('wrote %s: %d chunk modules, %d chunks (%d corner EXT), %d leaves, skeleton %d nodes' % (
        d, mi, len(chunks), len(corner_list), res['leaves'], sk['nodes']))


if __name__ == '__main__':
    main()
