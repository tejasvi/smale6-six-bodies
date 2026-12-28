"""Prints the Lean files of one tree of the kind ZL."""
import sys, os, pickle
sys.set_int_max_str_digits(0)


def rl(v):
    return '⟨%d, %d⟩' % (max(v, 0), max(-v, 0))


def blit(box):
    (C0, H0), (C1, H1), (C2, H2), (C3, H3), (C4, H4), (C5, H5) = box
    return '⟨%s, %s, %s, %s, %s, %s, %d, %d, %d, %d, %d, %d⟩' % (rl(C0), rl(C1), rl(C2), rl(C3), rl(C4), rl(C5), H0, H1, H2, H3, H4, H5)


def tcs(b):
    return 'true' if b else 'false'


PN, PD, CN, CD, RN, RD = (int(os.environ.get(v, d)) for v, d in (('ZPN', '37'), ('ZPD', '36'), ('ZCN', '15'), ('ZCD', '1'), ('ZRN', '33'), ('ZRD', '1')))
H3 = int(float(os.environ.get('ZH3', '33')))
PAR = '%d %d %d %d %d %d' % (PN, PD, CN, CD, RN, RD)
CHK = 'chk8 H4BH1.ZoneOrV1.zoneOr H4BH1.ModDispV2.modD2 (H4BH1.ZLOutV1.zlOut %s)' % PAR
SIDE = '(by decide) (by decide) (by decide) (by decide)'


def main():
    pkl, root, cpm = sys.argv[1], sys.argv[2], int(sys.argv[3])
    rootmode = sys.argv[4] if len(sys.argv) > 4 else 'cell'
    res = pickle.load(open(pkl, 'rb'))
    k, j = res['k'], res['j']
    if res.get('unresolved', 0):
        print('REFUSED: %d unresolved boxes' % res['unresolved']); sys.exit(3)
    chunks = res['chunks']
    bad = [c for c in chunks if c['reserved'] or c.get('corner')]
    if bad:
        print('REFUSED: %d chunks contain pending leaves' % len(bad)); sys.exit(3)
    pre = os.environ.get('PREFIX', 'H4BH1.ZL')
    ns = '%s.C%d_%d' % (pre, k, j)
    d = os.path.join(root, *pre.split('.'), 'C%d_%d' % (k, j))
    os.makedirs(d, exist_ok=True)
    groups = []
    for c in chunks:
        if groups and len(groups[-1]) < cpm:
            groups[-1].append(c)
        else:
            groups.append([c])
    for mi, cs in enumerate(groups):
        L = ['import H4BH1.Chk8V1', 'import H4BH1.ZLOutV1', 'import H4BH1.ZoneOrV1', 'import H4BH1.ModDispV2', '',
             'set_option maxRecDepth 100000', 'set_option Elab.async false', 'set_option maxHeartbeats 0', '',
             'namespace %s.M%d' % (ns, mi), '', 'open HE4B H4BH1.Chk8V1', '']
        for i, c in enumerate(cs):
            L.append('noncomputable def S%d : Nat := %d' % (i, c['stream']))
            L.append('theorem t%d : (%s %d [] %s %s S%d).1 = true := by decide +kernel' % (i, CHK, c['nodes'] + 1, blit(c['box']), tcs(c['tc']), i))
        L.append('def L : List (Bool × Box6) := [' + ', '.join('(%s, %s)' % (tcs(c['tc']), blit(c['box'])) for c in cs) + ']')
        L += ['', 'end %s.M%d' % (ns, mi), '']
        open(os.path.join(d, 'M%d.lean' % mi), 'w').write('\n'.join(L))
    sk = res['skel']
    rootexpr = '(H4BH1.ZLCellV1.zlCell %d %d %d)' % (k, j, H3) if rootmode == 'cell' else blit(sk['root'])
    imps = ['import H4BH1.ZLGlueV1', 'import H4BH1.ZLCellV1'] + ['import %s.M%d' % (ns, mi) for mi in range(len(groups))]
    L = imps + ['', 'set_option maxRecDepth 100000', 'set_option Elab.async false', 'set_option maxHeartbeats 0', '',
                'namespace %s.Cell' % ns, '', 'open HE4B H4BH1.Chk8V1 H4BH1.ZLGlueV1', '']
    gl = []; gp = []
    for mi, cs in enumerate(groups):
        terms = ['chunkL_of %s %s %d %s %s %s.M%d.S%d %s.M%d.t%d' % (PAR, SIDE, c['nodes'] + 1, blit(c['box']), tcs(c['tc']), ns, mi, i, ns, mi, i)
                 for i, c in enumerate(cs)]
        nest = 'trivial'
        for t in reversed(terms):
            nest = '⟨%s, %s⟩' % (t, nest)
        L.append('theorem allE%d : AllEmptyL %s %s.M%d.L := %s' % (mi, PAR, ns, mi, nest))
        gl.append('%s.M%d.L' % (ns, mi)); gp.append('allE%d' % mi)
    app = gl[-1]; proof = gp[-1]
    for i in range(len(gl) - 2, -1, -1):
        app = '%s ++ (%s)' % (gl[i], app)
        proof = 'allEmptyL_append %s %s (%s)' % (PAR, gp[i], proof)
    L.append('noncomputable def SK : Nat := %d' % sk['stream'])
    L.append('theorem skel : (%s %d (%s) %s false SK).1 = true := by decide +kernel' % (CHK, sk['nodes'] + 1, app, rootexpr))
    L.append('theorem cell : H4BH1.Chk7SoundV1.BoxEmptyP (H4BH1.ZLOutSoundV1.PL %s) false %s :=' % (PAR, rootexpr))
    L.append('  cellL_of_skel %s %s %d (%s) %s SK skel (%s)' % (PAR, SIDE, sk['nodes'] + 1, app, rootexpr, proof))
    L += ['', 'end %s.Cell' % ns, '', '#print axioms %s.Cell.cell' % ns, '']
    open(os.path.join(d, 'Cell.lean.part'), 'w').write('\n'.join(L))
    os.replace(os.path.join(d, 'Cell.lean.part'), os.path.join(d, 'Cell.lean'))
    print('wrote %s: %d chunk modules, %d chunks, %d leaves, skeleton %d nodes' % (d, len(groups), len(chunks), res['leaves'], sk['nodes']))


if __name__ == '__main__':
    main()
