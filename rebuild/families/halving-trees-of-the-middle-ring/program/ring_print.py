"""ring_print.py TREE OUT CHUNKS KIND: prints the Lean texts of one searched tree below the folder OUT: M<i>.lean (up to CHUNKS chunk theorems each) and Cell.lean.
KIND is the package (R462H.Z4FB, Z4FC, Z4FD or Z4FE); RING_BK is the factor of the tube. Z4FD uses the ring with the larger inner radius (names with a 3)."""
import os, pickle, sys
sys.set_int_max_str_digits(0)
rl = lambda v: '⟨%d, %d⟩' % (max(v, 0), max(-v, 0))
tf = lambda b: 'true' if b else 'false'


def lit(box):
    return '⟨%s, %d, %d, %d, %d, %d, %d⟩' % ((', '.join(rl(c) for c, h in box),) + tuple(h for c, h in box))


def nested(terms):
    s = 'trivial'
    for t in reversed(terms):
        s = '⟨%s, %s⟩' % (t, s)
    return s


def main():
    res = pickle.load(open(sys.argv[1], 'rb')); out, cpm, pre = sys.argv[2], int(sys.argv[3]), sys.argv[4]; K = int(os.environ['RING_BK'])
    k, j, chunks, sk = res['k'], res['j'], res['chunks'], res['skel']; q = '3' if pre.endswith('D') else ''; v = 3 if q else 2
    if any(c['reserved'] or c.get('corner') for c in chunks):
        sys.exit('a chunk holds a box that is not closed')
    zone, mod = 'HE2B.MF.mfOK6', 'H4BH1.ModDispV1.modD'; chk = 'chk7 %s %s (R462H.Z4F.outBand%sKC %d)' % (zone, mod, q, K)
    ok = "%s %s %d (by norm_num) HE4B.E4LeafSound.leafYF6_ok HE2B.MF.mfOK6_sound (H4BH1.AssemblyV5.modD_sound' HE4B.cornS_sound)" % (zone, mod, K)
    ns = '%s.C%d_%d' % (pre, k, j); d = os.path.join(out, *ns.split('.')); os.makedirs(d, exist_ok=True)
    parts = [chunks[i:i + cpm] for i in range(0, len(chunks), cpm)]; pair = lambda c: '(%s, %s)' % (tf(c['tc']), lit(c['box']))
    for m, cs in enumerate(parts):
        L = ['import H4BH1.Chk7V1', 'import H4BH1.NoModV1', 'import R462H.Z4F.BandOutDefsV%d' % v, 'import HE2B.MF.DefsV6', 'import H4BH1.ModDispV1',
             '', 'set_option maxRecDepth 100000', 'set_option Elab.async false', '', 'namespace %s.M%d' % (ns, m), '', 'open HE4B H4BH1.Chk7V1', '']
        for i, c in enumerate(cs):
            L += ['noncomputable def S%d : Nat := %d' % (i, c['stream']), 'theorem t%d : (%s %d [] %s %s S%d).1 = true := by decide +kernel' % (i, chk, c['nodes'] + 1, lit(c['box']), tf(c['tc']), i)]
        L += ['def L : List (Bool × Box6) := [' + ', '.join(map(pair, cs)) + ']', '', 'end %s.M%d' % (ns, m), '']
        open(os.path.join(d, 'M%d.lean' % m), 'w', encoding='utf-8').write('\n'.join(L))
    L = ['import R462H.Z4F.BandAssemblyV%d' % v, 'import HE4B.E4LeafSoundV1', 'import HE4BH2.CornSoundV1', 'import HE2B.MF.SoundV6'] + ['import %s.M%d' % (ns, m) for m in range(len(parts))] + [
        '', 'set_option maxRecDepth 100000', 'set_option Elab.async false', '', 'namespace %s.Cell' % ns, '', 'open HE4B H4BH1.Chk7V1 R462H.Z4F', '', 'def CL : List (Bool × Box6) := []']
    for m, cs in enumerate(parts):
        L.append('theorem allE%d : AllEmptyB%sK %d %s.M%d.L := %s' % (m, q, K, ns, m, nested(['chunkB%sK_of %s %d %s %s %s.M%d.S%d %s.M%d.t%d' % (q, ok, c['nodes'] + 1, lit(c['box']), tf(c['tc']), ns, m, i, ns, m, i) for i, c in enumerate(cs)])))
    app, proof = '%s.M%d.L' % (ns, len(parts) - 1), 'allE%d' % (len(parts) - 1)
    for m in range(len(parts) - 2, -1, -1):
        app = '%s.M%d.L ++ (%s)' % (ns, m, app); proof = 'allEmptyB%sK_append %d allE%d (%s)' % (q, K, m, proof)
    root = '(R462H.Z4F.bandBox %d %d)' % (k, j)
    L += ['noncomputable def SK : Nat := %d' % sk['stream'], 'theorem skel : (%s %d (%s) %s false SK).1 = true := by decide +kernel' % (chk, sk['nodes'] + 1, app, root),
          'theorem cell : H4BH1.Chk7SoundV1.BoxEmptyP (PBand%sK %d) false %s :=' % (q, K, root), '  cellB%sK_of_skel %s %d (%s) %s SK skel (%s)' % (q, ok, sk['nodes'] + 1, app, root, proof),
          '', 'end %s.Cell' % ns, '', '#print axioms %s.Cell.cell' % ns, '']
    open(os.path.join(d, 'Cell.lean'), 'w', encoding='utf-8').write('\n'.join(L))


main()
