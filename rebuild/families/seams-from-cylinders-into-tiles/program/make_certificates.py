"""make_certificates.py MODULE OUT [DATA]: writes the text of MODULE = <family>.PSeamI.<seam>.F<n>, .T<n> or .G<n> below OUT.

A seam has a cylinder of boxes A_0, A_1, .. (chart Cmm, around one curve of solutions) that ends where a list of tiles begins. data/seams/<seam>.json.zst holds
  bulk    the number of the boxes A_j
  form    the order of operations in small linear systems (linear.py): 0 or 1, by the processor on which the seam was made
  s0, ds  the face s = s0 and the half width of the thin layer around it
  trees   for the boxes that do not go over into the tiles as a whole: [j, box, centre, weights, cuts]; box = middle and half width in x, Re q, Im q; centre and
          weights = the solution over the middle of A_j and the weights of its six unknowns (whole numbers over 2^80); cuts = the tree of cuts, read from the
          top: X, R or I halves the part along x, Re q or Im q (or cuts it at the number in brackets), a digit is a part that is not cut again; the digit
          says how often its outer radius is doubled, until the part fits to A_j.
Trees with at most four parts stand in T files, 40 parts a file; the parts of the larger ones stand in F files, 40 a file, and are put together in G files."""
import json
import os
import subprocess
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import numpy as np
import leaf
import linear
SC = leaf.SC
PER_FILE, LARGE, PER_GROUP = 40, 4, 400
AXIS = {'X': 'X', 'R': 'Re', 'I': 'Im'}
ARGS = 'sxT0 sxDstC sxSrcR sxXA sxXB sxS0 sxS0R sxSLo sxSHi'
FARGS = 'sxT0 %s sxDstC sxSrcR sxXA sxXB sxS0 sxS0R'
HEAD = ['set_option autoImplicit false', 'set_option Elab.async false', 'set_option maxHeartbeats 0', '', 'noncomputable section', '', 'namespace %s', '',
        'open Complex', 'open L8B.F1.Iv hiding I sq', 'open L8B.F1.Geo HpureTM3ProtoV3 HpureTM3SoundV3 HpureTM3CellBridgeV3 L8B.Persist',
        'open HpureDiagTM5V1 HpureDiagTM5SoundV1 HpureE5RescaledMasterV1',
        'open HpureDiag2DBridgeV1 HpureDiagAnchorDefsV1 HpureDiagAnchorSoundV1 HpureF7PersistBridge',
        'open HpureDiagFoldCylV1 HpureDiagFoldCylSoundV1 HpureDiagBandPersistV1',
        'open HpH1.BandNFV1 HpH1.FoldSeamV1 HpH1.FoldBandV1 HpureDiagShardsV1 HpureDiagSeamSplitV1 HpH1.FoldExitV1',
        'open HpLB4.PSeam.KrawOKV2 HpLB4.PSeam.FaceExitBandV3 HpLB4.PSeam.SelfExitV1 HpLB4.PSeam.SelfExitAsmV1',
        'open HpLB4.PSeam.TileCRV1 HpLB4.PSeam.SelfExitBridgeV1 HpLB4.PSeam.SelfExitAsmV2', '']


def parse(text):
    """the tree of cuts: a number (doublings) for a part, else (axis, place or None, lower half, upper half, parts below)"""
    place = 0

    def node():
        nonlocal place
        c = text[place]
        place += 1
        if c not in AXIS:
            return int(c, 36)
        at = None
        if text[place:place + 1] == '(':
            end = text.index(')', place)
            at = int(text[place + 1:end])
            place = end + 1
        lo = node()
        hi = node()
        return c, at, lo, hi, parts(lo) + parts(hi)
    t = node()
    assert place == len(text)
    return t


def parts(t):
    return 1 if isinstance(t, int) else t[4]


def halves(t, box):
    """the place of the cut and the two halves of the box"""
    k = {'X': 0, 'R': 4, 'I': 6}[t[0]]
    at = (box[k] + box[k + 1]) // 2 if t[1] is None else t[1]
    return at, box[:k + 1] + (at,) + box[k + 2:], box[:k] + (at,) + box[k + 1:]


def grow(t, first, box, seed, weights, sign, want, out):
    """the leaves of the parts first, first + 1, .. below t whose numbers are in want"""
    if want is not None and not any(first <= i < first + parts(t) for i in want):
        return
    if isinstance(t, int):
        B = leaf.make(sign, seed, box, weights)
        B.rt <<= t
        out[first] = B
        return
    at, lower, upper = halves(t, box)
    seed = leaf.centre(seed, box)
    grow(t[2], first, lower, seed, weights, sign, want, out)
    grow(t[3], first + parts(t[2]), upper, seed, weights, sign, want, out)


def leaves(S, tree, want=None):
    j, box, centre, weights, cuts = tree
    x, xh, r, rh, i, ih = box
    q = (x - xh, x + xh, S['s0'] - S['ds'], S['s0'] + S['ds'], r - rh, r + rh, i - ih, i + ih)
    seed = [complex(a / SC, b / SC) for a, b in centre]
    seed.insert(leaf.DC, complex(r / SC, i / SC))
    out = {}
    linear.FORM = S['form']
    grow(parse(cuts), 0, q, np.array(seed), [w / SC for w in weights], S['sign'], want, out)
    return out


def pair(c):
    return '{ re := %d, im := %d }' % (c[0], c[1])


def six(items):
    return '{ ' + ', '.join('v%d := %s' % (i, items[i]) for i in range(6)) + ' }'


def quadratic(q):
    return '{ ' + ', '.join('c%d := %s' % (i, pair(q.c[i])) for i in range(15)) + ', e := %d }' % q.e


def definitions(name, B):
    return ['noncomputable def %s_zp : Vec6 Quad4 :=' % name, six([quadratic(q) for q in B.zPred]), '',
            'noncomputable def %s_y6 : Mat6C80 :=' % name, six([six([pair(B.Y6[i][j]) for j in range(6)]) for i in range(6)]), '',
            'noncomputable def %s : FoldBoxCert :=' % name,
            '{ ch := DiagChart.%s, dr := %d, dc := %d,\n  xMid := %d, xHw := %d, sMid := %d, sHw := %d,' % (B.ch, B.dr, B.dc, B.xMid, B.xHw, B.sMid, B.sHw),
            '  qReMid := %d, qReHw := %d, qImMid := %d, qImHw := %d,\n  zPred := %s_zp,\n  Y6 := %s_y6,' % (B.qReMid, B.qReHw, B.qImMid, B.qImHw, name, name),
            '  rc := %d, rt := %d, sc := %s,\n  killKind := %d, needNZ := %s }' % (B.rc, B.rt, six([str(v) for v in B.sc]), B.killKind, 'true' if B.needNZ else 'false'), '']


def written(t, first, j, box):
    """the tree as a term, with the names of the leaves"""
    if isinstance(t, int):
        return '(FoldTree4.leaf f%d_%d)' % (j, first)
    at, lower, upper = halves(t, box)
    return '(FoldTree4.split%s (%d) %s %s)' % (AXIS[t[0]], at, written(t[2], first, j, lower), written(t[3], first + parts(t[2]), j, upper))


def put_together(t, first, j):
    if isinstance(t, int):
        return '(RC64CC6.X1715FoldCylCapV1.treeAll_leaf fo_%d_%d)' % (j, first)
    return '(RC64CC6.X1715FoldCylCapV1.treeAll_split%s %s %s)' % (AXIS[t[0]], put_together(t[2], first, j), put_together(t[3], first + parts(t[2]), j))


def groups(items, size, limit):
    """consecutive items until limit would be passed"""
    out, now, n = [], [], 0
    for x in items:
        if now and n + size(x) > limit:
            out.append(now)
            now, n = [], 0
        now.append(x)
        n += size(x)
    return out + [now] if now else out


class Seam:
    def __init__(self, S):
        self.S = S
        self.space = '%s.PSeamI.%s' % (S['family'], S['name'])
        self.cylinder = 'RC64CC6.X1715.Cyl.%s' % S['tag']
        self.tree = {t[0]: t for t in S['trees']}
        self.size = {t[0]: sum(c.isalnum() and c not in AXIS for c in strip(t[4])) for t in S['trees']}
        self.large = [j for j in range(S['bulk']) if self.size.get(j, 0) > LARGE]
        self.small = groups([j for j in range(S['bulk']) if self.size.get(j, 0) <= LARGE], lambda j: 1 + self.size.get(j, 0), PER_FILE)
        self.order = [(j, i) for j in self.large for i in range(self.size[j])]
        self.at = {}
        n = 0
        for j in self.large:
            self.at[j] = n
            n += self.size[j]
        self.joined = groups(self.large, lambda j: self.size[j], PER_GROUP)

    def head(self):
        return [x % self.space if '%s' in x else x for x in HEAD]

    def box_of(self, j):
        x, xh, r, rh, i, ih = self.tree[j][1]
        return x - xh, x + xh, self.S['s0'] - self.S['ds'], self.S['s0'] + self.S['ds'], r - rh, r + rh, i - ih, i + ih

    def close(self, L, shown):
        return '\n'.join(L + ['end %s' % self.space, ''] + ['#print axioms %s.%s' % (self.space, x) for x in shown] + [''])

    def F(self, n, made=None):
        part = self.order[n * PER_FILE:(n + 1) * PER_FILE]
        made = made or {}
        for j in sorted({j for j, i in part} - set(made)):
            made[j] = leaves(self.S, self.tree[j], {i for k, i in part if k == j})
        L = ['import %s.Base' % self.space, ''] + self.head()
        for j, i in part:
            L += definitions('f%d_%d' % (j, i), made[j][i])
            L += ['theorem fo_%d_%d : fineOkS %s f%d_%d = true := by decide +kernel' % (j, i, FARGS % ('%s.bk_%d' % (self.cylinder, j)), j, i), '']
        return self.close(L, ['fo_%d_%d' % x for x in part])

    def T(self, n, made=None):
        made = made or {}
        L = ['import %s.Base' % self.space, ''] + self.head()
        for j in self.small[n]:
            says = 'theorem lx_%d : LeafOkS %s %s.bk_%d := ' % (j, ARGS, self.cylinder, j)
            if j not in self.tree:
                L += [says + 'leafOkS_direct (by decide +kernel)', '']
                continue
            B = made.get(j) or leaves(self.S, self.tree[j])
            for i in range(self.size[j]):
                L += definitions('f%d_%d' % (j, i), B[i])
            L += ['noncomputable def tr_%d : FoldTree4 := %s' % (j, written(parse(self.tree[j][4]), 0, j, self.box_of(j))), '', says + 'leafOkS_tree tr_%d (by decide +kernel)' % j, '']
        return self.close(L, ['lx_%d' % j for j in self.small[n]])

    def G(self, n):
        part = self.joined[n]
        used = sorted({(self.at[j] + i) // PER_FILE for j in part for i in range(self.size[j])})
        L = ['import %s.F%d' % (self.space, k) for k in used] + [''] + self.head()
        for j in part:
            b = '%s.bk_%d' % (self.cylinder, j)
            t = parse(self.tree[j][4])
            ends = ' '.join('(%s.%s %s %s.%s)' % (b, m, s, b, h) for m, h in (('xMid', 'xHw'), ('qReMid', 'qReHw'), ('qImMid', 'qImHw')) for s in '-+')
            ends = ends.replace('.xHw) (%s.qReMid' % b, '.xHw) sxSLo sxSHi (%s.qReMid' % b)
            L += ['noncomputable def tr_%d : FoldTree4 := %s' % (j, written(t, 0, j, self.box_of(j))), '',
                  'theorem st_%d : checkFoldTreeStruct %s.ch %s.dc false %s tr_%d = true := by decide +kernel' % (j, b, b, ends, j), '',
                  'theorem ta_%d : (foldTreeLeaves tr_%d).all (fineOkS %s) = true :=' % (j, j, FARGS % b), '  ' + put_together(t, 0, j), '',
                  'theorem lx_%d : LeafOkS %s %s :=' % (j, ARGS, b),
                  '  leafOkS_tree tr_%d (exitTreeOkS_of_parts (by rfl) (by decide) (by decide) st_%d ta_%d)' % (j, j, j), '']
        return self.close(L, ['lx_%d' % j for j in part])


def strip(cuts):
    """the cuts without the places in brackets"""
    out, inside = [], False
    for c in cuts:
        if c == '(':
            inside = True
        elif c == ')':
            inside = False
        elif not inside:
            out.append(c)
    return ''.join(out)


def main():
    sys.setrecursionlimit(20000)
    module, out = sys.argv[1:3]
    data = sys.argv[3] if len(sys.argv) > 3 else os.path.join(HERE, '..', 'data')
    seam, last = module.split('.')[2:]
    S = json.loads(subprocess.run(['zstd', '-dcq', os.path.join(data, 'seams', seam + '.json.zst')], stdout=subprocess.PIPE, check=True).stdout)
    text = getattr(Seam(S), last[0])(int(last[1:]))
    path = os.path.join(out, *module.split('.')) + '.lean'
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, 'w', encoding='ascii') as f:
        f.write(text)


if __name__ == '__main__':
    main()
