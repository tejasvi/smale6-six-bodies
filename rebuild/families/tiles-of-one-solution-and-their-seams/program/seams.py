"""seams.py: the texts of the files SeamW.<run>.U..... and SeamW.<run>.P.....G, which join the tiles of one run into larger pieces

A piece is a binary tree over its tiles: `s` = two parts side by side in s, `g` = two parts side by side in sigma. At every node a point on the common edge
of two neighbouring tiles carries a certificate of its own: the solution there (Newton steps from the polynomial of the one tile) lies in both tiles, so
the two parts follow the same solution. data/seams holds the trees, which two tiles meet at a node, and the six radii; all else is computed here."""
import lzma, os
import numbers_c
import tiles as T
from settings import form_of

UNIT, CHUNK = 25, 25                                        # nodes in one file U; nodes above the files U in one theorem of a file P
CACHE = {}
TILES = {'A1E5e2': 'A1E5e', 'A1E6U': 'A1E6'}               # runs whose tiles stand under another name


class Node:
    __slots__ = ('s', 'L', 'R', 'k', 'cj', 'box', 'lv', 'n', 'at', 'rad')


def path(nd, i):
    """the way from a node to its leaf number i: false = first part, true = second part"""
    p = []
    while nd.k is None:
        n = len(nd.L.lv)
        p.append('false' if i < n else 'true')
        nd, i = (nd.L, i) if i < n else (nd.R, i - n)
    return '[%s]' % ', '.join(p)


def tree(words, radii, tl, last):
    """reads one tree: leaves as steps in the numbering of the tiles, c = the conjugate solution"""
    nd = Node()
    w = next(words)
    if w not in 'sg':
        nd.cj = w.endswith('c')
        last[0] += int(w.rstrip('c'))
        nd.k, nd.lv, nd.n, nd.box = last[0], [last[0]], 0, tl[last[0]].edges()
        return nd
    nd.k, nd.s = None, w == 's'
    nd.L, nd.R = tree(words, radii, tl, last), tree(words, radii, tl, last)
    i, j = next(words).split(',')
    nd.lv, nd.n, a, b = nd.L.lv + nd.R.lv, nd.L.n + nd.R.n + 1, nd.L.box, nd.R.box
    nd.box = [a[0], b[1], a[2], a[3]] if nd.s else [a[0], a[1], a[2], b[3]]
    r = next(radii)
    nd.at, nd.rad = (int(i), int(j)), None if r == '-' else r.split(' ')
    return nd


def load(run):
    """name of the file -> what it holds, in the order in which the files were numbered"""
    if run not in CACHE:
        with lzma.open(os.path.join(T.DATA, 'seams', run + '.xz'), 'rt') as f:
            trees, radii = f.read().split('\n#\n')
        tl, where = T.load(TILES.get(run, run)), {}
        for far in (False, True):
            for n, t in enumerate(t for t in tl if t.far == far):
                where[id(t)] = ('U' if far else 'B') + '%05d' % (n // 25), n % 25
        radii, files, count = iter(radii.strip().split('\n')), {}, [0]

        def unit(nd):
            files['U%05d' % count[0]] = nd
            count[0] += 1

        def parts(nd):
            """the largest parts in which every seam has its certificate"""
            if nd.k is not None:
                return [nd]
            a, b = parts(nd.L), parts(nd.R)
            return [nd] if nd.rad and len(a) == 1 and len(b) == 1 else a + b

        def units(nd):
            if nd.n <= UNIT:
                unit(nd)
            else:
                units(nd.L)
                units(nd.R)
        for line in trees.split('\n'):
            pid, line = line.split(' ', 1)
            P = parts(tree(iter(line.split(' ')), radii, tl, [0]))
            for q, nd in enumerate(P):
                units(nd)
                if nd.n > UNIT:
                    files['P%05d%sG' % (int(pid), '' if len(P) == 1 else 'abcdefghijklmnopqrstuvwxyz'[q] if q < 26 else 'z%d' % q)] = nd
        CACHE[run] = files, tl, where
    return CACHE[run]


# ---- the certificate at a point of an edge -----------------------------------------------------------------------------------------------------------
def point(nd, tl):
    i, j = nd.L.lv[nd.at[0]], nd.R.lv[nd.at[1]]
    a, b = tl[i].edges(), tl[j].edges()
    if nd.s:
        return i, j, nd.L.box[1], (max(a[2], b[2]) + min(a[3], b[3])) // 2
    return i, j, (max(a[0], b[0]) + min(a[1], b[1])) // 2, nd.L.box[3]


def certificate(nd, tl, cj, form):
    i, _, ps, pg = point(nd, tl)
    s0, s1, g0, g1 = tl[i].edges()
    a, b = (ps - (s0 + s1) // 2) / ((s1 - s0) // 2), (pg - (g0 + g1) // 2) / ((g1 - g0) // 2)
    x, Y = numbers_c.seam(T.numbers(tl[i])[0], a, b, cj, ps / T.ONE, pg / T.ONE, 1, form)
    return ps, pg, '(TM2LeafCert.mk 98 0 %s%s (Vec6Int.mk %s) (YPrec.const %s))' % (T.vec(x), (' ' + T.vec([(0, 0)] * 6)) * 5, ' '.join('(%s)' % r for r in nd.rad), T.mat(Y))


# ---- the texts ---------------------------------------------------------------------------------------------------------------------------------------
HEAD = 'set_option Elab.async false\nset_option autoImplicit false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\nnamespace %s\n\n'
OPEN = ('open Smale6AllMasses.C143NonReal.FastCheckV2\nopen Smale6AllMasses.C143NonReal.TM2CheckV1\nopen Smale6AllMasses.C143NonReal.TM2Sound\n'
        'open C143HRB1.SeamCheck C143HRB1.BandSeam C143HRB1.GlueTree C143HRB1.BandSeamU C143HRB1.U3Piece C143HRB1.U3GlueTree C143HRA1.U3 C143HRA1.SeamU3\n\n')
yes = lambda b: 'true' if b else 'false'


def text(run, name):
    files, tl, where = load(run)
    if name not in files:
        raise SystemExit('no such file: %s.%s' % (run, name))
    nd, ns = files[name], 'C143HRA1.SeamW.%s.%s' % (run, name)
    ref = lambda k: ('C143HRA1.%s.%s' % (TILES.get(run, run), where[id(tl[k])][0]), where[id(tl[k])][1])
    first = {}                                              # leaf -> its flag, for the certificates that start from it

    def flags(x):
        if x.k is not None:
            first[x.k] = x.cj
        else:
            flags(x.L)
            flags(x.R)
    flags(nd)
    form = form_of(run, True)
    if name[0] == 'U':
        def literal(x):
            if x.k is not None:
                return 'GTUW.leaf (wleafOf %s.tiles[%d]? %s) (%s)' % (*ref(x.k), yes(x.cj), ', '.join('(%d)' % v for v in x.box))
            a, b = literal(x.L), literal(x.R)
            ps, pg, c = certificate(x, tl, first[x.L.lv[x.at[0]]], form)
            return 'GTUW.node %s (%s)\n  (%s)\n  %s %s (%d) (%d) %s' % (yes(x.s), a, b, path(x.L, x.at[0]), path(x.R, x.at[1]), ps, pg, c)
        s = 'import C143HRA1.SeamU3CommonV1\n' + ''.join('import %s\n' % m for m in sorted({ref(k)[0] for k in nd.lv})) + '\n' + HEAD % ns + OPEN
        s += 'noncomputable def t : GTUW :=\n  ' + literal(nd) + '\n\ntheorem piece : PieceXW t.box t.leaves :=\n'
        s += '  GTUW.sound t (by decide +kernel) (forall_mem_of_allOKW (show AllOKW t.leaves from\n    ⟨'
        return s + ',\n    '.join(['wleafOK_leafOf _ %d (%s.all_ok %d (by decide))' % (ref(k)[1], ref(k)[0], ref(k)[1]) for k in nd.lv] + ['trivial']) + '⟩))\n\nend %s\n' % ns
    units, theorems = [], []
    above = lambda x: 0 if x.n <= UNIT else 1 + above(x.L) + above(x.R)

    def glue(x, top):
        """(term, box, list of leaves) of a part"""
        if x.n <= UNIT:
            m = 'C143HRA1.SeamW.%s.%s' % (run, names[id(x)])
            units.append(m)
            return m + '.piece', m + '.t.box', m + '.t.leaves'
        if not top and above(x) > CHUNK:
            term, box, lv = glue(x, True)
            theorems.append('theorem g%d : PieceXW (%s)\n    (%s) :=\n  %s' % (len(theorems), box, lv, term))
            return 'g%d' % (len(theorems) - 1), box, lv
        (ta, ba, la), (tb, bb, lb) = glue(x.L, False), glue(x.R, False)
        ps, pg, c = certificate(x, tl, first[x.L.lv[x.at[0]]], form)
        return ('(pieceXW_glue_idx %s %s %s (by decide +kernel) %d %d (%d) (%d)\n    %s (by decide +kernel))' % (yes(x.s), ta, tb, *x.at, ps, pg, c),
                'parentBox %s (%s) (%s)' % (yes(x.s), ba, bb), '(%s) ++ (%s)' % (la, lb))
    names = {id(x): n for n, x in files.items() if n[0] == 'U'}
    term, box, lv = glue(nd, True)
    theorems.append('theorem piece : PieceXW (%s)\n    (%s) :=\n  %s' % (box, lv, term))
    return ''.join('import %s\n' % u for u in units) + '\n' + HEAD % ns + OPEN + '\n'.join(theorems) + '\n\nend %s\n' % ns
