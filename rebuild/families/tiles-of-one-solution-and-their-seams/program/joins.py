"""joins.py: the texts of the files G7H4TSeam.<run>.U....., P.....G and P.....G.C....: tiles of the first chart joined into larger pieces

The same way as in seams.py, for the runs of the first chart. The tiles stand in the files B..... of C143HRA1 or in M....., S....., T..... of C143HRLO1H1. A leaf of a
tree may use only a part of its tile. data/joins holds the trees: a line for a piece (its name or -, the number of its first file U, the tree), then the radii of all seams.
A leaf: a step in the numbering of the tiles (those of data/tiles, behind them those of data/boxes), c = the conjugate solution, behind a colon what its box differs from
the box of the tile. A seam: which leaf of either side, behind a colon what its point differs from the middle of the common edge. At its end the box from which the start
value is taken, where the tile was widened later: * = as in the file M or B, + = as in the file S."""
import lzma, os
import numbers_c
import tiles as T
from seams import HEAD, path, yes
from settings import form_of

UNIT, CHUNK = 25, 25                                        # nodes in one file U; nodes above the files U in one theorem of a file P
CACHE = {}
WIDE = {}                                                   # tile -> its corners in the file S
OPEN = ('open Smale6AllMasses.C143NonReal.FastCheckV2\nopen Smale6AllMasses.C143NonReal.TM2CheckV1\nopen Smale6AllMasses.C143NonReal.TM2Sound\n'
        'open C143HRB1.SeamCheck C143HRB1.BandSeam C143HRB1.GlueTree C143HRB1.BandSeamU C143HRB1.GlueTreeU G7H4TSeam\n\n')


class Node:
    __slots__ = ('s', 'L', 'R', 'k', 'cj', 'box', 'lv', 'n', 'at', 'off', 'rad', 'base')


def numbering(run):
    """for every tile: (module, place in it, the tile with the numbers, its corners there)"""
    if run not in CACHE:
        tl, D, near = T.load(run), [], 0
        for t in tl:
            if t.far:
                D.append(None)
            elif t.place is None:
                D.append(('C143HRA1.%s.B%05d' % (run, near // 25), near % 25, t, t.edges()))
                near += 1
            else:
                D.append(('C143HRLO1H1.%s.M%05d' % (run, t.place // 25), t.place % 25, t, t.edges()))
        if os.path.exists(os.path.join(T.DATA, 'boxes', run + '.xz')):
            for f, L in sorted(T.boxes(run).items()):
                D += [('C143HRLO1H1.%s.%s' % (run, f), q, tl[k], c) for q, (k, c) in enumerate(L)]
                if f[0] == 'S':
                    WIDE.update({id(tl[k]): c for k, c in L})
        CACHE[run] = D
    return CACHE[run]


def tree(words, radii, D, last):
    nd = Node()
    w = next(words)
    if w not in 'sg':
        w, _, d = w.partition(':')
        nd.cj = w.endswith('c')
        last[0] += int(w.rstrip('c'))
        nd.k, nd.n, nd.lv, nd.box = last[0], 0, [nd], D[last[0]][3]
        if d:
            nd.box = [x + int(v or 0) for x, v in zip(nd.box, d.split(','))]
        return nd
    nd.k, nd.s = None, w == 's'
    nd.L, nd.R = tree(words, radii, D, last), tree(words, radii, D, last)
    w = next(words)
    nd.base = w[-1] if w[-1] in '*+' else ''
    w, _, d = w.rstrip('*+').partition(':')
    nd.at, nd.off = tuple(map(int, w.split(','))), tuple(map(int, d.split(','))) if d else (0, 0)
    nd.lv, nd.n, a, b = nd.L.lv + nd.R.lv, nd.L.n + nd.R.n + 1, nd.L.box, nd.R.box
    nd.box, nd.rad = [a[0], b[1], a[2], a[3]] if nd.s else [a[0], a[1], a[2], b[3]], next(radii).split(' ')
    return nd


def load(run):
    """name of the file -> the part of a tree that it holds"""
    if ('files', run) not in CACHE:
        with lzma.open(os.path.join(T.DATA, 'joins', run + '.xz'), 'rt') as f:
            trees, radii = f.read().split('\n#\n')
        D, radii, files, count = numbering(run), iter(radii.strip().split('\n')), {}, [0]

        def units(nd):
            if nd.n <= UNIT:
                files['U%05d' % count[0]] = nd
                count[0] += 1
            else:
                units(nd.L)
                units(nd.R)
        for line in trees.split('\n'):
            name, count[0], line = line.split(' ', 2)
            count[0] = int(count[0])
            nd = tree(iter(line.split(' ')), radii, D, [0])
            units(nd)
            if name != '-':
                files[name] = nd
                for k in range(above_chunks(nd, True)):
                    files['%s.C%04d' % (name, k)] = nd
        CACHE['files', run] = files
    return CACHE['files', run]


def above(nd):
    return 0 if nd.n <= UNIT else 1 + above(nd.L) + above(nd.R)


def above_chunks(nd, top=False):
    """how many parts of a tree get a file of their own"""
    if nd.n <= UNIT:
        return 0
    return above_chunks(nd.L) + above_chunks(nd.R) + (not top and above(nd) > CHUNK)


# ---- the certificate at a point of an edge -----------------------------------------------------------------------------------------------------------
def point(nd):
    a, b = nd.L.lv[nd.at[0]].box, nd.R.lv[nd.at[1]].box
    p = (nd.L.box[1], (max(a[2], b[2]) + min(a[3], b[3])) // 2) if nd.s else ((max(a[0], b[0]) + min(a[1], b[1])) // 2, nd.L.box[3])
    return p[0] + nd.off[0], p[1] + nd.off[1]


def certificate(nd, D, form):
    leaf = nd.L.lv[nd.at[0]]
    (ps, pg), (_, _, t, c) = point(nd), D[leaf.k]
    s0, s1, g0, g1 = {'': c, '*': t.edges(), '+': WIDE.get(id(t))}[nd.base]
    a, b = (ps - (s0 + s1) // 2) / ((s1 - s0) // 2), (pg - (g0 + g1) // 2) / ((g1 - g0) // 2)
    x, Y = numbers_c.seam(T.numbers(t)[0], a, b, leaf.cj, ps / T.ONE, pg / T.ONE, 0, form)
    return ps, pg, '(TM2LeafCert.mk 97 0 %s%s (Vec6Int.mk %s) (YPrec.const %s))' % (T.vec(x), (' ' + T.vec([(0, 0)] * 6)) * 5, ' '.join('(%s)' % r for r in nd.rad), T.mat(Y))


# ---- the texts ---------------------------------------------------------------------------------------------------------------------------------------
def text(run, name):
    files, D = load(run), numbering(run)
    if name not in files:
        raise SystemExit('no such file: G7H4TSeam.%s.%s' % (run, name))
    nd, home, form = files[name], 'G7H4TSeam.%s.' % run, form_of(run, True)
    ref = lambda x: D[x.k][:2]
    if name[0] == 'U':
        def literal(x):
            if x.k is not None:
                return 'GTU.leaf (leafOf %s.tiles[%d]? %s) (%s)' % (*ref(x), yes(x.cj), ', '.join('(%d)' % v for v in x.box))
            a, b = literal(x.L), literal(x.R)
            return 'GTU.node %s (%s)\n  (%s)\n  %s %s (%d) (%d) %s' % (yes(x.s), a, b, path(x.L, x.at[0]), path(x.R, x.at[1]), *certificate(x, D, form))
        s = 'import G7H4TSeam.CommonV1\n' + ''.join('import %s\n' % m for m in sorted({ref(x)[0] for x in nd.lv})) + '\n' + HEAD % (home + name) + OPEN
        s += 'noncomputable def t : GTU :=\n  ' + literal(nd) + '\n\ntheorem piece : PieceXU t.box t.leaves :=\n'
        s += '  GTU.sound t (by decide +kernel) (forall_mem_of_allOK (show AllOK t.leaves from\n    ⟨'
        return s + ',\n    '.join(['bleafOK_leafOf _ %d _ (%s.all_ok %d (by decide))' % (ref(x)[1], ref(x)[0], ref(x)[1]) for x in nd.lv] + ['trivial']) + '⟩))\n\nend %s\n' % (home + name)
    part, _, chunk = name.partition('.')
    want = int(chunk[1:]) if chunk else None
    number = {id(x): n for n, x in files.items() if n[0] == 'U'}
    chunks, made = [0], {}

    def glue(x, top, uses):
        """(term, box, list of leaves) of a part; a part with a file of its own is written there and only named here"""
        if x.n <= UNIT:
            m = home + number[id(x)]
            uses.append(m)
            return m + '.piece', m + '.t.box', m + '.t.leaves'
        if not top and above(x) > CHUNK:
            own = []
            term, box, lv = glue(x, True, own)
            m = '%s%s.C%04d' % (home, part, chunks[0])
            made[chunks[0]] = own, 'theorem g : PieceXU (%s)\n    (%s) :=\n  %s' % (box, lv, term)
            chunks[0] += 1
            uses.append(m)
            return m + '.g', box, lv
        (ta, ba, la), (tb, bb, lb) = glue(x.L, False, uses), glue(x.R, False, uses)
        seam.append(x)
        return ('(pieceXU_glue_idx %s %s %s (by decide +kernel) %d %d @%d@ (by decide +kernel))' % (yes(x.s), ta, tb, *x.at, len(seam) - 1),
                'parentBox %s (%s) (%s)' % (yes(x.s), ba, bb), '(%s) ++ (%s)' % (la, lb))
    seam, uses = [], []
    term, box, lv = glue(nd, True, uses)
    theorem = 'theorem piece : PieceXU (%s)\n    (%s) :=\n  %s' % (box, lv, term)
    if want is not None:
        uses, theorem = made[want]
    marks = [int(x) for x in theorem.split('@')[1::2]]     # only the certificates of this file are computed
    for q in marks:
        theorem = theorem.replace('@%d@' % q, '(%d) (%d)\n    %s' % certificate(seam[q], D, form))
    return ''.join('import %s\n' % u for u in uses) + '\n' + HEAD % (home + name) + OPEN + theorem + '\n\nend %s\n' % (home + name)
