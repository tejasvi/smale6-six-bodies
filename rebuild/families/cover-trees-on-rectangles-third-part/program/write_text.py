"""Writes the Lean texts of the cover trees on rectangles, third part.

    python3 -I -B write_text.py MODULE OUT               -> OUT/<path of the module>.lean
    python3 -I -B write_text.py all OUT [PART PARTS]     -> every text, or one of PARTS equal shares (PART from 0 to PARTS - 1)
    python3 -I -B write_text.py --sums PART PARTS        -> nothing is written; module TAB SHA-256 of the texts of that share
    python3 -I -B write_text.py --list                   -> the names of all modules

A rectangle (window) in two parameters is cut into cells; a cell gets a tree for each of six or seven cones; the trees go into files of at most 4
certificates (cone e3) or 120 (the others; a few cells have other numbers), one file joins the trees of a cell, one the cells of a rectangle.  data/cells.tsv.xz has the cells and the shape
of every tree: L a certificate, X and T a cut in x2 or t = x3 - x2.  The certificates themselves are computed from the box of a leaf (cones.py).
Every text is held against the first 8 digits of its SHA-256 in the tables; if one differs, a line says so and the exit code is 3."""
import hashlib
import json
import lzma
import os
import re
import sys
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import cones as C  # noqa: E402

DATA = os.path.join(os.path.dirname(HERE), 'data')
CONE = {c[0]: c for c in C.CONES}
ORDER = ['t8a', 't8b', 'dp7', 'e5', 'e1', 'e2', 'e3']
# three ways to evaluate a tree of the cone e3: import, proof.  In the tables 0, 1, 2 name them; 3, 4, 5 are the same ways where the other matrix of the fit
# was in use (cones.py: use)
E3 = [(None, 'by decide +kernel'), ('HrTwE3_v1', 'HrTwE3.ok (by decide +kernel)'), ('S3AFW_E3FastV1', 'S3AFW.cover_ok (by decide +kernel)')]
# the option maxRecDepth stands at the top of a joining file (T) or before each theorem (M)
TOP = {'T': ['set_option maxRecDepth 100000'], 'M': []}
EACH = {'T': [], 'M': ['set_option maxRecDepth 100000 in']}


def q(v):
    return '(%d/%d : ℚ)' % (v.numerator, v.denominator)


def table(name):
    with lzma.open(os.path.join(DATA, name), 'rt', encoding='utf-8', newline='\n') as f:
        for l in f:
            if l[0] != '#':
                yield l.rstrip('\n').split('\t')


def data(name):
    with lzma.open(os.path.join(DATA, name), 'rt', encoding='utf-8', newline='') as f:
        return json.load(f)


def cell_of(a):
    """a line of cells.tsv.xz: module, box (x2 from, to, x3 from, to), number of its frame, ways of its e3 files (one digit for all, or one for each),
    certificates per file (cone e3 / the others, 0: as many as one tree may have), shapes of the trees, sums"""
    return a[0], tuple(Fr(v) for v in a[1:5]), int(a[5]), a[6], tuple(map(int, a[7].split('/'))), {c: s for c, s in zip(ORDER, a[8:15]) if s != '-'}, a[15]


def cells():
    return map(cell_of, table('cells.tsv.xz'))


def rectangles():
    """module, kind (W a window, B bands), what the comment calls it or the shape of the bands, box, place of the option or name of the test, sum"""
    for a in table('rectangles.tsv.xz'):
        yield a[0], a[1], a[2], tuple(Fr(v) for v in a[3:7]), a[7], a[8]


def corners(box):
    x0, x1, y0, y1 = box
    return C.frac_to_i80(x0), C.frac_to_i80(x1), C.frac_to_i80(y0 - x1), C.frac_to_i80(y1 - x0)


def tree_of(shape, x0, x1, t0, t1):
    """the tree with this shape over a box; the certificates are left open"""
    s = iter(shape)

    def rec(x0, x1, t0, t1):
        k, x, t = next(s), (x0 + x1) // 2, (t0 + t1) // 2
        if k == 'L':
            return dict(type='leaf', x2c=x, hw2=(x1 - x0) // 2, tc=t, hwt=(t1 - t0) // 2)
        if k == 'X':
            return dict(type='splitX', xMid=x, left=rec(x0, x, t0, t1), right=rec(x, x1, t0, t1))
        return dict(type='splitT', tMid=t, bot=rec(x0, x1, t0, t), top=rec(x0, x1, t, t1))
    return rec(x0, x1, t0, t1)


def certify(n, fn):
    if n['type'] == 'leaf':
        if 'w' not in n:
            n['w'] = fn(n['x2c'], n['hw2'], n['tc'], n['hwt'])
            if n['w'] is None:
                raise SystemExit('no certificate')
    else:
        for k in ('left', 'right', 'bot', 'top'):
            if k in n:
                certify(n[k], fn)


def files_of(cone, subs, share):
    """how the trees of a cone are shared out to files"""
    group, out, cur, n = share[0] if cone == 'e3' else share[1] or CONE[cone][4], [], [], 0
    for sid, sub in enumerate(subs):
        if cur and n + sub[5] > group:
            out.append(cur)
            cur, n = [], 0
        cur.append((sid,) + sub)
        n += sub[5]
    return out + [cur] if cur else out


def tree_text(module, cone, part, way):
    _, fn, kind, check, _ = CONE[cone]
    way = int(way) if cone == 'e3' else 0
    fast, proof = E3[way % 3]
    C.use(1 + way // 3)
    L = ['import HpureHRParDefs_v1'] + (['import ' + fast] if fast else []) + ['', 'set_option Elab.async false', '', 'noncomputable section', '',
         'namespace %s' % module, 'open L8B.F1.Geo HpureTM3ProtoV3 HpureHRParDefsV1', '']
    for sid, sub, x0, x1, t0, t1, _ in part:
        certify(sub, fn)
        body = []
        expr = C.emit_flat_tree(body, 's%d' % sid, cone, kind, sub, [0])
        L += ['noncomputable ' + l if l.startswith('def ') else l for l in body]
        L.append('noncomputable def tr_%d : HRParTree %s := %s' % (sid, kind, expr))
        L.append('theorem tr_%d_ok : tr_%d.checkCover %s (%d) (%d) (%d) (%d) = true := %s' % (sid, sid, check, x0, x1, t0, t1, proof))
        L.append('')
    L.append('end %s' % module)
    return '\n'.join(L) + '\n'


def joined(cone, sk, at):
    """the whole tree of a cone out of its parts: the definition and the proof"""
    if sk['type'] == 'sub':
        m = '%s.tr_%d' % (at[cone, sk['sid']], sk['sid'])
        return m, m + '_ok'
    if sk['type'] == 'splitX':
        (dl, pl), (dr, pr) = joined(cone, sk['left'], at), joined(cone, sk['right'], at)
        return '(HRParTree.splitX (%d) %s %s)' % (sk['xMid'], dl, dr), '(hrParCover_splitX (by decide) (by decide) %s %s)' % (pl, pr)
    (dl, pl), (dr, pr) = joined(cone, sk['bot'], at), joined(cone, sk['top'], at)
    return '(HRParTree.splitT (%d) %s %s)' % (sk['tMid'], dl, dr), '(hrParCover_splitT (by decide) (by decide) %s %s)' % (pl, pr)


def marks_of_cell(module, box, skeleton, at):
    """what stands in the frame of a cell at its marks"""
    k, mods = corners(box), list(dict.fromkeys(at.values()))
    r = {'M': module, 'IMPORTS SORTED': '\n'.join('import ' + m for m in sorted(mods)), 'IMPORTS': '\n'.join('import ' + m for m in mods),
         'CORNERS': '(%d) (%d) (%d) (%d)' % k, 'LIMITS': 'xLo := %d, xHi := %d, tLo := %d, tHi := %d' % k, 'BOX': ' '.join(q(v) for v in box)}
    for cone in skeleton:
        r['TREE ' + cone], r['PROOF ' + cone] = joined(cone, skeleton[cone], at)
    return r


def cell_text(frame, module, box, skeleton, at):
    r = marks_of_cell(module, box, skeleton, at)
    return re.sub('@([A-Z]+(?: [A-Za-z0-9]+)?)@', lambda x: r[x.group(1)], frame)


def parts_of_cell(module, box, share, shapes):
    """the files of a cell: name, cone, its trees; and what the joining file needs"""
    k, skeleton, at, parts = corners(box), {}, {}, []
    for cone in ORDER:
        if cone in shapes:
            subs = []
            skeleton[cone] = C.split_subtrees(tree_of(shapes[cone], *k), *k, share[0] if cone == 'e3' else CONE[cone][4], subs)
            for j, part in enumerate(files_of(cone, subs, share)):
                m = '%s_%s_s%03d' % (module, cone, j)
                parts.append((m, cone, part))
                at.update({(cone, p[0]): m for p in part})
    return parts, skeleton, at


def texts_of_cell(frames, module, box, frame, ways, share, shapes, only=None):
    """module, text of the files of one cell"""
    parts, skeleton, at = parts_of_cell(module, box, share, shapes)
    for m, cone, part in parts:
        if only is None or m == only:
            yield m, tree_text(m, cone, part, (ways if len(ways) == 1 else ways[int(m[-3:])]) if cone == 'e3' else '0')
    if only is None or module == only:
        yield module, cell_text(frames[frame], module, box, skeleton, at)


def names_of_cell(module, box, share, shapes):
    return [p[0] for p in parts_of_cell(module, box, share, shapes)[0]] + [module]


def window_text(module, label, box, place, own):
    """a rectangle cut in both directions; own: number and box of its cells"""
    x0, x1, y0, y1 = box
    at = {b: '%s_c%d' % (module, i) for i, b in own}

    def build(x0, x1, y0, y1):
        if (x0, x1, y0, y1) in at:
            return '(%s.leaf U)' % at[x0, x1, y0, y1]
        if (x1 - x0) * 4 > y1 - y0:
            m = (x0 + x1) / 2
            return '(H2CellHRMix.hrOut_split_x %s %s %s)' % (q(m), build(x0, m, y0, y1), build(m, x1, y0, y1))
        m = (y0 + y1) / 2
        return '(H2CellHRMix.hrOut_split_y %s %s %s)' % (q(m), build(x0, x1, y0, m), build(x0, x1, m, y1))
    e = (q(x0), q(x1), q(y0), q(y1))
    L = ['import %s_c%d' % (module, i) for i, _ in own] + ['', 'set_option autoImplicit false'] + TOP[place] + ['set_option Elab.async false', '',
         '/-! %s (hpH2E3h1, gen_purewin_shard_v3): pure hR window on the box %s = (H2CellHRMix.QBox %s %s %s %s), %d cells (each H2WallLeaf.hrOut_box_pure in its' % (
             (module, label) + e + (len(own),)),
         'cell module, cone sub-trees in shard modules), glued by H2CellHRMix.hrOut_split_x / _y. Same statement as gen_winbatch\'s pure windows. -/', '',
         'noncomputable section', '', 'namespace %s' % module, ''] + EACH[place] + [
         'theorem hR_window (h1 : ℝ) (hh1 : 0 < h1) (U : Set ((ℝ × ℝ) × (Fin 7 → ℂ)))',
         '    : H2CellHRMix.HROut (H2CellHRMix.QBox %s %s %s %s) U :=' % e, '  %s' % build(x0, x1, y0, y1), '', 'end %s' % module, '', 'end', '',
         '#print axioms %s.hR_window' % module, '']
    return '\n'.join(L)


# bands: the cone that is left out -> library, ending of the names
BANDS = {'e1': ('H2E1MixStrip', ''), 'e2': ('H2E2MixHR', 'E'), 'e3': ('H2E3MixHR', 'E3')}


def bands_text(module, shape, box, left_out, own):
    """a rectangle cut in x2 only, into bands; shape: L a band, S a cut; own: number and box of the bands"""
    lib, e = BANDS[left_out]
    s, at = iter(shape), iter(own)

    def build():
        if next(s) == 'L':
            i, b = next(at)
            m = '%s_b%d' % (module, i)
            return '(BandTree%s.leaf %s.cert)' % (e, m), '(bandLeaf%s_ok (by decide) (by decide) (by decide) (by decide) %s.cert_ok)' % (e, m), b[1]
        dl, pl, x = build()
        dr, pr, end = build()
        return '(BandTree%s.split (%d) %s %s)' % (e, C.frac_to_i80(x), dl, dr), '(bandSplit%s_ok (by decide) (by decide) %s %s)' % (e, pl, pr), end
    d, p, _ = build()
    k = tuple(C.frac_to_i80(v) for v in box)
    L = ['import %sV1' % lib] + ['import %s_b%d' % (module, i) for i, _ in own] + ['', 'set_option Elab.async false', '', 'noncomputable section', '',
         'namespace %s' % module, 'open %s' % lib, '', '/-- six-cone bands (%s skipped) over [%s, %s] x [%s, %s] -/' % ((left_out,) + box),
         'noncomputable def bt : BandTree%s := %s' % (e, d), '', 'theorem bt_ok : checkBands%s (%d) (%d) bt (%d) (%d) = true :=' % (e, k[2], k[3], k[0], k[1]),
         '  %s' % p, '', 'end %s' % module, '']
    return '\n'.join(L)


# in the frames of the older files, which hold all trees of a rectangle at once: a mark (name of the certificates, 1 or 2 for the matrix of the fit, shape), the
# line of the tree with @@ in place of the tree, and the line of its theorem (at most three other lines between them), from which the box is read
TREE = re.compile(r'@TREE (\S+) (\d) ([LXT]+)@\n((?:noncomputable )?)def (\S+) : HRParTree (\w+) := @@\n'
                  r'((?:(?!theorem |def |noncomputable ).*\n){0,3}theorem \S+ : (?:\S+\.checkCover \w+|HRParTree\.checkCover \w+ \S+) \((-?\d+)\) \((-?\d+)\) \((-?\d+)\) \((-?\d+)\))')
OF_KIND = {c[2]: c for c in C.CONES}


def block(name, matrix, shape, word, tree, kind, rest, *k):
    """the certificates of a tree, the tree, and what follows up to the box in its theorem"""
    cone, fn = OF_KIND[kind][:2]
    C.use(int(matrix))
    n, body = tree_of(shape, *map(int, k)), []
    certify(n, fn)
    expr = C.emit_flat_tree(body, name, cone, kind, n, [0])
    return '\n'.join([word + l for l in body] + ['%sdef %s : HRParTree %s := %s' % (word, tree, kind, expr), rest])


def older_text(frame):
    return TREE.sub(lambda m: block(*m.groups()), frame)


def rectangle_text(module, kind, word, box, how, own):
    return window_text(module, word, box, how, own) if kind == 'W' else bands_text(module, word, box, how, own)


def sha(t):
    return hashlib.sha256(t.encode()).hexdigest()


def texts(wanted):
    """module, text, first digits of its sum; wanted(kind, number, name) says for a cell, a rectangle or an older file whether it is asked for"""
    frames, boxes, R = data('frames.xz'), {}, [r for n, r in enumerate(rectangles()) if wanted('rectangle', n, r[0])]
    need = {r[0] for r in R}
    for n, a in enumerate(table('cells.tsv.xz')):
        w = re.fullmatch(r'(.*)_[bc](\d+)', a[0])
        if w and w.group(1) in need:
            boxes.setdefault(w.group(1), []).append((int(w.group(2)), cell_of(a)[1]))
        if wanted('cell', n, a[0]):
            m, box, frame, ways, share, shapes, sums = cell_of(a)
            s = {p: sums[8 * j:8 * j + 8] for j, p in enumerate(names_of_cell(m, box, share, shapes))}
            for p, t in texts_of_cell(frames, m, box, frame, ways, share, shapes, wanted.only):
                yield p, t, s[p]
    for m, kind, word, box, how, s in R:
        yield m, rectangle_text(m, kind, word, box, how, sorted(boxes[m])), s
    file, read = None, None
    for n, (m, f, s) in enumerate(table('older.tsv.xz')):
        if wanted('older', n, m):
            if f != file:
                file, read = f, data(os.path.join('older', f + '.xz'))
            yield m, older_text(read[m]), s


class Share:
    """one of several equal shares"""
    only = None

    def __init__(self, part, parts):
        self.part, self.parts = int(part), int(parts)

    def __call__(self, kind, n, name):
        return n % self.parts == self.part


class One:
    """one module"""
    def __init__(self, module):
        w = re.fullmatch(r'(.*)_(?:%s)_s\d+' % '|'.join(ORDER), module)
        self.only, self.cell = module, w.group(1) if w else module

    def __call__(self, kind, n, name):
        return name == (self.cell if kind == 'cell' else self.only)


def main(a):
    if a == ['--list']:
        for c in cells():
            print('\n'.join(names_of_cell(c[0], c[1], c[4], c[5])))
        print('\n'.join([r[0] for r in rectangles()] + [r[0] for r in table('older.tsv.xz')]))
        return 0
    if a[0] == '--sums':
        for m, t, _ in texts(Share(a[1], a[2])):
            print(m, sha(t), sep='\t', flush=True)
        return 0
    out, n, bad = a[1], 0, 0
    for m, t, s in texts(Share(*(a[2:] or (0, 1))) if a[0] == 'all' else One(a[0])):
        path = os.path.join(out, *m.split('.')) + '.lean'
        os.makedirs(os.path.dirname(path), exist_ok=True)
        aside = '%s.part%d' % (path, os.getpid())          # under a name of its own first, then renamed in one step
        with open(aside, 'w', encoding='utf-8', newline='\n') as f:
            f.write(t)
        os.replace(aside, path)
        n += 1
        if sha(t)[:8] != s:
            bad += 1
            print('other last digits than the published text: ' + m, file=sys.stderr)
    if n == 0:
        sys.exit('no such module')
    return 3 if bad else 0


if __name__ == '__main__':
    if len(sys.argv) not in (2, 3, 4, 5) or sys.argv[1:] == ['--help'] or (len(sys.argv) == 2 and sys.argv[1] != '--list'):
        sys.exit(__doc__)
    sys.exit(main(sys.argv[1:]))
