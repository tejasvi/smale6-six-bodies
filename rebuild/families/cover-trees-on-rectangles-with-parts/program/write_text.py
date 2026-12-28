"""Writes the Lean texts of the cover trees on 59 rectangles (modules H2CMXe3r4_*).

    python3 -I -B write_text.py MODULE OUT       -> OUT/MODULE.lean
    python3 -I -B write_text.py --many NAMES OUT -> the texts of all modules of the file NAMES (one a line), LANES cells side by side
    python3 -I -B write_text.py --names          -> all names

A rectangle (window) in two parameters is cut into cells; a cell gets a tree for each of seven cones; the trees go into files, one file joins the trees of
a cell, one the cells of a rectangle.  data/windows.tsv has the rectangles, data/cells.tsv.xz the cells and the shape of every tree: L a certificate, X
and T a cut in x2 or t.  The certificates themselves are computed from the box of a leaf (cones.py).

Trees of the same cone and cell stand together in a file, at most 120 certificates.  For the cone e3 this turned out too much for the kernel in one go, so
these files were divided later into parts _p<number> of at most 6 certificates; the file itself then takes its theorems over from the parts.  The files in
data/not_parted.txt had been compiled before and stand undivided."""
import hashlib
import lzma
import os
import re
import sys
from fractions import Fraction as Fr
from multiprocessing import Pool

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import cones as C  # noqa: E402

DATA = os.path.join(os.path.dirname(HERE), 'data')
CONE = {c[0]: c for c in C.CONES}
ORDER = ['t8a', 't8b', 'dp7', 'e5', 'e1', 'e2', 'e3']
OPENS = 'open L8B.F1.Iv L8B.F1.Geo HpureTM3ProtoV3 HpureHRParDefsV1 H2HRPar6b H2WallLeaf'
FILE, PART = 120, 6                                                   # certificates in a file, and in a part of a file of the cone e3


def q(v):
    return '(%d/%d : ℚ)' % (v.numerator, v.denominator)


def lines(name):
    with (lzma.open if name.endswith('.xz') else open)(os.path.join(DATA, name), 'rt', encoding='utf-8') as f:
        return [l.rstrip('\n') for l in f if l[0] != '#']


HEAD = dict(l.split('\t', 1) for l in lines('heads.tsv'))
WINDOW = {}                                                           # module -> name of the box in the head, the box
for _l in lines('windows.tsv'):
    _a = _l.split('\t')
    WINDOW[_a[0]] = (_a[1], tuple(Fr(v) for v in _a[2:6]))
WHOLE = set(lines('not_parted.txt'))


def cells():
    for l in lines('cells.tsv.xz'):
        a = l.split('\t')
        yield a[0], int(a[1]), tuple(Fr(v) for v in a[2:6]), dict(zip(ORDER, a[6:13]))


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


def shape_of(n):
    if n['type'] == 'leaf':
        return 'L'
    return 'X' + shape_of(n['left']) + shape_of(n['right']) if n['type'] == 'splitX' else 'T' + shape_of(n['bot']) + shape_of(n['top'])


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


def shared(subs, group):
    """neighbours together, at most `group` certificates (one tree alone may have more)"""
    out, cur, n = [], [], 0
    for sub in subs:
        if cur and n + sub[-1] > group:
            out.append(cur)
            cur, n = [], 0
        cur.append(sub)
        n += sub[-1]
    return out + [cur] if cur else out


def tree_text(module, cone, part):
    _, fn, kind, check, _ = CONE[cone]
    L = ['import HpureHRParDefs_v1', '', 'set_option Elab.async false', '', 'noncomputable section', '',
         'namespace %s' % module, 'open L8B.F1.Geo HpureTM3ProtoV3 HpureHRParDefsV1', '']
    for sid, sub, x0, x1, t0, t1, _ in part:
        certify(sub, fn)
        body = []
        expr = C.emit_flat_tree(body, 's%d' % sid, cone, kind, sub, [0])
        L += ['noncomputable ' + l if l.startswith('def ') else l for l in body]
        L.append('noncomputable def tr_%d : HRParTree %s := %s' % (sid, kind, expr))
        L.append('theorem tr_%d_ok : tr_%d.checkCover %s (%d) (%d) (%d) (%d) = true := by decide +kernel' % (sid, sid, check, x0, x1, t0, t1))
        L.append('')
    L.append('end %s' % module)
    return '\n'.join(L) + '\n'


def parted_text(module, cone, parts):
    """the same names as in an undivided file, each taken over from the part that has it"""
    _, _, kind, check, _ = CONE[cone]
    L = [HEAD['parted']] + ['import %s' % p for p, _ in parts] + ['', 'set_option Elab.async false', '', 'noncomputable section', '',
         'namespace %s' % module, 'open L8B.F1.Geo HpureTM3ProtoV3 HpureHRParDefsV1', '']
    for p, part in parts:
        for sid, _, x0, x1, t0, t1, _ in part:
            L.append('noncomputable abbrev tr_%d : HRParTree %s := %s.tr_%d' % (sid, kind, p, sid))
            L.append('theorem tr_%d_ok : tr_%d.checkCover %s (%d) (%d) (%d) (%d) = true := %s.tr_%d_ok' % (sid, sid, check, x0, x1, t0, t1, p, sid))
    return '\n'.join(L + ['', 'end %s' % module, ''])


def joined(cone, sk, at):
    if sk['type'] == 'sub':
        m = '%s.tr_%d' % (at[cone, sk['sid']], sk['sid'])
        return m, m + '_ok'
    if sk['type'] == 'splitX':
        (dl, pl), (dr, pr) = joined(cone, sk['left'], at), joined(cone, sk['right'], at)
        return '(HRParTree.splitX (%d) %s %s)' % (sk['xMid'], dl, dr), '(hrParCover_splitX (by decide) (by decide) %s %s)' % (pl, pr)
    (dl, pl), (dr, pr) = joined(cone, sk['bot'], at), joined(cone, sk['top'], at)
    return '(HRParTree.splitT (%d) %s %s)' % (sk['tMid'], dl, dr), '(hrParCover_splitT (by decide) (by decide) %s %s)' % (pl, pr)


def cell_text(module, box, skeleton, at):
    x0, x1, y0, y1 = box
    k = corners(box)
    L = ['import H2WallLeafV14'] + ['import %s' % m for m in sorted(set(at.values()))] + ['', 'set_option autoImplicit false', 'set_option maxRecDepth 100000',
         'set_option Elab.async false', '', 'noncomputable section', '', 'namespace %s' % module, OPENS, '']
    for cone in ORDER:
        d, p = joined(cone, skeleton[cone], at)
        L += ['noncomputable def %s_tree : HRParTree %s := %s' % (cone, CONE[cone][2], d),
              'theorem %s_ok : %s_tree.checkCover %s (%d) (%d) (%d) (%d) = true :=' % ((cone, cone, CONE[cone][3]) + k), '  %s' % p, '']
    s = '(by simp only [cert, HpureTM3SoundV3.scR, L8B.F1.Iv.SC]; norm_num)'
    L += ['noncomputable def cert : ParBand7Cert :=',
          '  { xLo := %d, xHi := %d, tLo := %d, tHi := %d, %s }' % (k + (', '.join('%s := %s_tree' % (c, c) for c in ORDER),)),
          'theorem cert_ok : checkPB7 cert = true :=', '  pb7_of_parts cert (by decide) %s' % ' '.join('%s_ok' % c for c in ORDER), '',
          'theorem leaf (U : Set ((ℝ × ℝ) × (Fin 7 → ℂ))) : H2CellHRMix.HROut (H2CellHRMix.QBox %s %s %s %s) U :=' % (q(x0), q(x1), q(y0), q(y1)),
          '  H2WallLeaf.hrOut_box_pure cert cert_ok (by norm_num) %s %s %s %s U' % (s, s, s, s), '', 'end %s' % module, '']
    return '\n'.join(L)


def texts_of_cell(window, i, box, shapes, only=None):
    """module, text of the files of one cell (or of the modules in `only`)"""
    module = '%s_c%d' % (window, i)
    k, skeleton, at = corners(box), {}, {}
    for cone in ORDER:
        subs = []
        skeleton[cone] = C.split_subtrees(tree_of(shapes[cone], *k), *k, CONE[cone][4], subs)
        subs = [(sid,) + s for sid, s in enumerate(subs)]
        for j, part in enumerate(shared(subs, FILE)):
            m = '%s_%s_s%03d' % (module, cone, j)
            at.update({(cone, p[0]): m for p in part})
            small = [('%s_p%02d' % (m, n), p) for n, p in enumerate(shared(part, PART))]
            if cone == 'e3' and len(small) > 1 and m not in WHOLE:
                for p, own in small:
                    if only is None or p in only:
                        yield p, tree_text(p, cone, own)
                if only is None or m in only:
                    yield m, parted_text(m, cone, small)
            elif only is None or m in only:
                yield m, tree_text(m, cone, part)
    if only is None or module in only:
        yield module, cell_text(module, box, skeleton, at)


def window_text(module, own):
    name, (x0, x1, y0, y1) = WINDOW[module]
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
    box = '(H2CellHRMix.QBox %s %s %s %s)' % e
    L = ['import %s_c%d' % (module, i) for i, _ in own] + ['', 'set_option autoImplicit false', 'set_option maxRecDepth 100000', 'set_option Elab.async false', '',
         HEAD['window, first line'].replace('MODULE', module).replace('NAME', name).replace('BOX', box).replace('CELLS', str(len(own))), HEAD['window, second line'], '',
         'noncomputable section', '', 'namespace %s' % module, '',
         'theorem hR_window (h1 : ℝ) (hh1 : 0 < h1) (U : Set ((ℝ × ℝ) × (Fin 7 → ℂ)))',
         '    : H2CellHRMix.HROut %s U :=' % box, '  %s' % build(x0, x1, y0, y1), '', 'end %s' % module, '', 'end', '',
         '#print axioms %s.hR_window' % module, '']
    return '\n'.join(L)


def window_texts(only):
    own = {w: [] for w in only}
    for w, i, b, _ in cells():
        if w in own:
            own[w].append((i, b))
    for w in only:
        yield w, window_text(w, own[w])


def names_of_cell(window, i, box, shapes):
    """the names alone; no certificate is computed"""
    global tree_text
    keep, tree_text = tree_text, lambda *a: ''
    try:
        return [m for m, _ in texts_of_cell(window, i, box, shapes)]
    finally:
        tree_text = keep


def write(found, out):
    n = 0
    for m, t in found:
        part = os.path.join(out, '%s.part%d' % (m, os.getpid()))
        with open(part, 'w', encoding='utf-8', newline='\n') as f:
            f.write(t)
        os.replace(part, os.path.join(out, m + '.lean'))
        n += 1
    return n


def job(a):
    cell, only, out = a
    return write(texts_of_cell(*cell, only), out)


def main(a):
    if a[0] == '--names':
        print('\n'.join(WINDOW))
        for c in cells():
            print('\n'.join(names_of_cell(*c)))
        return
    many, out = a[0] == '--many', a[-1]
    if many:
        with open(a[1], encoding='utf-8') as f:
            names = {l.split()[0] for l in f if l.strip()}
    else:
        names = {a[0]}
    of_cell = {}
    for m in names:
        k = re.fullmatch(r'(H2CMXe3r4_c\d+t\d+)_c(\d+)(?:_[a-z0-9]+_s\d+(?:_p\d+)?)?', m)
        if k:
            of_cell.setdefault((k.group(1), int(k.group(2))), set()).add(m)
    os.makedirs(out, exist_ok=True)
    n = write(window_texts([m for m in WINDOW if m in names]), out)
    jobs = [(c, of_cell[c[:2]], out) for c in cells() if c[:2] in of_cell]
    lanes = min(len(jobs), int(os.environ.get('LANES', '0')) or os.cpu_count() or 1)
    if lanes > 1:
        with Pool(lanes) as p:
            n += sum(p.imap_unordered(job, jobs, chunksize=1))
    else:
        n += sum(map(job, jobs))
    if n < len(names):
        sys.exit('no such module: %d of %d names' % (len(names) - n, len(names)))


if __name__ == '__main__':
    if len(sys.argv) != (4 if sys.argv[1:2] == ['--many'] else 2 if sys.argv[1:2] == ['--names'] else 3):
        sys.exit(__doc__)
    main(sys.argv[1:])
