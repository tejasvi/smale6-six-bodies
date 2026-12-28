"""Writes the Lean texts of the cover trees on rectangles (modules H2CMX*).

    python3 -I -B write_text.py MODULE OUT       -> OUT/MODULE.lean
    python3 -I -B write_text.py --cell N OUT     -> all texts of cell N (a line of data/cells.tsv.xz, from 0)
    python3 -I -B write_text.py --windows OUT    -> the texts that join the cells of a rectangle, and those that are kept as they are
    python3 -I -B write_text.py --sums A B       -> nothing is written; module TAB SHA-256 of the texts of the cells A .. B - 1 (--sums windows: of the others)
    python3 -I -B write_text.py --list           -> the names of all modules

A rectangle (window) in two parameters is cut into cells; a cell gets a tree for each of seven cones; the trees go into files of at most 4 certificates
(cone e3) or 120 (the others), one file joins the trees of a cell, one the cells of a rectangle.  data/cells.tsv.xz has the cells and the shape of every
tree: L a certificate, X and T a cut in x2 or t.  The certificates themselves are computed from the box of a leaf (cones.py).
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
OPENS = 'open L8B.F1.Iv L8B.F1.Geo HpureTM3ProtoV3 HpureHRParDefsV1 H2HRPar6b H2WallLeaf'
# three ways to evaluate a tree of the cone e3: import, proof.  In the tables 0, 1, 2 name them; 3, 4, 5 are the same ways where the other matrix of the fit
# was in use (cones.py: use)
E3 = [(None, 'by decide +kernel'), ('HrTwE3_v1', 'HrTwE3.ok (by decide +kernel)'), ('S3AFW_E3FastV1', 'S3AFW.cover_ok (by decide +kernel)')]
# the option maxRecDepth stands at the top of a file (T) or before each theorem (M)
TOP = {'T': ['set_option maxRecDepth 100000'], 'M': []}
EACH = {'T': [], 'M': ['set_option maxRecDepth 100000 in']}


def q(v):
    return '(%d/%d : ℚ)' % (v.numerator, v.denominator)


def table(name):
    with lzma.open(os.path.join(DATA, name), 'rt', encoding='utf-8', newline='\n') as f:
        for l in f:
            if l[0] != '#':
                yield l.rstrip('\n').split('\t')


def cells():
    """window, number, box, style (place of the option, then the way of its e3 files: one digit for all, or one for each), shapes, sums"""
    for a in table('cells.tsv.xz'):
        yield a[0], int(a[1]), tuple(Fr(v) for v in a[2:6]), a[6], dict(zip(ORDER, a[7:14])), a[14]


def windows():
    """window, its name in the comment, box, place of the option, sum"""
    for a in table('windows.tsv.xz'):
        yield a[0], a[1], tuple(Fr(v) for v in a[2:6]), a[6], a[7]


def kept():
    with lzma.open(os.path.join(DATA, 'kept.xz'), 'rt', encoding='utf-8', newline='') as f:
        return json.load(f)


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


def files_of(cone, subs):
    """how the trees of a cone are shared out to files"""
    group, out, cur, n = 4 if cone == 'e3' else 120, [], [], 0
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
    if sk['type'] == 'sub':
        m = '%s.tr_%d' % (at[cone, sk['sid']], sk['sid'])
        return m, m + '_ok'
    if sk['type'] == 'splitX':
        (dl, pl), (dr, pr) = joined(cone, sk['left'], at), joined(cone, sk['right'], at)
        return '(HRParTree.splitX (%d) %s %s)' % (sk['xMid'], dl, dr), '(hrParCover_splitX (by decide) (by decide) %s %s)' % (pl, pr)
    (dl, pl), (dr, pr) = joined(cone, sk['bot'], at), joined(cone, sk['top'], at)
    return '(HRParTree.splitT (%d) %s %s)' % (sk['tMid'], dl, dr), '(hrParCover_splitT (by decide) (by decide) %s %s)' % (pl, pr)


def cell_text(module, box, skeleton, at, place):
    x0, x1, y0, y1 = box
    k, one = corners(box), EACH[place]
    L = ['import H2WallLeafV14'] + ['import %s' % m for m in sorted(set(at.values()))] + ['', 'set_option autoImplicit false'] + TOP[place] + [
         'set_option Elab.async false', '', 'noncomputable section', '', 'namespace %s' % module, OPENS, '']
    for cone in ORDER:
        d, p = joined(cone, skeleton[cone], at)
        L += ['noncomputable def %s_tree : HRParTree %s := %s' % (cone, CONE[cone][2], d)] + one + [
              'theorem %s_ok : %s_tree.checkCover %s (%d) (%d) (%d) (%d) = true :=' % ((cone, cone, CONE[cone][3]) + k), '  %s' % p, '']
    s = '(by simp only [cert, HpureTM3SoundV3.scR, L8B.F1.Iv.SC]; norm_num)'
    L += ['noncomputable def cert : ParBand7Cert :=',
          '  { xLo := %d, xHi := %d, tLo := %d, tHi := %d, %s }' % (k + (', '.join('%s := %s_tree' % (c, c) for c in ORDER),))] + one + [
          'theorem cert_ok : checkPB7 cert = true :=', '  pb7_of_parts cert (by decide) %s' % ' '.join('%s_ok' % c for c in ORDER), ''] + one + [
          'theorem leaf (U : Set ((ℝ × ℝ) × (Fin 7 → ℂ))) : H2CellHRMix.HROut (H2CellHRMix.QBox %s %s %s %s) U :=' % (q(x0), q(x1), q(y0), q(y1)),
          '  H2WallLeaf.hrOut_box_pure cert cert_ok (by norm_num) %s %s %s %s U' % (s, s, s, s), '', 'end %s' % module, '']
    return '\n'.join(L)


def parts_of_cell(window, i, box, shapes):
    """the files of a cell: name, cone, its trees; and what the joining file needs"""
    module = '%s_c%d' % (window, i)
    k, skeleton, at, parts = corners(box), {}, {}, []
    for cone in ORDER:
        subs = []
        skeleton[cone] = C.split_subtrees(tree_of(shapes[cone], *k), *k, min(CONE[cone][4], 4) if cone == 'e3' else CONE[cone][4], subs)
        for j, part in enumerate(files_of(cone, subs)):
            m = '%s_%s_s%03d' % (module, cone, j)
            parts.append((m, cone, part))
            at.update({(cone, p[0]): m for p in part})
    return module, parts, skeleton, at


def texts_of_cell(window, i, box, how, shapes, only=None):
    """module, text of the files of one cell"""
    module, parts, skeleton, at = parts_of_cell(window, i, box, shapes)
    ways = how[1:]
    for m, cone, part in parts:
        if only is None or m == only:
            yield m, tree_text(m, cone, part, ways if len(ways) == 1 else ways[int(m[-3:])] if cone == 'e3' else '0')
    if only is None or module == only:
        yield module, cell_text(module, box, skeleton, at, how[0])


def names_of_cell(window, i, box, shapes):
    module, parts, _, _ = parts_of_cell(window, i, box, shapes)
    return [p[0] for p in parts] + [module]


def window_text(module, label, box, place, own):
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


def other_texts(only=None):
    """module, text, sum of the joining files and of the kept ones"""
    own, want = {}, only and re.sub(r'_c\d+$', '', only)
    W = [w for w in windows() if only is None or w[0] == only]
    if W:
        for w, i, b, _, _, _ in cells():
            if only is None or w == want or w == only:
                own.setdefault(w, []).append((i, b))
    for w, label, box, place, s in W:
        yield w, window_text(w, label, box, place, own[w]), s
    if not (only and W):
        for m, t in kept().items():
            if only is None or m == only:
                yield m, t, None


def sha(t):
    return hashlib.sha256(t.encode()).hexdigest()


def main(a):
    if a == ['--list']:
        for c in cells():
            print('\n'.join(names_of_cell(c[0], c[1], c[2], c[4])))
        print('\n'.join([w[0] for w in windows()] + list(kept())))
        return 0
    if a[0] == '--sums':
        if a[1] == 'windows':
            for m, t, _ in other_texts():
                print(m, sha(t), sep='\t')
        else:
            for n, (w, i, b, h, s, _) in enumerate(cells()):
                if int(a[1]) <= n < int(a[2]):
                    for m, t in texts_of_cell(w, i, b, h, s):
                        print(m, sha(t), sep='\t', flush=True)
        return 0
    out = a[-1]
    cell = re.fullmatch(r'(.*)_c(\d+)(_(?:%s)_s\d+)?' % '|'.join(ORDER), a[0])
    found = []
    if a[0] == '--windows':
        found = other_texts()
    elif a[0] == '--cell' or cell:
        c = next((c for n, c in enumerate(cells()) if (n == int(a[1]) if a[0] == '--cell' else c[0] == cell.group(1) and c[1] == int(cell.group(2)))), None)
        if c:
            names = names_of_cell(c[0], c[1], c[2], c[4])
            sums = {m: c[5][8 * j:8 * j + 8] for j, m in enumerate(names)}
            found = ((m, t, sums[m]) for m, t in texts_of_cell(*c[:5], None if a[0] == '--cell' else a[0]))
        elif a[0] != '--cell':
            found = other_texts(a[0])
    else:
        found = other_texts(a[0])
    n = bad = 0
    os.makedirs(out, exist_ok=True)
    for m, t, s in found:
        part = os.path.join(out, '.%s.part%d' % (m, os.getpid()))         # under a name of its own first, then renamed in one step
        with open(part, 'w', encoding='utf-8', newline='\n') as f:
            f.write(t)
        os.replace(part, os.path.join(out, m + '.lean'))
        n += 1
        if s and sha(t)[:8] != s:
            bad += 1
            print('other last digits than the published text: ' + m, file=sys.stderr)
    if n == 0:
        sys.exit('no such module')
    return 3 if bad else 0


if __name__ == '__main__':
    if len(sys.argv) not in (2, 3, 4) or sys.argv[1:] == ['--help']:
        sys.exit(__doc__)
    sys.exit(main(sys.argv[1:]))
