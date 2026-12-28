"""Writes the Lean texts of the cover trees on rectangles (modules H2CMXhrB3_*).

    python3 -I -B write_text.py MODULE OUT       -> OUT/MODULE.lean
    python3 -I -B write_text.py --cell N OUT     -> all texts of cell N (a line of data/cells.tsv.xz, from 0)
    python3 -I -B write_text.py --windows OUT    -> the 45 texts that join the cells of a rectangle
    python3 -I -B write_text.py --sums A B       -> nothing is written; module TAB SHA-256 of the texts of the cells A .. B - 1

A rectangle (window) in the masses is cut into cells; a cell gets a tree for each of seven cones; the trees go into files of at most 4 certificates (cone E3)
or 120 (the others), one file joins the trees of a cell, one the cells of a rectangle.  data/cells.tsv.xz has the cells and the shape of every tree: L a
certificate, X and T a cut in x2 or t.  The certificates themselves are computed from the box of a leaf (cones.py)."""
import hashlib
import lzma
import math
import os
import platform
import random
import re
import shutil
import subprocess
import sys
import tempfile
from fractions import Fraction as Fr

os.environ.update(OPENBLAS_NUM_THREADS='1', OMP_NUM_THREADS='1')      # one process, one thread
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)


def library_fits():
    """abs() and the square root of a complex number go through the function hypot of the C library, numpy.roots does so too; its last digit
    hangs on how that library was built.  300 numbers against the way of our files: one fused multiplication and addition below the root, here exact and then rounded once"""
    r = random.Random(1)
    for _ in range(300):
        a, b = r.uniform(1, 2), r.uniform(0, 1)
        p, q, c = (b + b, a, (a - b) * (a - b)) if b + b >= a else (a, a, b * b)
        if abs(complex(a, b)) != math.sqrt(float(Fr(p) * Fr(q) + Fr(c))):
            return False
    return True


def start_again():
    """lays the functions of same_digits.c in front of the C library and runs this program once more"""
    cc = next((c for c in (os.environ.get('CC'), 'cc', 'gcc', 'clang') if c and shutil.which(c)), None)
    if os.environ.get('SAME_DIGITS') or not cc:
        sys.stderr.write('This C library computes abs() of a complex number with other last digits than the one our files were made with, so other texts would come out. ' +
                         ('same_digits.c does not help here.\n' if cc else 'The cure needs a C compiler (gcc or clang), see README.md.\n'))
        sys.exit(3)
    plain = ['-march=x86-64', '-mtune=generic'] if platform.machine() == 'x86_64' else []
    with tempfile.TemporaryDirectory() as d:
        so = os.path.join(d, 'same_digits.so')
        subprocess.run([cc, '-O2', '-ffp-contract=off', '-fPIC', '-shared', *plain, '-o', so, os.path.join(HERE, 'same_digits.c'), '-lm'], check=True)
        front = ':'.join(x for x in (so, os.environ.get('LD_PRELOAD')) if x)
        sys.exit(subprocess.run([sys.executable, '-I', '-B', os.path.abspath(__file__), *sys.argv[1:]], env=dict(os.environ, SAME_DIGITS='1', LD_PRELOAD=front)).returncode)


if __name__ == '__main__' and not library_fits():
    start_again()
import cones as C  # noqa: E402

DATA = os.path.join(os.path.dirname(HERE), 'data')
CONE = {c[0]: c for c in C.CONES}
ORDER = ['t8a', 't8b', 'dp7', 'e5', 'e1', 'e2', 'e3']
NAME = 'H2CMXhrB3_'
OPENS = 'open L8B.F1.Iv L8B.F1.Geo HpureTM3ProtoV3 HpureHRParDefsV1 H2HRPar6b H2WallLeaf'


def q(v):
    return '(%d/%d : ℚ)' % (v.numerator, v.denominator)


def cells():
    with lzma.open(os.path.join(DATA, 'cells.tsv.xz'), 'rt') as f:
        for l in f:
            if l[0] != '#':
                a = l.rstrip('\n').split('\t')
                yield a[0], int(a[1]), tuple(Fr(v) for v in a[2:6]), dict(zip(ORDER, a[6:13]))


def windows():
    return {a[0]: tuple(Fr(v) for v in a[1:5]) for a in (l.split() for l in open(os.path.join(DATA, 'windows.tsv')) if l[0] != '#')}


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


def tree_text(module, cone, part):
    _, fn, kind, check, _ = CONE[cone]
    e3 = cone == 'e3'
    L = ['import HpureHRParDefs_v1'] + (['import HrTwE3_v1'] if e3 else []) + ['', 'set_option Elab.async false', '', 'noncomputable section', '',
         'namespace %s' % module, 'open L8B.F1.Geo HpureTM3ProtoV3 HpureHRParDefsV1', '']
    for sid, sub, x0, x1, t0, t1, _ in part:
        certify(sub, fn)
        body = []
        expr = C.emit_flat_tree(body, 's%d' % sid, cone, kind, sub, [0])
        L += ['noncomputable ' + l if l.startswith('def ') else l for l in body]
        L.append('noncomputable def tr_%d : HRParTree %s := %s' % (sid, kind, expr))
        L.append('theorem tr_%d_ok : tr_%d.checkCover %s (%d) (%d) (%d) (%d) = true := %s' % (
            sid, sid, check, x0, x1, t0, t1, 'HrTwE3.ok (by decide +kernel)' if e3 else 'by decide +kernel'))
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
    """module, text of the files of one cell"""
    module = '%s%s_c%d' % (NAME, window, i)
    k, skeleton, at, parts = corners(box), {}, {}, []
    for cone in ORDER:
        subs = []
        skeleton[cone] = C.split_subtrees(tree_of(shapes[cone], *k), *k, min(CONE[cone][4], 4) if cone == 'e3' else CONE[cone][4], subs)
        for j, part in enumerate(files_of(cone, subs)):
            m = '%s_%s_s%03d' % (module, cone, j)
            parts.append((m, cone, part))
            at.update({(cone, p[0]): m for p in part})
    for m, cone, part in parts:
        if only is None or m == only:
            yield m, tree_text(m, cone, part)
    if only is None or module == only:
        yield module, cell_text(module, box, skeleton, at)


def window_text(window, box, own):
    x0, x1, y0, y1 = box
    module = NAME + window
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
    L = ['import %s_c%d' % (module, i) for i, _ in own] + ['', 'set_option autoImplicit false', 'set_option maxRecDepth 100000', 'set_option Elab.async false', '',
         '/-! %s (hpH2E3h1, gen_purewin_shard_v3): pure hR window on the box %s = (H2CellHRMix.QBox %s %s %s %s), %d cells (each H2WallLeaf.hrOut_box_pure in its' % (
             (module, window) + e + (len(own),)),
         'cell module, cone sub-trees in shard modules), glued by H2CellHRMix.hrOut_split_x / _y. Same statement as gen_winbatch\'s pure windows. -/', '',
         'noncomputable section', '', 'namespace %s' % module, '',
         'theorem hR_window (h1 : ℝ) (hh1 : 0 < h1) (U : Set ((ℝ × ℝ) × (Fin 7 → ℂ)))',
         '    : H2CellHRMix.HROut (H2CellHRMix.QBox %s %s %s %s) U :=' % e, '  %s' % build(x0, x1, y0, y1), '', 'end %s' % module, '', 'end', '',
         '#print axioms %s.hR_window' % module, '']
    return '\n'.join(L)


def window_texts(only=None):
    own = {}
    for w, i, b, _ in cells():
        own.setdefault(w, []).append((i, b))
    for w, b in windows().items():
        if only is None or w == only:
            yield NAME + w, window_text(w, b, own[w])


def main(a):
    if a[0] == '--sums':
        for n, (w, i, b, s) in enumerate(cells()):
            if int(a[1]) <= n < int(a[2]):
                for m, t in texts_of_cell(w, i, b, s):
                    print(m, hashlib.sha256(t.encode()).hexdigest(), sep='\t', flush=True)
        return
    if a[0] == '--windows':
        found, out = window_texts(), a[1]
    elif a[0] == '--cell':
        found, out = texts_of_cell(*next(c for n, c in enumerate(cells()) if n == int(a[1]))), a[2]
    else:
        out, k = a[1], re.fullmatch(NAME + r'(c\d+g\d+x\d+)(?:_c(\d+))?(_[a-z0-9]+_s\d+)?', a[0])
        if not k:
            sys.exit('no such module')
        if k.group(2) is None:
            found = window_texts(k.group(1))
        else:
            found = texts_of_cell(*next(c for c in cells() if c[0] == k.group(1) and c[1] == int(k.group(2))), a[0])
    n = 0
    os.makedirs(out, exist_ok=True)
    for m, t in found:
        with open(os.path.join(out, m + '.lean'), 'w', encoding='utf-8', newline='\n') as f:
            f.write(t)
        n += 1
    if n == 0:
        sys.exit('no such module')


if __name__ == '__main__':
    if len(sys.argv) not in (3, 4):
        sys.exit(__doc__)
    main(sys.argv[1:])
