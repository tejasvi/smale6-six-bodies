"""make_certificates.py MODULE OUT: writes the texts of the piece of the sheet to which MODULE belongs, below OUT.

A piece is a box in four real parameters in one of the charts of the sheet. data/pieces.tsv holds a line for it:
  name | chart | its two numbers | the box: eight whole numbers over 2^40, lower and upper bound of each parameter
The search (sheet.certify_box) cuts the box until every part passes one of the leaf tests. The tree of cuts is then taken apart into subtrees of
a certain weight; each becomes one theorem, 120 theorems a file: <name>_m000, <name>_m001, ... The last file of a piece may hold fewer; if it
has less than 100 theorems it was put together with others elsewhere, and the program leaves it out. data/left_out.tsv names two theorems that the
files of the proof do not have: there the search accepts a box that the kernel refused.
Some pieces hold places where no leaf test passes (they are treated by other theorems): for seventeen of them the tree is kept in data/trees, for 47 others
data/gaps.tsv names the places."""
import json
import os
import subprocess
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import sheet
WEIGHT, NUMBER = 600, 120
SPACE = 'Smale6AllMasses.CaseIpB2.SheetS'
PREFIX = 'CaseIpB2SheetSPk_'
DATA = os.environ.get('DATA', os.path.join(HERE, '..', 'data'))
LEFT_OUT = {tuple(l.split()) for l in open(os.path.join(DATA, 'left_out.tsv')) if not l.startswith('#')}


def statement(chart, p1, p2, box):
    return sheet.fn_expr_mainL(chart, p1, p2, box).replace('checkMainL4bOrig ', 'checkMainL4bOrig_v2 ', 1)


def subtrees(tree, box, chart, geometry, out):
    """the subtrees of weight at most WEIGHT, left to right, with their boxes"""
    if sheet.tree_wt(tree, chart) <= WEIGHT or tree[0] not in 'BS':
        text = sheet.render_tree_expr(tree)
        if tree[0] != 'B' and geometry and not (tree[0] == 'L' and tree[2][0] == 0):
            text = '(.runGeom 0 0 0 0 %s)' % text
        out.append((box, text))
    elif tree[0] == 'B':
        subtrees(tree[2], box, chart, True, out)
    else:
        axis = tree[1]
        left, right = sheet.split_box(box, axis)
        keep = geometry if axis >= 2 else False
        subtrees(tree[2], left, chart, keep, out)
        subtrees(tree[3], right, chart, keep, out)


def has_gap(tree):
    return tree[0] in 'HP' or (tree[0] == 'B' and has_gap(tree[2])) or (tree[0] == 'S' and (has_gap(tree[2]) or has_gap(tree[3])))


def parts(tree, box, chart, geometry, out):
    """as subtrees, for a tree with gaps (H, P): the largest subtrees without a gap are taken apart"""
    if not has_gap(tree):
        if geometry and tree[0] != 'B' and not (tree[0] == 'L' and tree[2][0] == 0):
            tree = ['B', list(box), tree]
        subtrees(tree, box, chart, False, out)
    elif tree[0] == 'B':
        parts(tree[2], box, chart, True, out)
    elif tree[0] == 'S':
        axis = tree[1]
        left, right = sheet.split_box(box, axis)
        keep = geometry if axis >= 2 else False
        parts(tree[2], left, chart, keep, out)
        parts(tree[3], right, chart, keep, out)


def texts(name, chart, p1, p2, box, stored=None, gaps=(), head='Packed Zone L certificates %s: %d chunk theorems, trees inline, no defs.'):
    """all files of a piece: {module: text}"""
    if stored is None:
        sheet._USE_SENS_ACTIVE[0] = '_'.join(name.split('_')[:5]) in sheet.SENS_SPECS or any(name.startswith(s + '_') for s in sheet.SENS_SPECS)
        sheet._LAST_SENS[0] = None
        stored = sheet.certify_box(chart, p1, p2, box, gaps=gaps)[0]
    found = []
    parts(stored, box, chart, False, found)
    base = 'CaseIpB2SheetSMainLOrigV2_v1' if chart == 'L4bOrig' else 'CaseIpB2SheetSMainLDefs_v1'
    out = {}
    for k in range(0, len(found), NUMBER):
        some = found[k:k + NUMBER]
        module = '%s%s_m%03d' % (PREFIX, name, k // NUMBER)
        lines = ['/-', head % (module, len(some)), '-/', '', 'import ' + base, '', 'set_option maxHeartbeats 0', 'set_option Elab.async false', '',
                 'namespace %s.MainLCerts' % SPACE, '', 'open %s.TreeV1' % SPACE, 'open %s.CornerV1' % SPACE, 'open %s.MainLV1' % SPACE]
        if chart == 'L4bOrig':
            lines.append('open %s.MainLOrigV2' % SPACE)
        lines.append('')
        for i, (b, t) in enumerate(some):
            if (module, str(k + i)) in LEFT_OUT:
                continue
            lines += ['theorem pk_%s_%d :' % (name, k + i), '    ' + statement(chart, p1, p2, b), '      %s = true := by decide +kernel' % t, '']
        out[module] = '\n'.join(lines + ['end %s.MainLCerts' % SPACE, ''])
    return out


def piece(name, data):
    gaps = {l.split('\t')[0]: set(l.split('\t')[1].split()) for l in open(os.path.join(data, 'gaps.tsv')) if not l.startswith('#')}
    for l in open(os.path.join(data, 'pieces.tsv')):
        if l.startswith(name + '\t'):
            r = l.rstrip('\n').split('\t')
            stored = os.path.join(data, 'trees', name + '.json.zst')
            tree = json.loads(subprocess.run(['zstd', '-dcq', stored], stdout=subprocess.PIPE, check=True).stdout) if os.path.exists(stored) else None
            return r[1], int(r[2]), int(r[3]), tuple(int(x) for x in r[4].split(' ')), int(r[5]), tree, gaps.get(name, ())
    sys.exit('no such piece: ' + name)


def main():
    module, out = sys.argv[1:3]
    sys.setrecursionlimit(100000)
    name = module[len(PREFIX):].rpartition('_m')[0]
    chart, p1, p2, box, files, tree, gaps = piece(name, DATA)
    os.makedirs(out, exist_ok=True)
    for i, (m, t) in enumerate(texts(name, chart, p1, p2, box, tree, gaps).items()):
        if i < files:
            open(os.path.join(out, m + '.lean'), 'w', encoding='ascii').write(t)


if __name__ == '__main__':
    main()
