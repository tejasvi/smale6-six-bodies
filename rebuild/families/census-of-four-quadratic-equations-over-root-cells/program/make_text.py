"""make_text.py MODULE OUT: writes OUT/<path of the module>.lean, the text that was proved.

The certificates (leaves and packs) come out of a Newton search in floating point, rounded to whole numbers.  They were made on two kinds of
processors: b = Intel with AVX-512, c = AMD without it; the table says for every cell which one.  numpy's linear algebra gives other last
digits on each of them; steps.py writes those few steps out in a fixed order for both kinds, so any x86 processor with AVX2 gives our digits."""
import os, re, sys, tarfile
SINGLE = {'QE1': 'a', 'QE2': 'b', 'QE1F': 'b', 'QE1G': 'b', 'QE1K': 'b'}  # families with one leaf in a module, and their form
# forms of the certificates: program and switches.  Several escapers, pairs of escapers and killed pairs are written only when their switch
# is set; the last three switches belong to the cells round a double solution (no kills by r; factors for the radii, a smaller one for escapers).
KINDS = {'GEN_ALLOW_ESCL': '1', 'GEN_ALLOW_ESCP': '1', 'GEN_ALLOW_ESCK': '1'}
FORMS = {'a': ('leaf_a', {}), 'b': ('leaf_b', {}), 'c': ('leaf_c', {}), 'k': ('leaf_k', {}), 'e': ('leaf_e', {'GEN_ALLOW_ESCL': '1', 'GEN_ALLOW_ESCP': '1'}), 'f': ('leaf_f', KINDS), 'r': ('leaf_j', KINDS),
         'j': ('leaf_j', dict(KINDS, TE_NORKILL='1', TE_RFAC='4', TE_RFAC_ESC='1.25'))}
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import boxes, rootfiles, table, wrappers


def numbers(setting, form):
    """the program that searches the certificates, loaded for its kind of processor and with its switches"""
    if os.environ.get('CERTIFICATE_PROGRAM', setting + form) != setting + form:
        raise RuntimeError('one process makes files of one setting and one form only')
    name, switches = FORMS[form]
    os.environ.update(OPENBLAS_NUM_THREADS='1', OMP_NUM_THREADS='1', CERTIFICATE_SETTING=setting, CERTIFICATE_PROGRAM=setting + form, **switches)
    import importlib, warnings
    warnings.filterwarnings('ignore')
    return importlib.import_module(name)


def fine(box):
    return [[x << 40 for x in side] for side in box]  # units of 2^-80


def leaf(module, out):
    fam, root, cls, path = re.match(r'RWKB4T\.(\w+)\.R(\d+_\d+_\d+)\.(C\w+)\.L([01]*)$', module).groups()
    lo, hi = fine(boxes.leaf_box(boxes.root_box([int(x) for x in root.split('_')]), path))
    numbers('c', SINGLE[fam]).emit(out, module, cls[1:], lo, hi, *table.DEGREES['4'])


def pack(module, out):
    key, j = re.match(r'RWKB4T\.(\w+\.R\d+_\d+_\d+)\.K(\d+)$', module).groups()
    cell = table.Cell(key); a, b = cell.packs[int(j)]; start = cell.start; w = numbers(cell.setting, cell.form); imports, bodies = [], []
    for (cls, path, _), d in zip(cell.leaves[a:b], cell.degrees[a:b]):
        i, body, _ = w.emit_core(cell.space(cls, path), cls[1:], *fine(boxes.leaf_box(start, path)), *table.DEGREES[d]); imports.append(i); bodies.append(body)
    w.write_pack(out, imports, bodies, '%s (rwkill1 prod_dy_v7): %d leaves of root %s' % (module, b - a, cell.root))


def wrapper(module, out):
    cell = table.Cell(module[7:-2]); start = cell.start
    open(out, 'w').write(wrappers.text(module, cell.root, [(c, p, k, cell.space(c, p), *boxes.leaf_box(start, p)) for c, p, k in cell.leaves], cell.kit, cell.modules()))


def rootfile(module, out):
    q = table.line('rootfiles.tsv', module[7:]); edition, cells, classes = int(q[1]), [table.Cell(x) for x in q[2].split(' ')], q[3].split(' '); full = edition in (2, 4); trees = {c: {} for c in classes}
    for cell in cells:   # a later family replaces a leaf of an earlier one, or cuts it finer (rootfiles.tidy)
        for c in classes:
            for p, k in cell.trees.get(c, []):
                if k not in 'x.': trees[c][p] = ('q' if full and k == 'p' and cell.kit == 3 else k, cell.space(c, p), 'RWKB4T.%s.W' % cell.key)
    for cell in cells * (not full):   # boxes that this root file leaves open
        for c in classes:
            for p, k in cell.trees.get(c, []):
                if k == 'x': trees[c].setdefault(p, ('x', None, None))
    open(out, 'w').write((rootfiles.full if full else rootfiles.census)(module, cells[0].root, edition, classes, trees))


def stored(path):
    """a text out of data/texts.tar.xz: the library of the family and a few files of other forms"""
    if path not in open(os.path.join(table.DATA, 'texts.list')).read().split('\n'):
        return None
    with tarfile.open(os.path.join(table.DATA, 'texts.tar.xz')) as t:
        return t.extractfile(path).read()


def main(module, folder):
    """the text is written under a name of its own beside its place and put there in one step"""
    out = os.path.join(folder, module.replace('.', '/') + '.lean')
    os.makedirs(os.path.dirname(out), exist_ok=True)
    part, last = '%s.part%d' % (out, os.getpid()), module.split('.')[-1]
    text = stored(module.replace('.', '/') + '.lean')
    if text is not None:
        with open(part, 'wb') as f:
            f.write(text)
    elif re.match(r'L[01]*$', last):
        leaf(module, part)
    elif re.match(r'K\d+$', last):
        pack(module, part)
    elif last == 'W':
        wrapper(module, part)
    else:
        rootfile(module, part)
    os.replace(part, out)


if __name__ == '__main__':
    main(*sys.argv[1:3])
