"""deep_trees.py MODULE OUT

The files of the families CTKE and OH2R15. The numbers of the tiles come from sheets.py; here are the tables data/<family>.tsv.zst, the forms of
the texts, and the files without numbers of their own.

One line a tree or a file of tiles, eight fields with TAB between them:
    name | chart | tiles in a file | box | shape | zeros at the centres (IEEE doubles, 16 hexadecimal digits each, lowest byte first) | corrections | S or H
The last field is the kind of processor on which the numbers were first computed: S = with AVX-512, H = without. linear.py goes the steps of both
on every computer.
The second field is
    a chart                      a tree, its tree file is NAME.Tree
    deep:<file>:Q:<chart>        the same tree; its tree file is NAME.<file> and stands in the namespace NAME.QR (P in place of Q: NAME.PR)
    deep:tiles:-:<chart>         one file of tiles that belongs to no tree of this table: NAME is the whole module, the box field has
                                 the four integers of every tile, the shape field its kind
    deep:tiles:N:E6              the same in a sixth chart, with a second theorem for every tile: one factor is not zero on it
What has no line in the table stands as a text in data/<family>_more.tar.zst: the endings .Sig, .SigZ000, .Match, .Sub000 (mirror images,
restatements, parts of trees), tree files with several trees in one file, and one folder in another scale.

data/<family>_sums.tsv.zst has the SHA-256 of every text as it was compiled. A text that comes out otherwise is written all the same, with a
sentence on the error output and the code 3.
"""
import collections
import hashlib
import os
import re
import subprocess
import sys
import tarfile

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, '..', 'data')
sys.path.insert(0, HERE)
sys.dont_write_bytecode = True
import sheets  # noqa: E402

Frame = collections.namedtuple('Frame', 'module lean_rows spec')   # the Lean module of a chart, its equations and its proof
FRAMES = {'E1': Frame('CTK.E1V1', 'R1', 'E1C'), 'E1N': Frame('CTK.E1V1', 'R1N', 'E1NC'), 'E2': Frame('CTK.E2V1', 'R2', 'E2C'),
          'E3': Frame('CTK.E3V1', 'R3', 'E3C'), 'E3S': Frame('CTK.E3SV1', 'R3S', 'E3SC'), 'E3K': Frame('CTK.E3KV1', 'R3K', 'E3KC'),
          'E5': Frame('CTK.E5V1', 'R5', 'E5C')}


def family(module):
    return module.split('.')[0]


def unpacked(name):
    """a packed file of data/ as a stream of bytes, unpacked by Python itself (3.14) or by the program zstd"""
    path = os.path.join(DATA, name)
    try: from compression import zstd
    except ImportError:
        try: return subprocess.Popen(['zstd', '-dcq', path], stdout=subprocess.PIPE).stdout
        except FileNotFoundError: raise SystemExit('this needs the program zstd or Python 3.14')
    return zstd.open(path, 'rb')


def find(module):
    """the line of the table that holds the module, or None"""
    name, last = module.rsplit('.', 1)
    for l in unpacked(family(module) + '.tsv.zst'):
        l = l.decode()
        if l.startswith(module + '\t'): return l
        if l.startswith(name + '\t'):
            c = l.split('\t', 2)[1]
            if last == (c.split(':')[1] if c.startswith('deep:') else 'Tree') or re.fullmatch(r'S\d\d\d', last): return l


# ---------------------------------------------------------------- the forms of the texts
def tiles_text(fr, module, tile_texts):
    out = ['import %s' % fr.module, '', 'set_option autoImplicit false', 'set_option Elab.async false', '', 'namespace %s' % module,
           'open HpureTM3ProtoV3 HpureTM5ResV2 CTK.CheckV1 %s' % fr.module, '']
    for k, t in enumerate(tile_texts):
        out += ['noncomputable def t%d : TileCert :=' % k, t, 'theorem t%d_ok : checkTileG %s t%d = true := by decide +kernel' % (k, fr.lean_rows, k), '']
    return '\n'.join(out + ['end %s' % module, ''])


def tree_text(fr, name, box, nodes, per_file):
    n_tiles = sum(1 for n in nodes if n[0] == 'leaf')
    files = ['%s.S%03d' % (name, s) for s in range((n_tiles + per_file - 1) // per_file)]
    tile = lambda k: '%s.t%d' % (files[k // per_file], k % per_file)
    order = []

    def post(i):
        if nodes[i][0] != 'leaf': post(nodes[i][2]); post(nodes[i][3])
        order.append(i)
    post(0)
    m = name + '.Tree'
    out = ['import %s' % fr.module, 'import CTK.SeamV1'] + ['import %s' % f for f in files]
    out += ['', 'set_option autoImplicit false', 'set_option maxHeartbeats 0', 'set_option Elab.async false', '', 'namespace %s' % m,
            'open HpureTM3ProtoV3 HpureTM3ChainV1 CTK.CheckV1 CTK.TubeV1 %s CTK.LeafV1 CTK.SeamV1' % fr.module, '']
    out += ['noncomputable def %s : Int := %d' % (a, b) for a, b in zip(('xLo', 'xHi', 'yLo', 'yHi'), box)] + ['']
    for i in order:
        n = nodes[i]
        if n[0] == 'leaf': out.append('noncomputable def n%d : SheetTree := SheetTree.leaf %s' % (i, tile(n[1])))
        else: out.append('noncomputable def n%d : SheetTree := SheetTree.split%s (%d) n%d n%d' % (i, n[0].upper(), n[1], n[2], n[3]))
    out += ['', 'noncomputable def tr : SheetTree := n0', '', 'theorem tr_box : tr.checkBox xLo xHi yLo yHi = true := by decide +kernel', '']
    for i in order:
        n = nodes[i]; b = n[-1]; R = fr.lean_rows
        if n[0] == 'leaf':
            out.append('theorem n%d_s : checkSeamsFuel n%d (%d) (%d) (%d) (%d) = true := seamsFuel_leaf _ _ _ _ _' % ((i, i) + b))
            out.append('theorem n%d_a : AllLeaves (fun T => checkTileG %s T = true) n%d := %s_ok' % (i, R, i, tile(n[1])))
            continue
        l, r = n[2], n[3]
        A, p, q, ends = ('X', 'rightEdge', 'leftEdge', b[2:]) if n[0] == 'x' else ('Y', 'topEdge', 'botEdge', b[:2])
        out.append('theorem n%d_st : checkSeamStrip%sFuel (n%d.%s.length + n%d.%s.length + 1) n%d.%s n%d.%s (%d) (%d) = true := by decide +kernel' % ((i, A, l, p, r, q, l, p, r, q) + tuple(ends)))
        out.append('theorem n%d_s : checkSeamsFuel n%d (%d) (%d) (%d) (%d) = true := seamsFuel_split%s n%d_s n%d_s n%d_st' % ((i, i) + b + (A, l, r, i)))
        out.append('theorem n%d_a : AllLeaves (fun T => checkTileG %s T = true) n%d := And.intro n%d_a n%d_a' % (i, R, i, l, r))
    out += ['', 'theorem tr_seamsF : checkSeamsFuel tr xLo xHi yLo yHi = true := n0_s',
            'theorem tr_seams : tr.checkSeams xLo xHi yLo yHi = true := checkSeamsFuel_sound tr_seamsF',
            'theorem tr_tiles : forall T, Membership.mem tr.leaves T -> checkTileG %s T = true :=' % fr.lean_rows, '  allLeaves_mem tr n0_a', '',
            '/-- the chart image tube of this sheet is a `ValidTubeIS4` tube on the (sub-)box -/',
            'theorem tube_ok : HpG354L.TubeMasterV1.ValidTubeIS4 xLo xHi yLo yHi (sheetTubeC %s tr) :=' % fr.spec,
            '  sheetTubeC_validTubeIS4 %s tr_box tr_tiles tr_seams' % fr.spec, '', 'end %s' % m, '', '#print axioms %s.tube_ok' % m, '']
    return '\n'.join(out)


def tiles_text_6(module, tiles):
    out = ['import CTK.E6V1', 'import CTK.SigmaTubeV1', '', 'set_option autoImplicit false', 'set_option Elab.async false', '', 'namespace %s' % module,
           'open HpureTM3ProtoV3 HpureTM5ResV2 CTK.CheckV1 CTK.SigmaTubeV1 CTK.E6V1', '']
    for k, t in enumerate(tiles):
        out += ['noncomputable def t%d : TileCert :=' % k, t, 'theorem t%d_ok : checkTileG CTK.E6V1.R6 t%d = true := by decide +kernel' % (k, k),
                'theorem t%d_nz : checkNZTile CTK.E6V1.nz6 t%d = true := by decide +kernel' % (k, k), '']
    return '\n'.join(out + ['end %s' % module, ''])


def in_qr(text, name, space='QR'):
    """the tree file of sheets.py in the other frame"""
    a, b = name + '.Tree', name + '.' + space
    m = re.search(r'\nnamespace %s\n(open [^\n]*)\n' % re.escape(a), text)
    text = text.replace(m.group(0), '\n%s\n\nnamespace %s\n' % (m.group(1), b), 1)
    text = re.sub(r'\n/-- the chart image tube [^\n]*-/\n', '\n', text, count=1)
    return text.replace('\nend %s\n\n#print axioms %s.tube_ok\n' % (a, a), '\nend %s\n\n#print axioms %s.tube_ok\n' % (b, b))


# ---------------------------------------------------------------- a module out of its line
def text_of(line, module):
    name, chart, per, box, shape, zeros, changes, processor = line.rstrip('\n').split('\t')
    last = module.rsplit('.', 1)[1]
    what = form = None
    if chart.startswith('deep:'): _, what, form, chart = chart.split(':')
    if what == 'tiles': tiles = [(tuple(map(int, b.split(','))), k) for b, k in zip(box.split(), shape)]
    else:
        box = tuple(map(int, box.split())); nodes, tiles = sheets.spread(sheets.parse_shape(shape), box)
        if not re.fullmatch(r'S\d\d\d', last):
            t = tree_text(FRAMES[chart], name, box, nodes, int(per))
            return in_qr(t, name, form + 'R') if what else t
    zeros, ch, out = sheets.zeros_of([k for _, k in tiles], zeros), sheets.chart(chart), []
    changes = {int(k): [tuple(map(int, c.split(','))) for c in v.split(';')] for k, v in (t.split(':') for t in changes.split())}
    first = 0 if what == 'tiles' else int(last[1:]) * int(per)
    for k in range(first, min(len(tiles), first + int(per))):
        b, kind = tiles[k]
        z, Y = sheets.corrected(sheets.polynomials(ch, b, zeros[k], kind == '3', processor == 'S'), changes.get(k, []))
        r = sheets.radii_and_weights(ch, b, z, Y, zeros[k], kind, processor == 'S')
        if r is None: raise SystemExit('tile %d of %s: no radii found' % (k, module))
        out.append(sheets.t_tile(b, z, Y, *r, int(kind)))
    if not out: raise SystemExit('no such module: ' + module)
    return tiles_text_6(module, out) if chart == 'E6' else tiles_text(FRAMES[chart], module, out)


def sums(fam):
    """module -> SHA-256 of its text as it was compiled"""
    return dict(l.decode().split() for l in unpacked(fam + '_sums.tsv.zst'))


def write(module, out, text):
    f = os.path.join(out, *module.split('.')) + '.lean'
    os.makedirs(os.path.dirname(f), exist_ok=True)
    with open(f, 'wb') as o: o.write(text)


def saved(fam):
    """the texts that stand in data/<family>_more.tar.zst: (module, text)"""
    with tarfile.open(fileobj=unpacked(fam + '_more.tar.zst'), mode='r|') as t:
        for e in t:
            if e.isfile(): yield e.name[:-5].replace('/', '.'), t.extractfile(e).read()


def main():
    module, out = sys.argv[1:3]
    fam = family(module)
    known = sums(fam).get(module) if os.path.exists(os.path.join(DATA, fam + '_sums.tsv.zst')) else None
    if known is None: raise SystemExit('no such module: ' + module)
    line = find(module)
    text = text_of(line, module).encode('ascii') if line else next(t for m, t in saved(fam) if m == module)
    write(module, out, text)
    if known != hashlib.sha256(text).hexdigest():
        print(module + ': other last digits than the text that was compiled', file=sys.stderr)
        raise SystemExit(3)


if __name__ == '__main__':
    main()
