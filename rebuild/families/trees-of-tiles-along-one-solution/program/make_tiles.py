"""make_tiles.py MODULE OUT: writes the Lean text of one file of the families of trees of tiles to OUT/<its path>.lean.

A tree of tiles follows one solution of the seven equations over a rectangle in (x2, x3). The table keeps for each tree its chart, its rectangle, the order of the cuts and, for
each tile, the solution at the centre of the tile (seven complex numbers in double precision). Everything else in a tile (the Taylor polynomials, the approximate inverse matrix,
the radii and scales) is computed again by sheets.py, which tests the tile exactly as Lean does. Three sorts of files: <tree>.S<n> with up to 24 tiles of a large tree
(64 in the packages S3PT.. and P2WT.., 12 in one tree), <tree>.Tree the tree above them, and packs of several small trees, tiles and tree together.

Needs only Python 3 (3.13 or later is much faster) and, before Python 3.14, the program zstd. Ends with code 3 if the text is not the published one (first 16 digits of the SHA-256)."""
import hashlib, json, os, re, struct, subprocess, sys
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__)); DATA = os.path.join(os.path.dirname(HERE), 'data'); sys.path.insert(0, HERE)
import sheets as S  # noqa: E402

CHART = {'E1': ('CTK.E1V1', 'R1', 'E1C'), 'E1N': ('CTK.E1V1', 'R1N', 'E1NC'), 'E2': ('CTK.E2V1', 'R2', 'E2C'), 'E2N': ('CTK.E2V1', 'R2N', 'E2NC'),
         'E2Q': ('S3CQ.E2QV1', 'R2Q', 'E2QC'), 'E3K': ('CTK.E3KV1', 'R3K', 'E3KC'), 'E5': ('CTK.E5V1', 'R5', 'E5C')}      # Lean module, name of the equations, name of the chart
HEAD = ['set_option autoImplicit false', 'set_option maxHeartbeats 0', 'set_option Elab.async false', '']
OPEN = 'open HpureTM3ProtoV3 HpureTM3ChainV1 HpureTM5ResV2 HpureTM3CellBridgeV3 CTK.CheckV1 CTK.TubeV1 CTK.LeafV1 CTK.SeamV1 CTK.SigmaTubeV1 %s'


def packed(name):
    """a table of data/, unpacked"""
    p = os.path.join(DATA, name)
    try:
        from compression import zstd
    except ImportError:
        return subprocess.run(['zstd', '-dcq', p], check=True, capture_output=True).stdout
    with open(p, 'rb') as f: return zstd.decompress(f.read())


# ---------------------------------------------------------------- the texts
def imports(chart, extra=()): return ['import %s' % m for m in [CHART[chart][0], 'CTK.SeamV1', 'CTK.SigmaTubeV1'] + list(extra)] + [''] + HEAD
def factors(chart): return 'nz3' if chart == 'E3K' else CHART[chart][1] + '.sigNZ'
def axioms(base, mirror): return ['#print axioms %s.Tree.tube_ok' % base] + (['#print axioms %s.Tree.sig_ok' % base] if mirror else [])


def tile_text(tile, name, chart, mirror):
    out = ['noncomputable def %s : TileCert :=' % name, tile, 'theorem %s_ok : checkTileG %s %s = true := by decide +kernel' % (name, CHART[chart][1], name)]
    if mirror: out.append('theorem %s_nz : checkNZTile %s %s = true := by decide +kernel' % (name, factors(chart), name))
    return out + ['']


def cuts(t):
    """the tree of one line of the table: nodes in the order of their names n0, n1, .. (number of the tile, box) or (direction, middle, first, second, box), and the boxes of the tiles"""
    marks, odd, nodes, tiles = iter(t['n']), dict(map(tuple, t.get('odd', []))), [], []

    def walk(a, b, c, d):
        m, i = next(marks), len(nodes); nodes.append(None)
        if m == '.':
            nodes[i] = (len(tiles), (a, b, c, d)); tiles.append(((a + b) // 2, (b - a) // 2, (c + d) // 2, (d - c) // 2))
        elif m == 'X':
            q = odd.get(i, (a + b) // 2); left = walk(a, q, c, d); nodes[i] = ('X', q, left, walk(q, b, c, d), (a, b, c, d))
        else:
            q = odd.get(i, (c + d) // 2); low = walk(a, b, c, q); nodes[i] = ('Y', q, low, walk(a, b, q, d), (a, b, c, d))
        return i
    walk(*t['b'])
    return nodes, tiles


def tree_text(nodes, box, tile, chart, mirror):
    """tile(k) = the Lean name of tile k"""
    module, rows, spec = CHART[chart]; spec = module + '.' + spec; order = []

    def after(i):
        if len(nodes[i]) > 2: after(nodes[i][2]); after(nodes[i][3])
        order.append(i)
    after(0)
    out = ['noncomputable def %s : Int := %d' % x for x in zip(('xLo', 'xHi', 'yLo', 'yHi'), box)] + ['']
    for i in order:
        n = nodes[i]
        out.append('noncomputable def n%d : SheetTree := SheetTree.%s' % (i, 'leaf ' + tile(n[0]) if len(n) == 2 else 'split%s (%d) n%d n%d' % n[:4]))
    out += ['', 'noncomputable def tr : SheetTree := n0', '', 'theorem tr_box : tr.checkBox xLo xHi yLo yHi = true := by decide +kernel', '']
    for i in order:
        n = nodes[i]; seams = 'theorem n%d_s : checkSeamsFuel n%d (%d) (%d) (%d) (%d) = true := seamsFuel_' % ((i, i) + n[-1])
        good = 'theorem n%d_a : AllLeaves (fun T => checkTileG %s T = true) n%d := ' % (i, rows, i); apart = 'theorem n%d_z : AllLeaves (fun T => checkNZTile %s T = true) n%d := ' % (i, factors(chart), i)
        if len(n) == 2:
            out += [seams + 'leaf _ _ _ _ _', good + tile(n[0]) + '_ok'] + ([apart + tile(n[0]) + '_nz'] if mirror else [])
            continue
        k, _, l, r, b = n; p, q, ends = ('rightEdge', 'leftEdge', b[2:]) if k == 'X' else ('topEdge', 'botEdge', b[:2])
        out.append('theorem n%d_st : checkSeamStrip%sFuel (n%d.%s.length + n%d.%s.length + 1) n%d.%s n%d.%s (%d) (%d) = true := by decide +kernel' % ((i, k, l, p, r, q, l, p, r, q) + tuple(ends)))
        out += [seams + 'split%s n%d_s n%d_s n%d_st' % (k, l, r, i), good + 'And.intro n%d_a n%d_a' % (l, r)] + ([apart + 'And.intro n%d_z n%d_z' % (l, r)] if mirror else [])
    out += ['', 'theorem tr_seamsF : checkSeamsFuel tr xLo xHi yLo yHi = true := n0_s', 'theorem tr_seams : tr.checkSeams xLo xHi yLo yHi = true := checkSeamsFuel_sound tr_seamsF',
            'theorem tr_tiles : forall T, Membership.mem tr.leaves T -> checkTileG %s T = true := allLeaves_mem tr n0_a' % rows, '',
            'theorem tube_ok : HpG354L.TubeMasterV1.ValidTubeIS4 xLo xHi yLo yHi (sheetTubeC %s tr) := sheetTubeC_validTubeIS4 %s tr_box tr_tiles tr_seams' % (spec, spec), '']
    if mirror:
        by = 'sigma_tube_valid_E3K tube_ok' if chart == 'E3K' else 'sigma_tube_valid_sig %s rfl tube_ok' % spec
        out += ['theorem sig_ok : HpG354L.TubeMasterV1.ValidTubeIS4 xLo xHi yLo yHi (sigmaTubeSet (sheetTubeC %s tr)) := %s (allLeaves_mem tr n0_z)' % (spec, by), '']
    return out


# ---------------------------------------------------------------- the tiles
def tile(chart, kind, box, w, sky, change):
    """the text of a tile; change = (place, difference) for the few tiles whose solution had more digits than the text keeps"""
    ch = S.chart(chart); z, Y = S.corrected(S.polynomials(ch, box, w, kind == 3, sky), ()); r = S.radii_and_weights(ch, box, z, Y, w, str(kind), sky)
    if r is None: raise SystemExit('a tile does not pass its test')
    numbers = list(box) + [n for p, e in z for n in [m for c in p for m in c] + [e]] + [m for row in Y for l in row for c in l for m in c] + [r[0], r[1]] + list(r[2]) + [kind]
    for i, d in change: numbers[i] += d
    n = iter(numbers); take = lambda k: [next(n) for _ in range(k)]
    box = take(4); z = [([tuple(take(2)) for _ in range(10)], next(n)) for _ in range(7)]; Y = [[tuple(tuple(take(2)) for _ in range(3)) for _ in range(7)] for _ in range(7)]
    return S.t_tile(box, z, Y, next(n), next(n), take(7), next(n))


def solution(roots, k):
    """the 14 doubles of tile k: 128 bytes of seven bits each (the highest bit is always set, so that the table holds no letters by chance)"""
    n = 0
    for b in roots[128 * k:128 * k + 128]: n = n << 7 | b & 127
    return struct.unpack('<14d', n.to_bytes(112, 'big'))


def text(module, r, roots):
    """r = the line of the table for the tree or the pack; roots = the solutions of all tiles, 128 bytes each"""
    per, chart, sky = r.get('q', 24), r['c'], r.get('a') != 'H'; fast = r.get('g', False) if module.endswith('.Tree') else r['f']; opened = OPEN % CHART[chart][0]

    def tiles(t, boxes, first, last):
        out = []
        for i in range(first, last):
            q = t.get('p', 'S' if sky else 'H'); v = solution(roots, t['o'] + i); w = [S.Number(v[2 * k], v[2 * k + 1]) for k in range(7)]
            out += tile_text(tile(chart, t['k'], boxes[i], w, q[i if len(q) > 1 else 0] == 'S', t.get('x', {}).get(str(i), ())), 't%d' % (i - first), chart, t['s'])
        return out
    if r['m'] == module:                                         # a pack of small trees
        out, end = imports(chart), []
        for t in r['t']:
            nodes, boxes = cuts(t); out += ['namespace %s.Tree' % t['t'], 'section', opened, ''] + tiles(t, boxes, 0, len(boxes)) + tree_text(nodes, t['b'], lambda k: 't%d' % k, chart, t['s']) + ['end', 'end %s.Tree' % t['t'], '']
            end += axioms(t['t'], t['s'])
        out += end
    else:
        t = r['t'][0]; nodes, boxes = cuts(t); base = t['t']; part = lambda k: '%s.S%03d' % (base, k // per)
        if module.endswith('.Tree'):
            out = imports(chart, [part(k) for k in range(0, len(boxes), per)]) + ['namespace %s.Tree' % base, opened, ''] + tree_text(nodes, t['b'], lambda k: '%s.t%d' % (part(k), k % per), chart, t['s']) + ['end %s.Tree' % base, ''] + axioms(base, t['s'])
        else:
            i = int(module.rsplit('.S', 1)[1]) * per
            if i >= len(boxes): raise SystemExit('no such file: ' + module)
            out = imports(chart) + ['namespace %s' % module, opened, ''] + tiles(t, boxes, i, min(len(boxes), i + per)) + ['end %s' % module]
    s = '\n'.join(out) + '\n'
    if fast: s = 'import S3AFW_CtkFastV1\n' + re.sub(r'(theorem t\d+_ok : checkTileG \S+ t\d+ = true := )by decide \+kernel', r'\1S3AFW.CT.ok (by decide +kernel)', s)
    return s


def main():
    module, out = sys.argv[1:3]; key = re.sub(r'\.(?:S\d+|Tree)$', '', module)
    r = next((json.loads(l) for l in packed('trees.jsonl.zst').decode().splitlines() if l.startswith('{"m":"%s"' % key)), None)
    published = dict(l.split('\t') for l in packed('sums.tsv.zst').decode().splitlines()).get(module)
    if r is None or published is None: raise SystemExit('no such module: ' + module)
    s = text(module, r, packed('roots.bin.zst')).encode('ascii'); p = os.path.join(out, *module.split('.')) + '.lean'
    os.makedirs(os.path.dirname(p), exist_ok=True)
    part = '%s.part%d' % (p, os.getpid())                         # the name only when the file is whole: several calls may write into one folder
    with open(part, 'wb') as f: f.write(s)
    os.replace(part, p)
    if hashlib.sha256(s).hexdigest()[:16] != published: print(module + ': other digits than the published text', file=sys.stderr); sys.exit(3)


if __name__ == '__main__': main()
