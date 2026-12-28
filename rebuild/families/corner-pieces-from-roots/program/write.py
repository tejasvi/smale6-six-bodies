"""write.py MODULE OUT        the Lean text of MODULE at OUT/<its path>.lean
write.py all OUT [LAYER ..]  every text (or those of the named layers: the first two parts of a module name), LANES processes (environment, default 1)

A text is a template with its row of a table (data/texts); where it holds records of roots, their numbers are computed (crec.py, marks.py, branch.py, series.c) from data/records and data/charts:
data/records/<layer>.<nnn>.xz: a line of JSON (texts, number of records of each, form of each, setting of each, width, corrections, mask), then, every byte mixed (exclusive or) with the mask, the columns of all records, byte plane by byte plane: 14 doubles of the root (7 real parts, 7 imaginary
parts), 14 radii (12 bytes), 14 small numbers of the rectangle (width bytes, sign in the last bit), for the oldest form (B) 14 more integers of 12 bytes, the number of corrections of each record (2 bytes), and the corrections: place (2 bytes), difference.

SETTINGS. The files were made with numpy, whose matrix routines (OpenBLAS) give other last digits on processors with AVX-512 than on those with AVX2 only. Setting x = the first kind, h = the second. series.c writes out the steps of both kinds, so the same bytes come out on every processor."""
import sys, os, json, lzma, bisect, struct
HERE = os.path.dirname(os.path.abspath(__file__)); DATA = os.path.join(os.path.dirname(HERE), 'data'); sys.path.insert(0, HERE); sys.dont_write_bytecode = True; sys.set_int_max_str_digits(0)
import fill as FL, crec, marks, branch
_TX, _CH, _RI, _RC = {}, {}, {}, {}


def chart(m, k):
    if m == 'NPMPP2.FRM.kfF': m = 'NPMPP2L.KeyFRM'
    if (m, k) not in _CH:
        if m not in _TX: _TX[m] = json.loads(lzma.open(DATA + '/charts/rows.json.xz').read())[m] if k is None else crec.charts_of(lzma.open(DATA + '/charts/' + m + '.lean.xz').read().decode())
        _CH[m, k] = branch.Chart(_TX[m]['rows'], _TX[m]['k']) if k is None else branch.Chart(_TX[m][k][1])
    return _CH[m, k]


def table(module):
    """the table that holds the records of a text: head, where each text begins, the bytes, the places of the columns in them, where the corrections of each record begin"""
    if not _RI: _RI.update(json.load(open(DATA + '/records/index.json')))
    X = _RI[FL.layer(module)]; f = X[bisect.bisect_right([x[0] for x in X], module) - 1][1]
    if f not in _RC:
        _RC.clear(); b = lzma.open(DATA + '/records/' + f).read(); i = b.index(b'\n') + 1; h = json.loads(b[:i]); b = b[i:].translate(bytes(v ^ h['mask'] for v in range(256)))
        N = sum(h['records']); NB = sum(n for n, g in zip(h['records'], h['forms']) if g == 'B'); nc, wc = h['corrections']; at = [0]; P = {}; i = j = 0
        for n, c in ((N, 112), (N, 168), (N, 14 * h['width']), (NB, 168), (N, 2), (nc, 2), (nc, wc)): at.append(at[-1] + n * c)
        assert at[-1] == len(b); m = at[4]; fix = [0]
        for x, y in zip(b[m:m + N], b[m + N:m + 2 * N]): fix.append(fix[-1] + x + 256 * y)
        assert fix[-1] == nc
        for m, n, g, s in zip(h['texts'], h['records'], h['forms'], h['settings']): P[m] = (i, n, j if g == 'B' else None, s); i += n; j += n if g == 'B' else 0
        _RC[f] = (h, P, b, at, fix)
    return _RC[f]


def records(module):
    """the rows of a text: (root, radii, small numbers of the rectangle, 14 further integers or None, corrections), and its setting"""
    h, P, b, at, fix = table(module); i, n, j, s = P[module]; o = []
    N, NB, nc = len(fix) - 1, (at[4] - at[3]) // 168, fix[-1]
    row = lambda q, k, m: b[at[k] + q:at[k + 1]:m]                                                  # row q of the block k, which has m rows
    ints = lambda x: [int.from_bytes(x[len(x) // 14 * a:len(x) // 14 * (a + 1)], 'little') for a in range(14)]
    sign = lambda v: (v >> 1) ^ -(v & 1)
    for q in range(n):
        o.append((struct.unpack('<14d', row(i + q, 0, N)), ints(row(i + q, 1, N)), [sign(v) for v in ints(row(i + q, 2, N))], ints(row(j + q, 3, NB)) if j is not None else None,
                  [(int.from_bytes(row(c, 5, nc), 'little'), sign(int.from_bytes(row(c, 6, nc), 'little'))) for c in range(fix[i + q], fix[i + q + 1])]))
    return o, s


def finish(module, text, lu):
    """lu: function that gives the text of the module with the parameter boxes of the same cell"""
    if not marks.MARKED.search(text): return text
    rows, kind = records(module); return marks.fill(text, rows, marks.boxes(lu()) if '@L' in text else {}, chart, kind)


def job(a):
    module, text, lu, out = a; FL.write(out, module, finish(module, text, lambda: lu)); return 1


def main():
    if len(sys.argv) < 3: sys.exit(__doc__)
    module, out = sys.argv[1:3]; T = DATA + '/texts'
    if module != 'all': return FL.write(out, module, finish(module, FL.text(T, module), lambda: FL.text(T, module.rsplit('.', 1)[0] + '.LU')))
    import multiprocessing as mp
    idx = json.load(open(T + '/index.json')); n = 0; branch.library(3); branch.library(4)
    with mp.get_context('fork').Pool(int(os.environ.get('LANES', '1'))) as P:
        for l in sys.argv[3:] or sorted(idx):
            W = {}
            for t, L, H, C in FL.blocks(T + '/' + idx[l]):
                parts = FL.PLACE.split(t)
                for i, x in enumerate(L): m = H[i] + '.' + x; W[m] = FL.fill(parts, m, [q[i] for q in C])
            n += sum(P.imap_unordered(job, ((m, W[m], W.get(m.rsplit('.', 1)[0] + '.LU') if '@L' in W[m] else None, out) for m in sorted(W)), 8))
    print(n, 'files written')


if __name__ == '__main__': main()
