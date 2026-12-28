"""band.py KERNEL.so NUMBERS.so DATA OUT MODULE ..: writes the Lean texts of the named modules BLZ.<..>, BLZE.<..> to OUT/<path>.lean.
A module of cells (names ending in c<number>) is made anew: every cell from its box, its recorded start point and its setting (cells.py).
All other modules (trees over the cells, exclusions, joins) are short and are kept as they are in data/short.xz.
MODULE may also be   all:<beginning>   for every module whose name begins so.
End: 0 all written, 1 a name is not known, 3 the compiler changed the order of the operations (nothing is written then)."""
import json, lzma, os, re, sys
H = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [H]
CELL = re.compile(r'((BLZE?)\.((Z\d+)([bc][23])c\d+))')

# The kind of the last digits of a family (cells.py): a = AMD processor with AVX-512, b = Intel processor with AVX-512, c = without AVX-512.
# The kind of a family that is not named here is a.
FAMILY = {
    'BLZE.Z1064b3': 'b', 'BLZE.Z1224c3': 'b',
    'BLZE.Z1103b3': 'c', 'BLZE.Z1113b3': 'c', 'BLZE.Z1277c3': 'c',
}
TRIAL = 'da17118a2e086494a676cb89f1da30cd556628e3ae4a64e43b63bec62c3afb2d'


def lines(path):
    with lzma.open(path, 'rt', encoding='utf-8') as f:
        for l in f:
            yield json.loads(l)


def put(out, module, text):
    p = '%s/%s.lean' % (out, module.replace('.', '/'))
    os.makedirs(os.path.dirname(p), exist_ok=True)
    q = '%s.%d' % (p, os.getpid())
    with open(q, 'w', encoding='utf-8') as f:
        f.write(text)
    os.replace(q, p)


def cell_files(data, out, families, want):
    """the modules of cells of these families, one after the other"""
    import cells, charts
    frame = json.load(open(data + '/frame.json', encoding='utf-8'))
    kernels, n = {}, 0
    for f in families:
        for module, rows in lines('%s/cells_%s.xz' % (data, f)):
            if not want(module):
                continue
            _, pk, md, zero, ch = CELL.fullmatch(module).groups()
            kind = FAMILY.get(f, 'a')
            if (ch, kind) not in kernels:
                kernels[ch, kind] = cells.Kernel(charts.ROWS[ch], kind)
            K = kernels[ch, kind]
            v = dict(pk=pk, md=md, zero=zero, ch=ch, first=rows[0][0], source=frame['source'].get(f, 'CELLS_%s_BD1_%s.jsonl' % (ch, zero)))
            t = [frame['head'] % v]
            for number, box, start, factors, floor, least in rows:
                box = box.split()
                M = cells.model(K, box, start)
                assert not isinstance(M, str), (module, number, M)
                radii = K.radii(M, cells.FACTORS[factors], cells.FLOORS[floor], cells.LEAST[least])
                assert radii is not None, (module, number, 'no radii')
                t.append(cells.cell_text('L' + ch, number, box, M, radii, K))
            put(out, module, ''.join(t) + frame['tail'] % v)
            n += 1
    return n


def main():
    kernel, numbers, data, out, names = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4], sys.argv[5:]
    exact, begin = {w for w in names if not w.startswith('all:')}, tuple(w[4:] for w in names if w.startswith('all:'))
    want = lambda m: m in exact or bool(begin) and m.startswith(begin)
    known = sorted(f[6:-3] for f in os.listdir(data) if f.startswith('cells_'))
    families = [f for f in known if any(m.startswith(f + 'c') for m in exact) or any(f.startswith(b) or b.startswith(f) for b in begin)]
    if families:
        import cells
        cells.load(kernel, numbers, data + '/matrices.xz')
        if cells.trial() != TRIAL:
            print('numbers.c does not keep the order of the operations on this machine: the texts would have other last digits. Compile it without optimisation.')
            return 3
    if begin or any(not CELL.fullmatch(m) for m in exact):
        n = 0
        for module, text in lines(data + '/short.xz'):
            if want(module):
                put(out, module, text)
                n += 1
        print('short files:', n, flush=True)
    if families:
        print('files of cells:', cell_files(data, out, families, want), flush=True)
    missing = [m for m in exact if not os.path.exists('%s/%s.lean' % (out, m.replace('.', '/')))]
    if missing:
        print('no such module:', *missing[:5])
    return 1 if missing else 0


if __name__ == '__main__':
    sys.exit(main())
