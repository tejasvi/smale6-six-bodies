"""write.py MODULE OUT        the Lean text of MODULE at OUT/<its path>.lean
write.py all OUT [LAYER ..]  every text (or those of the named layers: the first two parts of a module name), LANES processes (environment, default 1)

A text is a template with its row of a table (data/texts, format in fill.py). In the files R0, R1, .. the template holds marks in place of the long numbers; these are computed (branch.py, records.py) from the
equations (data/charts/rows.json.xz) and from
data/records/<layer>.<nnn>.xz: a line of JSON (texts, number of records of each, [number of corrections, their width]), then in hexadecimal digits the columns of all records, byte plane by byte plane: 14 doubles of the root (7 real
parts, 7 imaginary parts), 14 radii (12 bytes), the number of corrections of each record (2 bytes), and the corrections: place (2 bytes), difference (sign in the last bit).
data/records/index.json: for every layer the first text of each of its files."""
import sys, os, json, lzma, bisect
HERE = os.path.dirname(os.path.abspath(__file__)); DATA = os.path.join(os.path.dirname(HERE), 'data'); sys.path.insert(0, HERE); sys.dont_write_bytecode = True
if hasattr(sys, 'set_int_max_str_digits'): sys.set_int_max_str_digits(0)
import fill as FL
import numpy as np, branch, records
_TX, _CH, _RI, _RC = None, {}, None, {}


def chart(name):
    """the equations of a class of solutions"""
    global _TX
    if _TX is None: _TX = json.loads(lzma.open(DATA + '/charts/rows.json.xz').read())
    if name not in _CH: _CH[name] = branch.Chart(_TX[name]['rows'], _TX[name]['k'])
    return _CH[name]


def table(module):
    """the table that holds the records of a text"""
    global _RI
    if _RI is None: _RI = json.load(open(DATA + '/records/index.json'))
    X = _RI[FL.layer(module)]; f = X[bisect.bisect_right([x[0] for x in X], module) - 1][1]
    if f not in _RC:
        _RC.clear(); b = lzma.open(DATA + '/records/' + f).read(); i = b.index(b'\n'); h = json.loads(b[:i]); b = bytes.fromhex(b[i + 1:].decode()); N = sum(h['records']); nc, wc = h['corrections']; p = 0; A = []
        for n, k, c in ((N, 14, 8), (N, 14, 12), (N, 1, 2), (nc, 1, 2), (nc, 1, wc)): A.append(np.frombuffer(b, dtype=np.uint8, count=n * k * c, offset=p).reshape(k, c, n).transpose(2, 0, 1)); p += n * k * c
        assert p == len(b); z = np.frombuffer(A[0].tobytes(), dtype='<f8').reshape(N, 14); num = lambda a: [int.from_bytes(x.tobytes(), 'little') for x in a]; at = [0]
        for x in num(A[2]): at.append(at[-1] + x)
        cor = [(x, (y >> 1) ^ -(y & 1)) for x, y in zip(num(A[3]), num(A[4]))]; P = {}; i = 0
        for m, n in zip(h['texts'], h['records']): P[m] = (i, n); i += n
        _RC[f] = (P, z, A[1], at, cor)
    return _RC[f]


def rows(module):
    """the rows of a text: (root, radii, corrections)"""
    P, z, r, at, cor = table(module); i, n = P[module]
    return [(np.array([complex(z[q, a], z[q, 7 + a]) for a in range(7)]), [int.from_bytes(r[q, a].tobytes(), 'little') for a in range(14)], cor[at[q]:at[q + 1]]) for q in range(i, i + n)]


def job(a):
    module, text, out = a; FL.write(out, module, records.fill(text, rows(module), chart) if records.MARKED in text else text); return 1


def main():
    if sys.argv[1] != 'all': return job((sys.argv[1], FL.text(DATA + '/texts', sys.argv[1]), sys.argv[2]))
    import multiprocessing as mp
    out = sys.argv[2]; idx = json.load(open(DATA + '/texts/index.json')); n = 0; unknown = [l for l in sys.argv[3:] if l not in idx]
    if unknown: sys.exit('no such group: ' + ' '.join(unknown))
    with mp.get_context('fork').Pool(int(os.environ.get('LANES', '1'))) as P:
        for l in sys.argv[3:] or sorted(idx):
            T = {}
            for t, L, H, C in FL.blocks(DATA + '/texts/' + idx[l]):
                parts = FL.PLACE.split(t)
                for i, x in enumerate(L): m = H[i] + '.' + x; T[m] = FL.fill(parts, m, [q[i] for q in C])
            n += sum(P.imap_unordered(job, ((m, T[m], out) for m in sorted(T)), 16))
    print(n, 'files written')


if __name__ == '__main__': main()
