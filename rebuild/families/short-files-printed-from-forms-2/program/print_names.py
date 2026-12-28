"""print_names.py NAMES OUT LANES : the texts of the modules in the file NAMES (one name a line), as print_files.py writes them; the forms are read once, and each block of the table once.
End code 1 when a name is not here; all others are written."""
import sys, os, bisect, collections, lzma, multiprocessing as mp
sys.dont_write_bytecode = True; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); import print_files as P


def path(out, name): return '%s/%s.lean' % (out, name.replace('.', '/'))


def block(a):
    """the wanted texts of block i; how many they are"""
    i, want, out = a; k, _, _, _, place, length = P.INDEX[i]; f = P.FORMS[k]; want = set(want); n = 0
    with open(P.DATA + '/table.tsv.xz', 'rb') as t: t.seek(int(place)); b = lzma.decompress(t.read(int(length))).decode()
    for l in b.split('\n'):
        if l.partition('\t')[0] in want:
            v = l.split('\t'); p = path(out, v[0]); os.makedirs(os.path.dirname(p), exist_ok=True); n += 1
            with open(p, 'wb') as g: g.write(P.F.text(f[int(v[1])], v[0], v[2:]).encode())
    return n


def main():
    names, out, lanes = sys.argv[1], sys.argv[2], int(sys.argv[3]); N = sorted({l.split('\t')[0].strip() for l in open(names, encoding='utf-8')} - {''}); os.makedirs(out, exist_ok=True); by = collections.defaultdict(list); J = []
    for m in N: by[P.key(m)].append(m)
    for i, x in enumerate(P.INDEX):
        L = by.get(x[0], []); L = L[bisect.bisect_left(L, x[1]):bisect.bisect_right(L, x[2])]
        if L: J.append((i, L, out))
    if lanes > 1 and len(J) > 1:
        with mp.Pool(min(lanes, len(J))) as p: n = sum(p.imap_unordered(block, J))
    else: n = sum(map(block, J))
    print('%d of %d texts' % (n, len(N)))
    if n < len(N): sys.exit('%d names are not here, for instance %s' % (len(N) - n, ' '.join([m for m in N if not os.path.exists(path(out, m))][:3])))


if __name__ == '__main__': main()
