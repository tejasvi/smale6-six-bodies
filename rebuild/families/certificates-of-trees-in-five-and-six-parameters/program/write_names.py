"""write_names.py NAMES OUT LANES : the texts of the modules in the file NAMES (one name a line), as write_files.py writes them; each block of the tables is read once, each text is held against its published SHA-256.
End code 3 when one differs, 1 when a name is not here; all others are written."""
import sys, os, bisect, hashlib, multiprocessing as mp
sys.dont_write_bytecode = True; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); import write_files as W


def block(a):
    """the wanted texts of block i; how many they are, and which of them differ"""
    i, want, out = a; n = 0; bad = []
    for name, t, s in W.texts(i, set(want).__contains__):
        b = t.encode(); n += 1; bad += [name] if hashlib.sha256(b).hexdigest() != s else []
        with open('%s/%s.lean' % (out, name), 'wb') as f: f.write(b)
    return n, bad


def main():
    names, out, lanes = sys.argv[1], sys.argv[2], int(sys.argv[3]); N = sorted({l.split('\t')[0].strip() for l in open(names, encoding='utf-8')} - {''}); os.makedirs(out, exist_ok=True); J = []; n = 0; bad = []
    for i, a in enumerate(W.INDEX):
        L = N[bisect.bisect_left(N, a[0]):bisect.bisect_right(N, a[1])]
        if L: J.append((i, L, out))
    if lanes > 1 and len(J) > 1:
        with mp.Pool(min(lanes, len(J))) as p: R = p.map(block, J, chunksize=1)
    else: R = list(map(block, J))
    for k, b in R: n += k; bad += b
    print('%d of %d texts, %d with their published SHA-256' % (n, len(N), n - len(bad)))
    if bad: sys.stderr.write('other than published: %s\n' % ' '.join(bad[:3])); sys.exit(3)
    if n < len(N): sys.exit('%d names are not here, for instance %s' % (len(N) - n, ' '.join([m for m in N if not os.path.exists('%s/%s.lean' % (out, m))][:3])))


if __name__ == '__main__': main()
