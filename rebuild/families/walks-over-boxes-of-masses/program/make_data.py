"""make_data.py TEXTS NAMES DATA LANES [FILES]: the tables of this folder out of the finished texts.
TEXTS = folder with A/B/C.lean, NAMES = one module name a line (their order is the order in the tables), FILES = files a block (default 400).
DATA/b<number>.xz: xz streams one behind the other, first a page in JSON {"heads": [..], "streams": [[name, packed bytes], ..]}, then the streams;
DATA/index.tsv: block TAB module.
The stream "text" holds the texts one behind the other, closed by a byte 1; a byte 0 stands where a walk integer was taken out."""
import collections, json, lzma, multiprocessing as mp, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import walks as W
if hasattr(sys, 'set_int_max_str_digits'):
    sys.set_int_max_str_digits(0)


def block(a):
    i, names, texts, data = a; out = collections.defaultdict(bytearray); left = 0
    for m in names:
        b = open('%s/%s.lean' % (texts, m.replace('.', '/')), 'rb').read(); assert b'\x00' not in b and b'\x01' not in b, m

        def one(x):
            nonlocal left
            n = int(x.group(2))
            if str(n).encode() == x.group(2) and W.apart(n, out):
                return x.group(1) + b'\x00' + x.group(3)
            left += 1
            return x.group(0)
        out['text'] += W.WALK.sub(one, b) + b'\x01'
    T, H = W.close({k: v for k, v in sorted(out.items()) if v}); P = [(k, lzma.compress(v, preset=9)) for k, v in T.items()]
    with open('%s/b%03d.xz' % (data, i), 'wb') as f:
        f.write(lzma.compress(json.dumps({'heads': H, 'streams': [[k, len(b)] for k, b in P]}).encode()))
        for k, b in P:
            f.write(b)
    return i, len(names), left, sum(len(b) for _, b in P), {k: (len(out[k]), len(b)) for k, b in P}


if __name__ == '__main__':
    texts, names, data, lanes = sys.argv[1:5]; size = int(sys.argv[5]) if len(sys.argv) > 5 else 400; N = open(names).read().split(); os.makedirs(data, exist_ok=True)
    T = [(i, N[a:a + size], texts, data) for i, a in enumerate(range(0, len(N), size))]; s = collections.Counter(); raw = collections.Counter(); tot = left = 0
    with mp.Pool(int(lanes)) as p:
        for i, n, l, z, k in p.imap_unordered(block, T):
            tot += z; left += l
            for x, (r, b) in k.items():
                raw[x] += r; s[x] += b
    open(data + '/index.tsv', 'w').write(''.join('%d\t%s\n' % (i, m) for i, n, _, _ in T for m in n))
    print('blocks', len(T), 'files', len(N), 'packed MB %.1f' % (tot / 1e6), 'integers left as they are', left)
    for x, b in s.most_common(12):
        print('  stream %-5s %9.1f MB -> %8.1f MB' % (x, raw[x] / 1e6, b / 1e6))
