"""print_texts.py DATA MODULE OUT   writes the Lean text of MODULE to OUT/<its path>.lean
print_texts.py DATA all OUT [LANES]   writes all of them
print_texts.py DATA check SUMS [LANES]   prints all in memory and holds them against SUMS (module TAB SHA-256)"""
import collections, hashlib, json, lzma, multiprocessing as mp, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import walks as W
if hasattr(sys, 'set_int_max_str_digits'):
    sys.set_int_max_str_digits(0)


def streams(path):
    b = open(path, 'rb').read(); d = lzma.LZMADecompressor(); L = json.loads(d.decompress(b)); a = len(b) - len(d.unused_data); S = {}
    for k, n in L['streams']:
        S[k] = lzma.decompress(b[a:a + n]); a += n
    return W.open_(S, L['heads'])


def texts(path):
    """all texts of one block, in the order of the index"""
    S = streams(path); at = collections.Counter()
    for t in S['text'].split(b'\x01')[:-1]:
        p = t.split(b'\x00'); r = [p[0]]
        for x in p[1:]:
            r += [str(W.together(S, at)).encode(), x]
        yield b''.join(r)


def write(out, m, b):
    f = '%s/%s.lean' % (out, m.replace('.', '/')); os.makedirs(os.path.dirname(f), exist_ok=True)
    with open(f, 'wb') as g:
        g.write(b)


def job(a):
    data, i, names, out, sums = a; right = wrong = 0
    for m, b in zip(names, texts('%s/b%03d.xz' % (data, i)), strict=True):
        if out:
            write(out, m, b)
        if sums:
            if hashlib.sha256(b).hexdigest() == sums[m]:
                right += 1
            else:
                wrong += 1
    return right, wrong, len(names)


if __name__ == '__main__':
    data, what, out = sys.argv[1:4]; lanes = int(sys.argv[4]) if len(sys.argv) > 4 else 1; B = collections.defaultdict(list)
    for l in open(data + '/index.tsv'):
        i, m = l.rstrip('\n').split('\t'); B[int(i)].append(m)
    if what in ('all', 'check'):
        S = dict(l.rstrip('\n').split('\t')[:2] for l in open(out)) if what == 'check' else {}
        T = [(data, i, n, '' if S else out, {m: S[m] for m in n} if S else None) for i, n in B.items()]
        with mp.Pool(lanes) as p:
            r = [sum(x) for x in zip(*p.imap_unordered(job, T))]
        print('files', r[2], 'right %d wrong %d' % (r[0], r[1]) if S else 'written'); sys.exit(1 if r[1] else 0)
    for i, n in B.items():
        if what in n:
            for m, b in zip(n, texts('%s/b%03d.xz' % (data, i))):
                if m == what:
                    write(out, m, b); sys.exit(0)
    sys.exit('no such module in this folder: ' + what)
