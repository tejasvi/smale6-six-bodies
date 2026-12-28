#!/usr/bin/env python3
"""make_text.py: the Lean texts of files of packed tight records, made again out of the tables in data/.
  one   DATA OUT MODULE               one text -> OUT/<path>.lean, held against its SHA-256
  all   DATA OUT LANES [PATTERN]      every text whose name fits the regular expression
  check DATA LANES [PATTERN] [EVERY]  every (EVERY = 10: each tenth) text is made in memory and held against its SHA-256; nothing is written
  sums  DATA LANES FILE               the same for every text; FILE gets one line a text: module TAB SHA-256 of the text as it was made now
  names DATA                          every module with its SHA-256
DATA: index.tsv.xz (module, number of its block, SHA-256), files-NN.xz (one line a file, see record_text.py).  Python 3.9 or newer, standard library only."""
import sys, os, re, json, lzma, hashlib, time
sys.dont_write_bytecode = True
from concurrent.futures import ProcessPoolExecutor
import record_text
getattr(sys, 'set_int_max_str_digits', lambda n: None)(0)


def index(data): return [l.split('\t') for l in lzma.open(data + '/index.tsv.xz', 'rt').read().splitlines()]


def block(data, no, want):
    for l in lzma.open('%s/files-%s.xz' % (data, no), 'rt', encoding='utf-8'):
        n = l[9:l.index('"', 9)]; assert l.startswith('{"name":"')
        if n in want: yield n, json.loads(l)


def work(a):
    data, no, want, out = a; r = []
    for n, d in block(data, no, want):
        try: b = record_text.lines(d).encode('utf-8'); h = hashlib.sha256(b).hexdigest(); ok = h == want[n]
        except Exception as ex: r.append((n, False, '%s: %s' % (type(ex).__name__, ex), 0, '-')); continue
        if out: p = '%s/%s.lean' % (out, n.replace('.', '/')); os.makedirs(os.path.dirname(p), exist_ok=True); open(p, 'wb').write(b)
        r.append((n, ok, 'the same bytes' if ok else 'OTHER BYTES', len(b), h))
    return r


def many(data, out, lanes, pat, every, sums=None):
    J = {}; t = time.time(); ok, bad, n, z = 0, [], 0, 0
    for k, (m, no, s) in enumerate(index(data)):
        if k % every == 0 and (not pat or re.search(pat, m)): J.setdefault((no, k // 20), {})[m] = s
    raw = open(sums, 'w') if sums else None
    with ProcessPoolExecutor(lanes) as ex:
        for r in ex.map(work, [(data, no, w, out) for (no, _), w in J.items()]):
            if raw: raw.write(''.join('%s\t%s\n' % (x[0], x[4]) for x in r))
            for m, g, f, b, _ in r: n += 1; z += b; ok += g; bad += [] if g else [(m, f)]
            if n % 400 < len(r): print('%d of %d texts, %d the same, %d not, %.0f s' % (n, sum(map(len, J.values())), ok, len(bad), time.time() - t), flush=True)
    if raw: raw.close()
    for b in bad[:50]: print('NOT THE SAME', *b)
    print('END', ok, 'texts the same bytes,', len(bad), 'not, %d bytes of text, %.0f s' % (z, time.time() - t)); return 1 if bad or not n else 0


def main():
    m, data, *a = sys.argv[1:]
    if m == 'names': print('\n'.join('%s\t%s' % (n, s) for n, _, s in index(data))); return 0
    if m == 'one':
        w = [(no, {n: s}) for n, no, s in index(data) if n == a[1]]
        if not w: sys.exit('no module %s in these tables' % a[1])
        (n, ok, f, *_), = work((data, w[0][0], w[0][1], a[0])); print(n, f); return 0 if ok else 1
    if m == 'all': return many(data, a[0], int(a[1]), a[2] if len(a) > 2 else '', 1)
    if m == 'sums': return many(data, None, int(a[0]), '', 1, a[1])
    if m == 'check': return many(data, None, int(a[0]), a[1] if len(a) > 1 else '', int(a[2]) if len(a) > 2 else 1)
    sys.exit(__doc__)


if __name__ == '__main__': sys.exit(main())
