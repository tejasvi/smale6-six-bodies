"""all.py OUT LANES

Every module of the families at once, each held against the SHA-256 of the text as it was compiled; at the end the names of those that differ and
the counts. If OUT ends in .tsv only the sums are written there (module TAB sum); otherwise the texts go to OUT/<path>.lean.
"""
import hashlib
import multiprocessing
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.dont_write_bytecode = True
import deep_trees as D  # noqa: E402


def modules(line):
    f = line.split('\t', 5)
    if f[1].startswith('deep:tiles'): return [f[0]]
    tiles, per = len(re.findall(r'[03]', re.sub(r'[XY]-?\d+;', '', f[4]))), int(f[2])
    tree = f[1].split(':')[1] if f[1].startswith('deep:') else 'Tree'
    return ['%s.S%03d' % (f[0], k) for k in range((tiles + per - 1) // per)] + [f[0] + '.' + tree]


def one(job):
    k, module = job
    text = D.text_of(LINES[k], module).encode('ascii')
    if not SUMS: D.write(module, OUT, text)
    return module, hashlib.sha256(text).hexdigest()


def main():
    global OUT, SUMS, LINES
    OUT, lanes = sys.argv[1], int(sys.argv[2]); SUMS = OUT.endswith('.tsv')
    families = sorted(f[:-13] for f in os.listdir(D.DATA) if f.endswith('_sums.tsv.zst'))
    LINES = [l.decode() for f in families for l in D.unpacked(f + '.tsv.zst')]
    jobs = [(k, m) for k, l in enumerate(LINES) for m in modules(l)]
    with multiprocessing.get_context('fork').Pool(lanes) as p: rows = list(p.imap_unordered(one, jobs, chunksize=4))
    for f in families:
        for m, text in D.saved(f):
            if not SUMS: D.write(m, OUT, text)
            rows.append((m, hashlib.sha256(text).hexdigest()))
    if SUMS:
        with open(OUT, 'w') as o: o.write(''.join('%s\t%s\n' % r for r in sorted(rows)))
    known, seen = {m: h for f in families for m, h in D.sums(f).items()}, dict(rows)
    other = sorted(m for m in seen if known.get(m) != seen[m])
    for m in other: print('OTHER THAN COMPILED', m)
    print('texts %d, equal to the compiled ones %d, other %d, missing %d' % (len(seen), len(seen) - len(other), len(other), len(set(known) - set(seen))))
    if other or len(seen) != len(known): raise SystemExit(3)


if __name__ == '__main__':
    main()
