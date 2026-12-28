#!/usr/bin/env python3
"""make.py MODULE OUT           writes the Lean text of one module of this folder to OUT/<path>.lean
make.py --part NAME OUT       writes all modules of one table, for instance  --part HX97P.MN9  (one tree) or  --part S3PC  (all files of leaves of one package)
make.py --list                all modules of the folder, one name a line

The files of leaves D000, D001, .. are computed out of the tables data/pairs/; all other modules of the trees HX97P.. are stored as they are in data/texts/.
Plain Python is enough, and every machine gives the same digits."""
import io, json, lzma, os, sys, tarfile
HERE = os.path.dirname(os.path.abspath(__file__)); DATA = os.path.join(os.path.dirname(HERE), 'data'); sys.path.insert(0, HERE)
import pairs
from polynomials import pack
from zeros import In


def table(part):
    """a table: one line JSON (streams; for each file its lists: leaves, signs, radius, kind of the matrix routines, bytes of each stream, a name if it is not that of the module), then one hexadecimal line a stream, file after file"""
    with lzma.open(os.path.join(DATA, 'pairs', part + '.xz'), 'rt', encoding='ascii') as f: h = json.loads(f.readline()); return h, [bytes.fromhex(f.readline()) for _ in h['streams']]


def computed(part, h, blob, which):
    at = [0] * len(blob); o = []; m = part + '.' + which
    for f, B in h['files'].items():
        for v in B:
            if f == which:
                s = In({k: b[a:a + n] for k, b, a, n in zip(h['streams'], blob, at, v['bytes'])}); x = v.get('cross', False)
                o.append((v.get('name', m), [pack(f) for f in pairs.decode(v['leaves'], s, v['signs'], v['processor'] == 'avx512', x)], v['signs'], v['radius'], x))
            at = [a + b for a, b in zip(at, v['bytes'])]
        if f == which: return m, pairs.text(m, o)


def stored(part, wanted=None):
    p = os.path.join(DATA, 'texts', part + '.tar.xz')
    if not os.path.exists(p): return
    with tarfile.open(p, 'r:xz') as t:
        for m in t:
            n = m.name[:-5].replace('/', '.')
            if wanted in (None, n): yield n, t.extractfile(m).read().decode('utf-8')


def parts(): return sorted(f[:-3] for f in os.listdir(os.path.join(DATA, 'pairs')) if f.endswith('.xz'))


def write(out, module, text):
    p = os.path.join(out, *module.split('.')) + '.lean'; os.makedirs(os.path.dirname(p), exist_ok=True); q = '%s.%d' % (p, os.getpid())
    with open(q, 'w', encoding='utf-8', newline='') as f: f.write(text)
    os.replace(q, p)


def main():
    a = sys.argv[1:]
    if a == ['--list']:
        for p in parts():
            for f in table(p)[0]['files']: print(p + '.' + f)
            for n, _ in stored(p): print(n)
        return
    whole = a[:1] == ['--part']
    if len(a) != 2 + whole: sys.exit(__doc__)
    name, out = a[-2:]; P = parts(); part = name if whole else next((p for p in P if name.startswith(p + '.')), None)
    if part not in P: sys.exit('%s is not a module of this folder' % name)
    which = name[len(part) + 1:]; h, blob = table(part); n = 0
    for f in h['files'] if whole else [which] if which in h['files'] else []: write(out, *computed(part, h, blob, f)); n += 1
    if whole or not n:
        for m, t in stored(part, None if whole else name): write(out, m, t); n += 1
    if not n: sys.exit('%s is not a module of this folder' % name)


if __name__ == '__main__': main()
