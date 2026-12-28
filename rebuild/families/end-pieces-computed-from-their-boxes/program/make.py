#!/usr/bin/env python3
"""make.py MODULE OUT                  writes the Lean text of one module of this folder to OUT/<path>.lean
make.py --all OUT [PROCESSES]       writes all of them
make.py --names                     all names, one a line
make.py --check SUMS [PROCESSES]    writes nothing: computes every module named in the file SUMS (name TAB SHA-256) and compares"""
import bisect, hashlib, json, lzma, os, sys
from multiprocessing import Pool
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); sys.dont_write_bytecode = True
import forms
DATA = os.path.join(os.path.dirname(HERE), 'data'); T = {}; P = 'P1B4H1.'


def tables():
    if not T: T['index'] = json.load(open(os.path.join(DATA, 'index.json'))); T['forms'] = json.loads(lzma.open(os.path.join(DATA, 'forms.json.xz'), 'rt').read()); T['first'] = [x[0] for x in T['index']]; T['blocks'] = {}
    return T


def lines(b):
    """the lines of one block: module, form, values, marks"""
    t = tables()
    if b not in t['blocks']:
        _, at, n = t['index'][b]; f = open(os.path.join(DATA, 'lines.xz'), 'rb'); f.seek(at); R = {}
        for l in lzma.decompress(f.read(n)).decode().splitlines(): c = l.split('\t'); k = int(c[2]); R[P + c[0]] = t['forms'][int(c[1])], c[3:3 + k], c[3 + k:]
        if len(t['blocks']) > 3: t['blocks'].clear()
        t['blocks'][b] = R
    return t['blocks'][b]


def line(module): return lines(max(0, bisect.bisect_right(tables()['first'], module) - 1)).get(module)


def other(module): form, v, w = line(module); return forms.fill(module, form, v, [], None), w


def text(module, l=None):
    form, v, w = l or line(module)
    if not w: return forms.fill(module, form, v, w, None)
    import blocks; return forms.fill(module, form, v, w, lambda marks, t: blocks.block(marks, t, other))


def write(module, out):
    p = os.path.join(out, *module.split('.')) + '.lean'; os.makedirs(os.path.dirname(p), exist_ok=True); q = '%s.%d' % (p, os.getpid())
    with open(q, 'w', encoding='utf-8', newline='') as f: f.write(text(module))
    os.replace(q, p)


def job(a):
    """a short stretch of one block: written to OUT, or its SHA-256 sums"""
    b, i, n, out = a; m = list(lines(b))[i:i + n]
    if out:
        for x in m: write(x, out)
        return len(m)
    return [(x, hashlib.sha256(text(x).encode()).hexdigest()) for x in m]


def jobs(out, n=40):
    for b in range(len(tables()['index'])):
        for i in range(0, len(lines(b)), n): yield b, i, n, out


def named(a): return [(m, hashlib.sha256(text(m).encode()).hexdigest()) for m in a]


def main():
    a = sys.argv[1:]; lanes = int(a[2]) if len(a) > 2 else 4
    if a[:1] == ['--names']: print('\n'.join(m for b in range(len(tables()['index'])) for m in lines(b))); return
    if len(a) < 2: sys.exit(__doc__)
    if a[0] == '--all':
        with Pool(lanes) as W: print(sum(W.imap_unordered(job, jobs(a[1]))), 'texts written')
        return
    if a[0] == '--check':
        want = dict(l.split('\t')[:2] for l in open(a[1]).read().splitlines()); w = sorted(want); right = 0; bad = []
        with Pool(lanes) as W:
            for r in W.imap_unordered(named, [w[i:i + 40] for i in range(0, len(w), 40)]):
                for m, s in r: right += want[m] == s; bad += [m] * (want[m] != s)
        print(right, 'of', len(want), 'the same'); sys.exit('other: ' + ' '.join(sorted(bad)[:20]) if bad else 0)
    if not line(a[0]): sys.exit('%s is not a module of this folder' % a[0])
    write(a[0], a[1])


if __name__ == '__main__': main()
