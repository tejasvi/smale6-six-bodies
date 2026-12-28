#!/usr/bin/env python3
"""trees.py: writes 3,482 leaf files C143L1.E4.L.* again, byte for byte: those with certificates from the search for the best tree of cuts.

    python3 trees.py one MODULE OUT       one file, at OUT/C143L1/E4/L/...
    python3 trees.py all OUT LANES        all files
    python3 trees.py check SUMS LANES     writes nothing: every text is made and its SHA-256 held against SUMS (module TAB sha256)
    python3 trees.py sums OUT LANES       every text is written to a scratch file and read back; OUT: module TAB SHA-256 of the bytes read

2,978 files: cuts.cpp finds the best tree for a whole cell and writes a certificate for every leaf. data/texts.tsv.xz has a line @ for every root: cell, chart, number of the root, compiled form of cuts.cpp
(A, B, C, D), limits of the cuts (- = its own), number of leaves; below it the files of the root: name behind C143L1.E4.L., form of the proofs, number of the writer, first leaf in the run, number of leaves.
504 files: the leaves come from the first search (leaves.py), some of them with single numbers of a second one. data/<chart>.tsv.xz has their boxes and starts, and these numbers as differences.
"""
import hashlib, json, lzma, multiprocessing, os, re, shutil, subprocess, sys, tempfile
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import leaves, split_wide
from leaves import HERE, NAME, pack, put, scratch, text
def stop(s): print(s, file=sys.stderr); sys.exit(3)
def wide():
    """does this processor have AVX-512 (x86-64-v4)? NO_AVX512=1 in the environment: act as if it had not"""
    try: f = set(re.search(r'^flags\s*:(.*)$', open('/proc/cpuinfo').read(), re.M).group(1).split())
    except (OSError, AttributeError): return False
    return {'avx512f', 'avx512bw', 'avx512cd', 'avx512dq', 'avx512vl'} <= f and not os.environ.get('NO_AVX512')
def build(folder, forms='ABCD', first=True):
    """links the compiled forms of cuts.cpp (assembler text) and compiles the two C files of leaves.py"""
    c = next((x for x in (os.environ.get('CXX'), 'g++', 'c++') if x and shutil.which(x)), None)
    if forms and not c: stop('needs g++ (its packages bring the two libraries along, libquadmath and GMP)')
    for x in forms:
        s = folder + '/cuts_%s.s' % x; t = lzma.open(HERE + '/program/cuts_%s.s.xz' % x, 'rt').read()
        if x != 'C' and not wide(): t = '\n'.join(split_wide.Text(t.rstrip('\n').split('\n')).write()) + '\n'          # the same operations on 256 bits
        open(s, 'w').write(t)
        for g in ('-l:libgmp.so.10', '-lgmp'):
            r = subprocess.run([c] + (['-ffast-math', s] if x in 'AD' else ['-O2', '-ffp-contract=off', s, HERE + '/program/quotient.cpp']) + ['-o', s[:-2], '-lquadmath', g], capture_output=True, text=True)
            if r.returncode == 0: break
        else: stop('g++ could not link cuts_%s.s (needs an x86-64 processor, libquadmath and GMP):\n%s' % (x, r.stderr[-600:]))
    if first: leaves.cc(folder)
def inputs(folder):
    j = json.loads(lzma.open(HERE + '/data/search.json.xz').read())
    for k, e in (('charts', '.chart'), ('cells', '.cell')):
        for n, t in j[k].items(): open(folder + '/' + n + e, 'w').write(t)
def roots():
    R = []
    with lzma.open(HERE + '/data/texts.tsv.xz', 'rt') as f:
        for l in f:
            a = l.rstrip('\n').split('\t')
            if a[0] == '@': R.append((a[1:], []))
            else: R[-1][1].append((NAME + a[0], a[1], a[2], int(a[3]), int(a[4])))
    return R
def numbers(D):
    """the 642 numbers of a certificate in the order of the file: centre and half widths of the box, zero, radii, slopes V, inverse Y, its slopes Y1"""
    return D['pc'] + D['h'] + D['cR'] + D['cI'] + D['rR'] + D['rI'] + [v for r in D['V'] for v in r] + [v for r in D['Y'] for v in r] + [v for m in D['Y1'] for r in m for v in r]
def search(folder, root):
    cell, chart, seed, form, lim, n = root; out = '%s/run%d.json' % (folder, os.getpid()); L = []
    r = subprocess.run([folder + '/cuts_' + form, folder + '/' + chart + '.chart', folder + '/' + cell + '.cell', seed, out] + ([] if lim == '-' else lim.split(' ')), capture_output=True)
    if r.returncode == -4: raise ArithmeticError('cuts.cpp needs a processor with AVX2 and FMA (since about 2013)')
    with open(out) as f:
        for l in f:
            x = json.loads(re.sub(r'"idx": (\w+)', r'"idx": "\1"', l, count=1))
            if 'D' in x: L.append((x['chart_box'][0] + x['chart_box'][1], numbers(x['D'])))
    open(out, 'w').close()
    if len(L) != int(n): raise ArithmeticError('%d leaves in place of %s' % (len(L), n))
    return L
def rectangle(L):
    """the smallest rectangles that hold the unknowns 2 to 6 over all leaves of the root: centre -+ (slopes times half widths of the box, rounded up, + radius)"""
    o = []
    for u in range(1, 6):
        for i in (u, 6 + u): w = [(n[6 + i], -(-sum(abs(n[30 + 3 * i + t]) * n[3 + t] for t in range(3)) >> 80) + n[18 + i]) for _, n in L]; o += [min(c - a for c, a in w), max(c + a for c, a in w)]
    return o
def texts(folder, r, only=None):
    L = search(folder, r[0]); rc = rectangle(L); c = leaves.charts1(r[0][1])
    for m, form, ed, first, n in r[1]:
        if only in (None, m): P = L[first:first + n]; W = max(max(map(abs, x[1])) for x in P).bit_length() + 2; yield m, text(form, m, ed, c, W, [pack(x[1], W) for x in P], [x[0] for x in P], rc)
def tables(): return sorted(c for c in leaves.charts() if os.path.exists(HERE + '/data/%s.tsv.xz' % c))
def many(a):
    kind, x, folder, out, sums, tmp = a; done = []; bad = []; names = [t[0] for t in x[1]] if kind == 'root' else [r[0] for r in x[1]]
    def one():
        if kind == 'root': yield from texts(folder, x)
        else:
            for r in x[1]: yield leaves.make((x[0], r, folder))
    try:
        for m, t in one():
            h = scratch(tmp, t) if tmp else hashlib.sha256(t.encode()).hexdigest(); done.append((m, h))
            if out: put(out, m, t)
            if sums is not None and h != sums.get(m): bad.append((m, 'another sum'))
    except Exception as e: bad += [(m, repr(e)[:200]) for m in names if m not in {d[0] for d in done}]
    return len(names), bad, done
def main(v):
    if len(v) != 4 or v[1] not in ('one', 'all', 'check', 'sums'): sys.exit(__doc__)
    with tempfile.TemporaryDirectory() as tmp:
        folder = os.environ.get('TREES_BIN') or tmp             # a folder that build and inputs have filled before
        if v[1] == 'one':
            r = next((r for r in roots() if any(t[0] == v[2] for t in r[1])), None)
            if r:
                if folder == tmp: build(tmp, r[0][3], False); inputs(tmp)
                try: m, t = next(texts(folder, r, v[2]))
                except ArithmeticError as e: stop(str(e))
                put(v[3], m, t); return
            for c in tables():
                for r in leaves.rows(c):
                    if r[0] == v[2]:
                        if folder == tmp: leaves.cc(tmp)
                        put(v[3], *leaves.make((c, r, folder))); return
            sys.exit('not in the tables of this folder: ' + v[2])
        if folder == tmp: build(tmp); inputs(tmp)
        sums = dict(l.split()[:2] for l in open(v[2])) if v[1] == 'check' else None; o = open(v[2], 'w') if v[1] == 'sums' else None; n = 0; bad = []; T = []
        for r in sorted(roots(), key=lambda r: (r[0][3] != 'D', -int(r[0][5]))): T.append(('root', r, folder, v[2] if v[1] == 'all' else None, sums and {t[0]: sums.get(t[0]) for t in r[1]}, tmp if o else None))
        for c in tables():
            R = list(leaves.rows(c)); T += [('rows', (c, R[i:i + 8]), folder, v[2] if v[1] == 'all' else None, sums and {x[0]: sums.get(x[0]) for x in R[i:i + 8]}, tmp if o else None) for i in range(0, len(R), 8)]
        with multiprocessing.get_context('spawn').Pool(int(v[3])) as po:
            for i, (a, b, d) in enumerate(po.imap_unordered(many, T)):
                n += a; bad += b
                if o: o.write(''.join('%s\t%s\n' % x for x in d))
                (i % 100 == 99 or b) and print('texts', n, 'with a fault', len(bad), b[:2], flush=True)
        if o: o.close()
        print('texts', n, 'with a fault', len(bad), bad[:5]); print('WHOLE' if n and not bad else 'NOT WHOLE'); sys.exit(0 if n and not bad else 1)
if __name__ == '__main__': main(sys.argv)
