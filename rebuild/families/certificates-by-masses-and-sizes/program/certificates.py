#!/usr/bin/env python3
"""certificates.py MODULE OUT            writes the Lean text of EKPK.<SET>.B<nnnn> or EKPW.<SET>.B<nnnn> below OUT
certificates.py --sums SET OUT        writes nothing, prints  module TAB SHA-256  for all files of a set
certificates.py --needs MODULE        prints the modules of the tubes whose texts are read
certificates.py --list                prints the names of all files

Needs Python 3.8 or later and the program zstd.

THE TUBES.  The numbers of a certificate are the numbers of a tube, and they are read out of the Lean text of the tube (packages P55L and P55N, another folder of this release).
It is looked for at OUT/<path of the module>.lean, then in data/tubes/ (only the tubes of the samples lie there).  When it is missing, the program says its name and stops.

data/<SET>.tsv.zst      one table a set.  First line: number of the head line (below) TAB width: 72 = every coefficient has 72 bits, 0 = a record whose numbers are larger gets as many bytes as it needs.
                        Then one line a certificate:
    number of the record | number of the file | kind (A, B, C, D1, D2) | sign | module of the tube | name of its record there [ | the window: four whole numbers, in units 2^-64 ]
"""
import hashlib
import multiprocessing
import os
import re
import subprocess
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import search
import refine

sys.setrecursionlimit(20000)
DATA = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'data')
BITS = 72                                                        # bits a coefficient in the text of a tube, and at least so many in a certificate
ORDER = sorted((51 * a + 71 * b + c, (c, a, b)) for a in range(7) for b in range(7) for c in range(7) if a + b + c <= 6)        # order of the monomials in the text of a tube
# the heads stand inside the compiled files, therefore they are kept word for word
HEADS = ['/-! form of ekChart1 coreA/pole/kwrite.py: records of the pole chart that die by the masses and by sizes, both lifts (meaning: EKPS.chk_sound) -/',
         '/-! written by ekChart1 coreA/pole/kwrite.py: records of the pole chart that die by the masses and by sizes, both lifts (meaning: EKPS.chk_sound) -/',
         '/-! form of ekChart1 coreA/pole/winh.py: records of the pole chart, masses and sizes on a tree with the windows of the cell and with holes (EKPS.WinV1); the holes are for another leaf (EKPS.WinL1) -/',
         '/-! written by ekChart1 coreA/pole/winh.py: records of the pole chart, masses and sizes on a tree with the windows of the cell and with holes (EKPS.WinV1); the holes are for another leaf (EKPS.WinL1) -/']


def unpack(name):
    return subprocess.run(['zstd', '-dcq', '--', os.path.join(DATA, name)], check=True, stdout=subprocess.PIPE).stdout.decode()


def table(name):
    if not os.path.exists(os.path.join(DATA, name + '.tsv.zst')):
        sys.exit('no table for the set ' + name)
    lines = unpack(name + '.tsv.zst').splitlines()
    files = {}
    for l in lines[1:]:
        r = l.split('\t')
        files.setdefault(int(r[1]), []).append(r)
    head, width = lines[0].split('\t')
    return (HEADS[int(head)], int(width)), files


# ---- the tube

def beside(cache={}):
    """48 tubes that are read here and are no files of the published proof: the lines with their numbers, {module: text}"""
    if not cache:
        for l in unpack('tubes-beside.tsv.zst').splitlines():
            m, t = l.split('\t')
            cache[m] = cache.get(m, '') + t + '\n'
    return cache


def tube_text(module, out, cache={}):
    if module not in cache:
        path = module.replace('.', '/') + '.lean'
        for root in (out, os.path.join(DATA, 'tubes')):
            if os.path.exists(os.path.join(root, path)):
                with open(os.path.join(root, path), encoding='utf-8') as f:
                    if len(cache) > 40:
                        cache.clear()
                    cache[module] = f.read()
                break
        else:
            if module not in beside():
                sys.exit('needs the text of the tube %s at %s; the folder of the packages P55L, P55N and P55E writes it' % (module, os.path.join(out, path)))
            cache[module] = beside()[module]
    return cache[module]


def read_tube(text, record, kind, sign):
    def field(name):
        return re.search(r'def %s_%s : [^\n]*? := ([^\n]*)' % (record, name), text).group(1)

    def whole(s):
        return [int(x) for x in re.findall(r'-?\d+', s)]
    radii = [max(a, b) for a, b in zip(whole(field('rR')), whole(field('rI')))]
    pc, h = whole(field('pc')), whole(field('h'))
    how = field('nw')
    if how.startswith('newton Ks 3 8 6 3 '):                  # only a rough zero is given, see refine.py
        x0, y0 = [[(int(a), int(b)) for a, b in re.findall(r'\(\(?(-?\d+)\)?, \(?(-?\d+)\)?\)', field(n))] for n in ('x0', 'y0')]
        if len(x0) != 8 or len(y0) != 64:
            sys.exit('the record %s has another form than expected' % record)
        z = refine.refine(kind, sign, pc, h, x0, [y0[8 * i:8 * i + 8] for i in range(8)])
        return search.Tube(kind, sign, pc, h, [({m: v for m, v in zip(refine.MON, a) if v}, {m: v for m, v in zip(refine.MON, b) if v}, r) for (a, b), r in zip(z, radii)])
    form = re.match(r'nw63 (\d+) (\d+) ', how)
    if not form:
        sys.exit('the record %s has another form than expected' % record)
    shift = int(form.group(1))
    packed = [int(x, 16) for x in re.findall(r'0x([0-9a-f]+)', field('Xd'))]
    if len(packed) != 16:
        sys.exit('the record %s has another form than expected' % record)

    def function(n):
        o = {}
        for i, (_, m) in enumerate(ORDER):
            v = ((n >> (BITS * i)) & ((1 << BITS) - 1)) - (1 << (BITS - 1))
            if v:
                o[m] = v << shift
        return o
    return search.Tube(kind, sign, pc, h, [(function(packed[2 * j]), function(packed[2 * j + 1]), radii[j]) for j in range(8)])


# ---- the text

def pack(cs, bits):
    x = 0
    for i, v in enumerate(cs):
        assert 2 * abs(v) + 1 < 1 << bits
        x |= (2 * abs(v) + (v < 0)) << (bits * i)
    return x


def signed(v):
    return '⟨%s, %d⟩' % ('true' if v < 0 else 'false', abs(v))


def rule(x):
    return '(.M %s %s)' % (signed(x[1][0] << 54), signed(x[1][1] << 54)) if x[0] == 'M' else '(.S %d %d %d %d)' % x[1:]


def maybe(x):
    return 'none' if not x else '(some %s)' % rule(x)


def tree(t):
    if t[0] == 'wl':
        return '(.wl %d)' % t[1]
    if t[0] == 'lf':
        return '(.lf %s %s)' % (rule(t[1]), rule(t[2]))
    if t[0] == 'ho':
        return '(.lf %s %s)' % (maybe(t[1]), maybe(t[2]))
    return '(.nd %d %s %s)' % (t[1], tree(t[2]), tree(t[3]))


def row(l):
    return '[' + ', '.join('(%d)' % v if v < 0 else str(v) for v in l) + ']'


def record(n, t, radii, width):
    largest = max(abs(v) for cs, _ in t.z for c in cs for v in c)
    bits = width or max(BITS, (largest.bit_length() + 9) // 8 * 8)
    b = 'true' if t.sign > 0 else 'false'
    kind = {'A': '.A', 'B': '.B', 'C': '.C ' + b, 'D2': '.D2 ' + b, 'D1': '.D1 ' + b}[t.kind]
    return 'def r%s : Rc := ⟨%s, %s, %s, %s, %s, %d, [%s]⟩\n' % (n, kind, row(t.pc), row(t.h), row(radii), row(radii), bits, ', '.join('(%d, %d)' % (pack([c[0] for c in cs], bits), pack([c[1] for c in cs], bits)) for cs, _ in t.z))


def text(module, head, rows, out):
    head, width = head
    window = module.startswith('EKPW.')
    body, last = [], []
    for r in rows:
        n = r[0]
        source = tube_text(r[4], out)
        t = read_tube(source, r[5], r[2], int(r[3]))
        ra, rb = [[int(x) for x in re.findall(r'\d+', re.search(r'def %s_%s : [^\n]*? := ([^\n]*)' % (r[5], k), source).group(1))] for k in ('rR', 'rI')]
        s = record(n, t, [max(a, b) for a, b in zip(ra, rb)], width)
        if window:
            w = [int(x) for x in r[6:10]]
            tr, left = search.find_window_tree(t, w)
            if left:
                sys.exit('record %s of %s: %d boxes stay open' % (n, module, left))
            s += 'def w%s : Win := ⟨%d, %d, %d, %d⟩\ndef t%s : TrW := %s\ntheorem c%s : chkW w%s r%s t%s bo1 = true := by decide +kernel\ntheorem h%s : holesW t%s bo1 = [] := by decide +kernel\n' % ((n,) + tuple(w) + (n, tree(tr), n, n, n, n, n, n))
        else:
            tr = search.find_tree(t)
            if tr is None:
                sys.exit('record %s of %s: no tree found' % (n, module))
            s += 'def t%s : Tr := %s\ntheorem c%s : chk r%s t%s = true := by decide +kernel\n' % (n, tree(tr), n, n, n)
        body.append(s)
        last.append('#print axioms %s.c%s\n' % (module, n))
    return ('import %s\n\nset_option autoImplicit false\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n\n%s\n\nnamespace %s\nopen EKPS EBLeaf.Fine\n\n' % ('EKPS.WinV1' if window else 'EKPS.TreeV1', head, module)
            + '\n'.join(body) + '\nend %s\n\n' % module + ''.join(last))


def split(module):
    m = re.fullmatch(r'(EKPK|EKPW)\.(\w+)\.B(\d+)', module)
    if not m:
        sys.exit('not a module of this folder: ' + module)
    return m.group(1), m.group(2), int(m.group(3))


def one_sum(a):
    module, head, rows, out = a
    return module + '\t' + hashlib.sha256(text(module, head, rows, out).encode()).hexdigest()


def main():
    if len(sys.argv) < 2:
        sys.exit(__doc__)
    what = sys.argv[1]
    if what == '--list':
        print(unpack('names.txt.zst'), end='')
        return
    if what == '--sums':
        name, out = sys.argv[2], sys.argv[3]
        head, files = table(name)
        names = [n for n in unpack('names.txt.zst').split() if n.split('.')[1] == name]
        workers = int(os.environ.get('WORKERS', min(8, os.cpu_count() or 1)))
        with multiprocessing.Pool(workers) as pool:
            for l in pool.imap(one_sum, [(n, head, files[split(n)[2]], out) for n in names]):
                print(l, flush=True)
        return
    module = sys.argv[2] if what == '--needs' else what
    pkg, name, k = split(module)
    head, files = table(name)
    if k not in files:
        sys.exit('no such file: ' + module)
    if what == '--needs':
        print('\n'.join(sorted({r[4] for r in files[k]} - set(beside()))))
        return
    path = os.path.join(sys.argv[2], module.replace('.', '/') + '.lean')
    s = text(module, head, files[k], sys.argv[2])
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, 'w', encoding='utf-8') as f:
        f.write(s)


if __name__ == '__main__':
    main()
