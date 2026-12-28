"""write_texts.py MODULE OUT          the Lean text of MODULE below OUT (a point in the name is a folder)
write_texts.py --many NAMES OUT       the texts of all modules named in the file NAMES (one a line); LANES=<n> processes side by side, else one a processor

A cell <c> has five files:  T9BTM.<c> the certificate, <c>K, <c>R, <c>T what the test says of it, and T9BTM.<folder>.<c>C the statement about the masses.  data/cells.tsv.xz has one
line a cell: name, chart, form, a name that stands in the comment of the first file, the label of the solution, middle and half widths of the box, the bounds of the smaller
box that the last file speaks of (- when it is the same), the solution at the middle, 20 numbers to the last bit, and the kind of the last digits (a, b or c, see kernel.py).  data/forms/ holds the lines that are the same in all files."""
import lzma, os, re, subprocess, sys, tempfile
from fractions import Fraction as Fr
from multiprocessing import get_context

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(os.path.dirname(HERE), 'data')
CHART = {'Q': ('ChartT9BTMA', 'C'), 'QS': ('ChartT9BTMQS', 'C'), 'A': ('ChartT9B0A', 'CA'), 'L': ('ChartT9B0L', 'CL'), 'Vm': ('ChartT9B0Vm', 'CVm'), 'Vp': ('ChartT9B0Vp', 'CVp')}
sys.set_int_max_str_digits(0)
_kept = {}


def once(k, f):
    if k not in _kept:
        _kept[k] = f()
    return _kept[k]


def form(name):
    return once(('form', name), lambda: open(os.path.join(DATA, 'forms', name + '.txt'), encoding='utf-8').read())


def chart(name):
    def load():
        import importlib
        import kernel
        return kernel.Chart(importlib.import_module('charts.chart_' + name).rows)
    return once(('chart', name), load)


def cells():
    def load():
        t = lzma.open(os.path.join(DATA, 'cells.tsv.xz'), 'rt').read().split('\n')
        return {a[0]: a for a in (x.split('\t') for x in t if x and x[0] != '#')}
    return once('cells', load)


def fill(text, values):
    """every %%name%% of a form replaced"""
    return re.sub(r'%%(\w+?)%%', lambda m: values[m.group(1)], text)


# ---------------------------------------------------------------- numbers as they stand in the files
def light(v):
    """whole numbers with 19 digits and more in the light form"""
    return str(v) if len(str(abs(v))) < 19 else '%snat_lit 0x%x' % ('-' if v < 0 else '', abs(v))


def packed(z, order):
    """a polynomial as one number: 96 bits a coefficient, the lowest of them for the sign"""
    n = 0
    for i, t in enumerate(order):
        v = z.get(t, 0)
        n |= (abs(v) << 1 | (v < 0)) << (96 * i)
    return n


def first_file(c, box, centres, Y, radii, inner):
    import kernel
    o6, o3, num = kernel.file_order(6), kernel.file_order(3), light if c[2] == 'light' else str
    pair = lambda z, o: '[(%s, %s)]' % (num(packed(z[0], o)), num(packed(z[1], o)))      # noqa: E731
    return fill(form('first_' + c[2]), dict(
        T=c[0], CHART=CHART[c[1]][0], CERT=c[3], radN='[' + ', '.join(map(num, radii)) + ']', rinN='[' + ', '.join(map(num, inner)) + ']',
        pcs='[' + ',\n  '.join('[' + ', '.join('((%d, %d, %d), (%s))' % (*t, num(v)) for t, v in sorted(b.items())) + ']' for b in box) + ']',
        cenSt='[' + ',\n  '.join(pair(z, o6) for z in centres) + ']', ySt='[' + ',\n  '.join('[' + ', '.join(pair(z, o3) for z in row) + ']' for row in Y) + ']'))


def q(x):
    return '(%d : ℚ)' % x.numerator if x.denominator == 1 else '((%d : ℚ) / %d)' % (x.numerator, x.denominator)


def ql(x):
    return '(%d / %d : ℚ)' % (Fr(x).numerator, Fr(x).denominator)


def last_file(c, a, b, box, centres, radii):
    import discs as D
    whole = D.enclosure(box, centres, radii)
    part = D.recentred(whole, a, b)
    ch, v = c[1], {}
    if ch == 'QS':
        k, d = D.away_from_zero(part)
        v.update(KE=str(k), DQ=q(d), DELTA='%.6g' % float(d))
    r = {j: D.disc(part, D.CHARTS[ch][j]) for j in (5, 6, 7, 8, 9)}
    W, inA = D.bounds(ch, a, b)
    n, last = D.numbers(r, *W)
    plain, lst = (lambda x: '(%d)' % x if x < 0 else '%d' % x), (lambda x: '[' + ', '.join(map(str, x)) + ']')
    if inA:
        v.update(AA=', '.join(map(q, inA[0])), BA=', '.join(map(q, inA[1])))
    v.update(T=c[0], P='PK2.' + c[0], ZERO=c[4], C=', '.join(str(z.get((0, 0, 0), 0)) for z in box), H=', '.join(str(box[t][tuple(int(i == t) for i in range(3))]) for t in range(3)),
             A=', '.join(map(q, a)), B=', '.join(map(q, b)), a0=str(a[0]), a1=str(b[0]), b0=str(a[1]), b1=str(b[1]), c0=str(a[2]), c1=str(b[2]),
             V='[' + ', '.join(map(lst, whole['V'])) + ']', SLACK='%.4f' % float(last),
             Q=', '.join(plain(x) for j in (5, 6, 7, 8, 9) for x in r[j][:3]), R=', '.join(q(Fr(r[j][3], 1 << 40)) for j in (5, 6, 7, 8, 9)),
             N=', '.join('%s := %s' % (k, ql(n[k])) for k in ('lA', 'hA', 'm02', 'm03', 'm12', 'm13', 'T0', 'T1', 'W0', 'W1', 'c1', 'ep', 'x3', 'δ0', 'δ1', 'g0', 'g1', 'e0', 'e1', 'e2')),
             M=', '.join('%s := %s' % (k, ql(n[k])) for k in ('cw', 'd', 'rp', 'rm', 'cl', 'xl')), DD0='(%s, %s)' % tuple(map(ql, n['d0'])), DD1='(%s, %s)' % tuple(map(ql, n['d1'])),
             LD=ql(n['lD']), H02=ql(n['h02']), H12=ql(n['h12']))
    for s, d in (('', whole), ('2', part)):
        v.update({'pc' + s: lst(d['pc']), 'hD' + s: lst(d['h'])}, **{k + s: lst(d[k]) for k in ('cR', 'cI', 'rR', 'rI')})
    return fill(form('last_' + ch), v)


# ---------------------------------------------------------------- modules
def split(module):
    """(cell, which of the five files)"""
    p = module.split('.')
    if p[0] == 'T9BTM' and len(p) == 3 and p[2][-1:] == 'C' and p[2][:-1] in cells() and CHART[cells()[p[2][:-1]][1]][1] == p[1]:
        return p[2][:-1], 'C'
    if p[0] == 'T9BTM' and len(p) == 2:
        if p[1] in cells():
            return p[1], ''
        if p[1][:-1] in cells() and p[1][-1] in 'KRT':
            return p[1][:-1], p[1][-1]
    raise SystemExit('no such module here: ' + module)


def texts(cell, kinds):
    c = cells()[cell]
    if set(kinds) & {'', 'C'}:
        import numpy as np
        m = [Fr(x) for x in c[5].split()]
        p, h = m[:3], m[3:]
        x = [float.fromhex(v) for v in c[7].split()]
        box, centres, Y, radii, inner = chart(c[1]).certificate([float(v) for v in p], [float(v) for v in h], np.array([complex(x[2 * j], x[2 * j + 1]) for j in range(10)]))
    for k in kinds:
        if k == '':
            yield 'T9BTM/%s' % cell, first_file(c, box, centres, Y, radii, inner)
        elif k == 'C':
            m = [Fr(v) for v in c[6].split()] if c[6] != '-' else [u - v for u, v in zip(p, h)] + [u + v for u, v in zip(p, h)]
            yield 'T9BTM/%s/%sC' % (CHART[c[1]][1], cell), last_file(c, m[:3], m[3:], box, centres, radii)
        else:
            yield 'T9BTM/%s%s' % (cell, k), fill(form(k if k == 'T' else k + '_' + c[2]), dict(T=cell, CHART=CHART[c[1]][0]))


def write(job):
    cell, kinds, out = job
    for name, t in texts(cell, kinds):
        f = os.path.join(out, name + '.lean')
        os.makedirs(os.path.dirname(f), exist_ok=True)
        with open('%s.part%d' % (f, os.getpid()), 'w', encoding='utf-8') as o:
            o.write(t)
        os.replace('%s.part%d' % (f, os.getpid()), f)


def versions():
    """the last digits hang on numpy and on kernels for certain processors: without them another text would come out, so nothing is written"""
    import kernel
    np = kernel.np
    missing = [] if np.__version__.startswith('2.5.') and np.__version__ not in ('2.5.0', '2.5.1') else ['numpy 2.5.2 or a later 2.5 (this is %s)' % np.__version__]
    if not missing:
        have = np._core._multiarray_umath.__cpu_features__
        if kernel.KIND != 'c' and not have.get('AVX512_SKX'):
            missing.append('a processor with AVX-512')
        elif not (have.get('AVX2') and have.get('FMA3')):
            missing.append('a processor with AVX2 and FMA')
    if missing:
        print('nothing is written: the published last digits need ' + ' and '.join(missing), file=sys.stderr)
        sys.exit(3)


def main(a):
    names, out = [x.split()[0] for x in open(a[1]) if x.strip()] if a[0] == '--many' else [a[0]], a[-1]
    todo = {}
    for m in names:
        cell, k = split(m)
        todo.setdefault(cell, []).append(k)
    kinds = {cells()[c][8] for c, k in todo.items() if {'', 'C'} & set(k)}
    if kinds - {os.environ.get('DIGITS', 'a')}:                                             # one process for every kind of last digits
        code, kind = 0, lambda m: cells()[split(m)[0]][8]
        for d in sorted(kinds):
            with tempfile.NamedTemporaryFile('w', suffix='.txt') as f:
                f.write(''.join(m + '\n' for m in names if d == (kind(m) if kind(m) in kinds else min(kinds))))
                f.flush()
                code = max(code, subprocess.run([sys.executable, '-B', os.path.abspath(__file__), '--many', f.name, out], env=dict(os.environ, DIGITS=d)).returncode)
        sys.exit(code)
    if kinds:
        versions()
    jobs = sorted(((c, k, out) for c, k in todo.items()), key=lambda j: (cells()[j[0]][1], j[0]))
    lanes = min(len(jobs), int(os.environ.get('LANES', '0')) or os.cpu_count() or 1)
    if lanes > 1:
        with get_context('fork').Pool(lanes) as p:
            for _ in p.imap_unordered(write, jobs, chunksize=min(16, len(jobs) // (4 * lanes) + 1)):
                pass
    else:
        for j in jobs:
            write(j)


if __name__ == '__main__':
    if len(sys.argv) != (4 if sys.argv[1:2] == ['--many'] else 3):
        sys.exit(__doc__)
    main(sys.argv[1:])
