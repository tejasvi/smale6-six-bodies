#!/usr/bin/env python3
"""write_box.py MODULE OUT      the Lean text of a module and of all other modules of its box (one box: half a minute to some minutes)
write_box.py --all OUT        all boxes, one process a box (env WORKERS, default: all processors); a box whose files stand there is not done again
write_box.py --boxes          the boxes: module name without its last part, kind, centre and half width in both parameters

The numbers of a box stand in its name, for the packages TTRG2.LowX, TTRLowBox, TTREBox and TTRInfBox in data/numbers.tsv:
BandX.Box..: X<n>u<a>w<b>: t in the strip n (STRIPS: centre and half width in 1/1024), g from a/512 to (a+b)/512; a letter a or b in front: the lower or upper half in t (the letter next to X first); Z<t>h<h>g<g>k<k>: centre and half widths in 1/16384.
N108X: N<n>, R<n>: t from n/32 to (n+1)/32, but for n >= 8 from (n-1)/32 to n/32; u<a>: g from a/512 to (a+4)/512.  TTRN108: N<n><a>: t from n/16 to (n+1)/16, for n = 4 from 4/32 to 5/32; g from a/512 to (a+4)/512.
FarX (parameters p and la): Q<n>r<a>l<b>n: p from a to a+1, la from b to b+1 in units of 2^-n; H<a>l<b>n, G<c>r<a>l<b>: the same in units of 1/32; F<a>l<b>n, F<a><bb>: in units of 1/16."""
import concurrent.futures, os, re, subprocess, sys
from fractions import Fraction as F
HERE = os.path.dirname(os.path.abspath(__file__)); BASE = os.path.dirname(HERE); PARTS = r'(Data|Base|Pairs|Final|Bp|Glue|All|B|[DP][0-9]+)?V1'
STRIPS = {6: (208, 16), 7: (228, 4), 8: (240, 16), 9: (272, 16), 10: (304, 16), 11: (328, 8), 12: (344, 8), 13: (356, 4), 14: (364, 4), 15: (296, 8), 16: (312, 8)}


def table(name):
    with open(os.path.join(BASE, 'data', name)) as f: return [l.rstrip('\n').split('\t') for l in f if l.strip() and l[0] != '#']


def numbers(pkg, name):
    """(kind, centre, half width, centre, half width), exact"""
    if pkg == 'TTRG2.BandX':
        m = re.fullmatch(r'BoxZ(\d+)h(\d+)g(\d+)k(\d+)', name)
        if m: return ('band',) + tuple(F(int(x), 16384) for x in m.groups())
        m = re.fullmatch(r'Box([ab]*)X(\d+)u(\d+)w(\d+)', name); half, n, a, b = m[1], int(m[2]), int(m[3]), int(m[4]); t, h = (F(x, 1024) for x in STRIPS[n])
        for c in reversed(half): h /= 2; t += h if c == 'b' else -h
        return 'band', t, h, F(2 * a + b, 1024), F(b, 1024)
    if pkg == 'TTRG2.N108X': m = re.fullmatch(r'[NR](\d+)u(\d+)', name); n = int(m[1]) - (int(m[1]) >= 8); return 'band108', F(2 * n + 1, 64), F(1, 64), F(int(m[2]) + 2, 512), F(2, 512)
    if pkg == 'TTRN108': n, a = int(name[1]), int(name[2:]); q = 64 if n == 4 else 32; return 'band108', F(2 * n + 1, q), F(1, q), F(a + 2, 512), F(2, 512)
    if pkg == 'TTRG2.FarX':
        m = re.fullmatch(r'Q(\d+)r(\d+)l(\d+)n', name)
        if m: d, a, b = 2 ** int(m[1]), int(m[2]), int(m[3])
        else:
            m = re.fullmatch(r'H(\d+)l(\d+)n|G\dr(\d+)l(\d+)', name); d = 32
            if not m: m = re.fullmatch(r'F(\d+)l(\d+)n|F(\d)(\d\d)', name); d = 16
            a, b = (int(x) for x in m.groups() if x)
        return 'far', F(2 * a + 1, 2 * d), F(1, 2 * d), F(2 * b + 1, 2 * d), F(1, 2 * d)
    r = [r for r in table('numbers.tsv') if r[0] == pkg + '.' + name][0]; return (r[1],) + tuple(F(x) for x in r[2:6])


def exchange(recs, box):
    """solutions that change places (data/order.tsv)"""
    for r in table('order.tsv'):
        if r[0] == box:
            for q in r[1].split(): i, j = map(int, q.split(':')); recs[i], recs[j] = recs[j], recs[i]


def box_texts(pkg, name):
    kind, *num = numbers(pkg, name); sys.path.insert(0, HERE); import end_kit, texts
    c0, h0, c1, h1 = (end_kit.mp.mpf(x.numerator) / x.denominator for x in num)
    if kind == 'band': import band; d = band.certificate(c0, h0, c1, h1); exchange(d['recs'], pkg + '.' + name); return texts.band(d, name[3:], pkg)
    if kind == 'band108': import band; return texts.band108(band.certificate(c0, h0, c1, h1, ('L2', 'L2d')), name, pkg)
    if kind == 'far': import far; return texts.far(far.certificate(c0, h0, c1, h1), name, pkg)
    import low; return texts.low(low.certificate(kind[4:], c0, h0, c1, h1), name, pkg)


def write(module, out):
    m = re.fullmatch(r'(TTRG2\.(?:BandX|FarX|LowX|N108X)|TTREBox|TTRInfBox|TTRLowBox|TTRN108)\.(\w+?)' + PARTS, module); boxes = {r[0] for r in table('boxes.tsv')}
    if not m or '%s.%s' % (m[1], m[2]) not in boxes: sys.exit('no such module here: ' + module)
    got = box_texts(m[1], m[2])
    if module not in got: sys.exit('no such module here: ' + module)
    for k, lines in got.items():
        f = os.path.join(out, *k.split('.')) + '.lean'; os.makedirs(os.path.dirname(f), exist_ok=True)
        part = '%s.%d.part' % (f, os.getpid())      # several calls may write into the same OUT
        with open(part, 'w', encoding='utf-8') as h: h.write('\n'.join(lines) + '\n')
        os.replace(part, f)


LAST = {'TTRG2.BandX': 'FinalV1', 'TTREBox': 'FinalV1', 'TTRG2.N108X': 'AllV1', 'TTRG2.FarX': 'V1', 'TTRInfBox': 'V1', 'TTRG2.LowX': 'V1', 'TTRLowBox': 'V1', 'TTRN108': 'AllV1'}
def one(job):
    box, out = job; k = box + LAST[box.rsplit('.', 1)[0]]; f = os.path.join(out, *k.split('.')) + '.lean'
    return 0 if os.path.exists(f) else subprocess.run([sys.executable, '-B', os.path.abspath(__file__), k, out]).returncode


if __name__ == '__main__':
    a = sys.argv[1:]
    if a[:1] == ['--boxes']:
        for r in table('boxes.tsv'): print(r[0], *map(str, numbers(*r[0].rsplit('.', 1))), sep='\t')
    elif a[:1] == ['--all'] and len(a) == 2:
        with concurrent.futures.ThreadPoolExecutor(int(os.environ.get('WORKERS') or os.cpu_count())) as ex: bad = sum(c != 0 for c in ex.map(one, [(r[0], a[1]) for r in table('boxes.tsv')]))
        print('boxes that failed: %d' % bad); sys.exit(1 if bad else 0)
    elif len(a) == 2: write(*a)
    else: sys.exit(__doc__)
