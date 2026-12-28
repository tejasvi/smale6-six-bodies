"""make.py MODULE OUT      writes the Lean text of MODULE to OUT/<its path>.lean
make.py --cell CELL OUT   all files of the cell (SPH, SPG, GCHV)
make.py --list            the names of all files that this folder writes
Every file is made from the tables in data/ alone; the same call gives the same bytes on every machine."""
import json, os, re, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
def table(name): return (l.rstrip('\n').split('\t') for l in open(HERE + '/../data/' + name) if not l.startswith('#'))
def cells(): return {r[0]: r for r in table('cells.tsv') if len(r) == 7}


class Special:
    """the special solutions of one cell; numbers are kept, because the SPG files need those of the SPH files"""
    def __init__(s, cell, package):
        import special; s.X = special; s.cell, s.package = cell, package; s.codes = {int(r[2]): r[3:5] for r in table('special.tsv') if r[0] == package and r[1] == cell}; s.c = special.Cell(cell); s.tasks = {}; s.done = {}
    def task(s, label):
        n = s.X.task_of(label)
        if n not in s.tasks: s.tasks[n] = s.X.Task(s.c, n, *s.codes[n])
        t = s.tasks[n]; return t, [x[0] for x in t.signs].index(label)
    def number(s, label): return len(s.task(label)[0].leaves)
    def certificate(s, label, n):
        if (label, n) not in s.done: t, sign = s.task(label); s.done[label, n] = t.certificate(n, sign, s.package == 'SP36')
        return s.done[label, n]


def sph(sp, label, part, dense):
    n = sp.number(label); parts = (n + 39) // 40; m = 'SPH.Q%s_z%d' % (sp.cell.replace('-', 'm'), label) + ('_p%d' % part if parts > 1 else ''); assert part < parts
    return m, sp.X.text(m, sp.cell, label, [l[1] for l in sp.task(label)[0].leaves], [(k, sp.certificate(label, k)) for k in range(part, n, parts)], dense)
def spg(sp, label, dense):
    import pieces; c = sp.cell.replace('-', 'm'); K = [sp.certificate(label, k) for k in range(sp.number(label))]; other = {k: sp.certificate(label ^ 1, k) for k, x in enumerate(K) if x['kind'][0] == 'F'}
    m = 'SPG.Q%s_z%d' % (c, label); return m, pieces.text(m, sp.cell, label, '%s.Q%s_z%d%s' % (sp.package, c, label, '_p0' if len(K) > 40 else ''), K, other, dense)
def hull(cell):
    import pieces
    for r in table('hulls.tsv'):
        if r[0] == cell: return 'SPG.H' + cell.replace('-', 'm'), pieces.hull_text(cell, r[1], *[[int(v) for v in x.split()] for x in r[2:5]])
    raise SystemExit('no such file')
def gchv(cell, numbers, keep={}):
    import ordinary; D = [r for r in table('ordinary.tsv') if r[0] == cell]; D.sort(key=lambda r: int(r[2])); count, seen = {}, {}
    if cell not in keep: keep.clear(); keep[cell] = ordinary.Cell(cell, D[0][1])
    for r in D:
        for x in r[4].split(';'): k = x.split(':')[0]; count[k] = count.get(k, 0) + 1
    for r in D:
        part = []; m = 'GCHV.Q%s_%s' % (cell.replace('-', 'm'), r[2])
        for x in r[4].split(';'):
            k, kd, sg, b = x.split(':'); i = seen.get(k, 0); seen[k] = i + 1; b = [0, 1, 0, 1, 0, 1] if b == '-' else json.loads(b)
            if numbers is None or int(r[2]) in numbers: part.append((int(k), 'r' + k + ('b%d' % i if count[k] > 1 else ''), json.dumps(b), keep[cell].certificate(int(k), kd, int(sg), b)))
        if part: yield m, ordinary.text(m, cell, part, r[3] == '1')


def one(m):
    w = re.fullmatch(r'(SPH|SPG)\.Q(m?\d+_\d+_\d+)_z(\d+)(?:_p(\d+))?|GCHV\.Q(m?\d+_\d+_\d+)_(\d+)|SPG\.H(m?\d+_\d+_\d+)', m)
    if not w: raise SystemExit('not a file of this folder: ' + m)
    no = SystemExit('not a file of this folder: ' + m)
    if w[7]: return hull(w[7].replace('m', '-'))
    if w[5]:
        if not any(r[0] == w[5].replace('m', '-') and r[2] == w[6] for r in table('ordinary.tsv')): raise no
        return next(gchv(w[5].replace('m', '-'), {int(w[6])}))
    c = w[2].replace('m', '-'); r = cells().get(c)
    if not r or w[3] not in r[4 if w[1] == 'SPH' else 5].split(','): raise no
    if w[1] == 'SPH': return sph(Special(c, 'SPH'), int(w[3]), int(w[4] or 0), r[2] == '1')
    return spg(Special(c, r[1]), int(w[3]), r[3] == '1')
def cell(c):
    """all files of a cell"""
    r = cells().get(c)
    if r:
        S = {}; get = lambda p: S.setdefault(p, Special(c, p))
        for l in [int(x) for x in r[4].split(',') if x]:
            for part in range((get('SPH').number(l) + 39) // 40): yield sph(get('SPH'), l, part, r[2] == '1')
        for l in [int(x) for x in r[5].split(',') if x]: yield spg(get(r[1]), l, r[3] == '1')
        if r[6] == '1': yield hull(c)
    yield from gchv(c, None) if any(x[0] == c for x in table('ordinary.tsv')) else ()
def write(out, m, s):
    f = '%s/%s.lean' % (out, m.replace('.', '/')); os.makedirs(os.path.dirname(f), exist_ok=True); open(f + '.part', 'w', encoding='utf-8', newline='\n').write(s); os.replace(f + '.part', f)


if __name__ == '__main__':
    a = sys.argv[1:]
    if a == ['--list']:
        import special; n = {(r[0], r[1], int(r[2])): sum(x in 'aF' for x in r[4]) for r in table('special.tsv')}
        for c, r in cells().items():
            for l in [int(x) for x in r[4].split(',') if x]: k = (n['SPH', c, special.task_of(l)] + 39) // 40; print('\n'.join('SPH.Q%s_z%d' % (c.replace('-', 'm'), l) + ('_p%d' % p if k > 1 else '') for p in range(k)))
            for l in r[5].split(','): print('SPG.Q%s_z%s' % (c.replace('-', 'm'), l))
            print('SPG.H%s' % c.replace('-', 'm'))
        for r in table('ordinary.tsv'): print('GCHV.Q%s_%s' % (r[0].replace('-', 'm'), r[2]))
    elif len(a) == 3 and a[0] == '--cell':
        for m, s in cell(a[1]): write(a[2], m, s); print(m, flush=True)
    elif len(a) == 2 and a[0][0] != '-': write(a[1], *one(a[0]))
    else: raise SystemExit(__doc__)
