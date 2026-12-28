"""write_cell.py DATA NAME OUT: the text of the module S0EUM.NAME into OUT/S0EUM/NAME.lean.
DATA holds slabs.tsv (slab, s0, s1, window in A and T; integers in units of 2^-40) and cells.tsv (name, edition, factor f of the small radius).
NAME = s<slab>_<path>: the path walks the quadtree of the square of u2, one digit (0 to 3) per halving.
write_cell.py DATA @FILE OUT LANES: all modules named in FILE, LANES side by side."""
import sys, os, math
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from text import *
OLD = dict(form=2, small='R', holder='', hh=.03, hra=.05, cap=.785, KL=2, merge=250)
EDITIONS = {
    'A': dict(OLD, form=1, merge=1500, **{'import': 'S0EU.LeafU', 'made': 'mass run one_u1.py / emit_k1.py'}),
    'B': dict(OLD, KL=12, **{'import': 'S0EU.KrflU', 'made': 'mass run one_u1.py / emit_k2.py'}),
    'C': dict(OLD, **{'import': 'S0EU.KrflU', 'made': 'mass run one_u1.py / emit_k2.py'}),
    'D': dict(OLD, small='S', cap=.9, **{'import': 'S0EU.LeafU2', 'made': 'mass run one_u1.py / emit_k3.py'}),
    'E': dict(OLD, small='S', cap=.9, holder='L', **{'import': 'S0EU.LeafU4', 'made': 'mass run one_u1.py / emit_k5.py'}),
    'F': dict(OLD, small='S', cap=.9, holder='LN', hh=.06, hra=.1, **{'import': 'S0EU.LeafU5', 'made': 'mass run one_u1.py / emit_k6.py'})}
def square(path):
    x, y, h = -(1 << 39), 962072674304, 481036337152
    for c in path: h = (h + 1) // 2; i = int(c); x += h if i >> 1 else -h; y += h if i & 1 else -h
    return x, y, h
def one(slab, path, name, edition, f, lim=4000000):
    ed = EDITIONS[edition]; bs = slab[:2]; TB.AW = tuple(slab[2:]); W = square(path); t = TB.atabK(bs, hullq(W), TB.AW)
    nu = max(hi(t.B.nu), hi(t.B2.nu)) / P40; a = abs(cen(t.B.a)); X0 = round(max(1.5, min(3.0, 2.2 * math.sqrt(max(a, .3)))) * 8) / 8
    e = max(.1, min(ed['cap'], (f * nu) ** (1 / 3))); o, why = cell(bs, W, e, X0, ed, .3, .5, lim)
    if o is None: raise SystemExit('no tree: ' + why)
    return lean('S0EUM.' + name, o, ed)
def rows(fn): return [l.rstrip('\n').split('\t') for l in open(fn) if l.strip() and l[0] != '#']
def write(a):
    slab, r, out = a; name = r[0]; tx = one(slab, name.split('_', 1)[1], name, r[1], float(r[2])); fn = '%s/S0EUM/%s.lean' % (out, name); os.makedirs(os.path.dirname(fn), exist_ok=True)
    with open(fn, 'w', encoding='utf-8', newline='\n') as g: g.write(tx)
def main():
    data, name, out = sys.argv[1:4]; slabs = {r[0]: tuple(map(int, r[1:7])) for r in rows(data + '/slabs.tsv')}; cells = {r[0]: r for r in rows(data + '/cells.tsv')}
    if name[0] != '@': return write((slabs[name[1:3]], cells[name], out))
    import multiprocessing
    names = [l.strip().split('.')[-1] for l in open(name[1:]) if l.strip()]
    with multiprocessing.Pool(int(sys.argv[4])) as p:
        for _ in p.imap_unordered(write, [(slabs[n[1:3]], cells[n], out) for n in names]): pass
if __name__ == '__main__': main()
