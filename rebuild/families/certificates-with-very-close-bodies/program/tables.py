"""tables.py: reads data/trees.xz and data/certificates/<group>.xz

A line of trees.xz: form, exchange of the bodies 2 and 3, chart (r, Q, sign), exponents of the ten unknowns, scales of w, s, q^2, bits of the constants, widening of the box, setting.
A group holds the certificates of its files in order, in columns: names of the files with the numbers of their certificates, tree, box, solution at its centre, radii,
half widths of the box in the text where they are not the widened ones."""
import lzma, os, struct

DATA = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'data')
num = lambda h: struct.unpack('>%dd' % (len(h) // 16), bytes.fromhex(h))
TREES, GROUP = [], {}


def group_of(module):
    """FarE6C1.B70.<name>_c<number> -> name of the table"""
    n = module.split('.')[2]
    return n[:5] if n[0] == 'Z' else n[:2]


def trees():
    if not TREES:
        L = []                                          # filled first and then put in place whole, because several threads read it
        with lzma.open(os.path.join(DATA, 'trees.xz'), 'rt') as f:
            for line in f:
                form, ex, r, Q, sg, E, sc, bits, wide, setting = line.rstrip('\n').split(' ')
                E = [int(x) for x in E.split(',')]
                L.append(dict(form=form, exchange=ex == '1', chart=(int(r), [int(x) for x in Q.split(',')], int(sg)), E=[E[3 * i:3 * i + 3] for i in range(10)], scale=num(sc),
                                  bits=[int(x) for x in bits.split(',')], wide=float(wide), setting=setting))
        TREES[:] = L
    return TREES


def certificates(module):
    """the certificates of one file: (name, tree, box, centre, radii, inner radii, half widths where no simple widening fits)"""
    g = group_of(module)
    if g not in GROUP:
        with lzma.open(os.path.join(DATA, 'certificates', g + '.xz'), 'rt') as f:
            names, tree, box, cen, rd, ell, wide = (part.split('\n') for part in f.read()[:-1].split('\n#\n'))
        T, i = {}, 0
        for line in names:
            m, *C = line.split(' ')
            m, space = 'FarE6C1.B70.' + m, 'FarE6C1.B70.%s.T' % m.rsplit('_c', 1)[0]
            T[m] = [(space + c, int(tree[i + k]), box[i + k], cen[i + k], rd[i + k], ell[i + k], wide[i + k]) for k, c in enumerate(C)]
            i += len(C)
        GROUP[g] = T
    if module not in GROUP[g]:
        raise SystemExit('not a file of this folder: ' + module)
    out = []
    for name, t, b, c, r, e, w in GROUP[g][module]:
        b, c = num(b), num(c)
        out.append((name, t, [b[0:2], b[2:4], b[4:6]], [complex(c[2 * i], c[2 * i + 1]) for i in range(10)], [int(x) for x in r.split(' ')], [int(x) for x in e.split(' ')], [int(x) for x in w.split(' ')] if w else None))
    return out
