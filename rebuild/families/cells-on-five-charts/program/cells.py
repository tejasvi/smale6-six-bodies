#!/usr/bin/env python3
"""cells.py MODULE OUT            writes the Lean text of one module of certified cells to OUT/<its path>.lean
   cells.py -l NAMES OUT NPROC   the same for every name of a list, NPROC processes; prints  name TAB SHA-256

A cell is a box in three parameters with a tube around one root of eleven equations.  The tables in data/ hold for every cell the box (centre, half widths), the root at the
centre with six digits, the outer and inner radii of the tube, the rounding level and the few last digits in which the finished file differs from the numbers computed here.
Centre and preconditioner of the tube are computed by fixed.py; they are rounded and packed into one long integer a cell."""
import hashlib, importlib.util, json, lzma, os, sys
sys.dont_write_bytecode = True
sys.set_int_max_str_digits(0)
HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(os.path.dirname(HERE), 'data')
sys.path.insert(0, HERE)
import fixed as F

N = F.N
LEVEL = ((28, 38), (20, 30), (12, 22), (0, 0))
KIND = {'q': ('q', 'PK2.ChartEsc23V4q', 'Q'), 'p': ('p', 'PK2.ChartEsc23V4p', 'P'), 'M': ('m', 'EJ1ESC.ChartEsc23V4m', 'M'), 'L': ('mn', 'EJ1ESC.ChartEsc23V4mn', 'L'), 'I': ('n', 'EJ1ESC.ChartEsc23V4n', 'I')}
ROWS = {}


def rows(form):
    k = KIND[form[0]][0]
    if k not in ROWS:
        s = importlib.util.spec_from_file_location('rows_' + k, os.path.join(HERE, 'rows_%s.py' % k))
        m = importlib.util.module_from_spec(s)
        s.loader.exec_module(m)
        ROWS[k] = m.rows
    return ROWS[k]


def rounded(v, s):
    """the real number v as a multiple of 2^(s-64)"""
    i = int(round(v * 2.0 ** 64))
    q = (abs(i) + (1 << s >> 1)) >> s
    return q if i >= 0 else -q


def numbers(form, cell):
    """the rounded coefficients as computed here: centre (11 x 2 x 84) and preconditioner (11 x 11 x 2 x 10), one after the other"""
    box, z, lev = cell[:3]
    ce, ye = F.coefficients(rows(form), box[:3], box[3:], [complex(z[2 * k], z[2 * k + 1]) for k in range(N)])
    a, b = LEVEL[lev]
    return [rounded(v, a) for x in ce for u in x for v in u], [rounded(v, b) for x in ye for e in x for u in e for v in u]


def packed(cell, num, salt0):
    """one integer: salt, widths, radii, box, coefficients (lowest bits first)"""
    box, z, lev, rad, dif, rin, cor = cell
    c, y = list(num[0]), list(num[1])
    for i, d in cor:
        if i < len(c):
            c[i] += d
        else:
            y[i - len(c)] += d
    radii = rad + ([u + v for u, v in zip(rad, dif)] if dif else rad) + rin + rin
    zz = lambda v: v << 1 if v >= 0 else ((-v - 1) << 1) | 1
    pz = [zz(int(box[k + j] * 2.0 ** 64)) for k in range(3) for j in (0, 3)]
    dc, dy = [sum(m) for m in F.M6], [sum(m) for m in F.M2]
    w = [0] * 10
    for i, v in enumerate(c):
        g = dc[i % 84]
        w[g] = max(w[g], abs(v).bit_length() + 1)
    for i, v in enumerate(y):
        g = 7 + dy[i % 10]
        w[g] = max(w[g], abs(v).bit_length() + 1)
    bR, bP = max(v.bit_length() for v in radii), max(v.bit_length() for v in pz)
    f = [(salt0, 64)] + [(v, 8) for v in [LEVEL[lev][0], LEVEL[lev][1], bR, bP] + w] + [(v, bR) for v in radii] + [(v, bP) for v in pz]
    f += [(abs(v) << 1 | (v < 0), w[dc[i % 84]]) for i, v in enumerate(c)] + [(abs(v) << 1 | (v < 0), w[7 + dy[i % 10]]) for i, v in enumerate(y)]
    return int(''.join([format(v, '0%db' % b) for v, b in reversed(f)]), 2)


def salt(mod, k):
    return int.from_bytes(hashlib.sha256(('%s:%d' % (mod, k)).encode()).digest()[:8], 'little')


def text(mod, cells, nums=None):
    form = mod.split('.')[2]
    return layout(mod, [packed(c, nums[k] if nums else numbers(form, c), salt(mod, k)) for k, c in enumerate(cells)])


def layout(mod, raws):
    first, sett, form, last = mod.split('.')
    ch, nm = KIND[form[0]][1:]
    m = len(raws)
    if sett in ('HXL3', 'HXL4'):
        return older(mod, raws, ch, last)
    L = ['import S3sCov.EscFastC.%s' % nm, 'import EBF2C.EscG1ChunkV2', 'import %s' % ch, '', 'set_option autoImplicit false', 'set_option maxRecDepth 1000000', 'set_option maxHeartbeats 0', '',
         '/-! # %s (s3sCov1-3, py/e23_pack_v2.py; input 33b, S(1;2,3)): %d packed one-zero cells of form %s (chart %s, decoder EBF2C.EscG1ChunkV2, fast check S3sCov.EscFastV1). Boxes: %s.cells.tsv. -/' % (mod, m, form, ch, last), '',
         'namespace %s' % mod, 'open EBF2C.EscG1ChunkV2', '', 'noncomputable def cells : List Nat := [']
    L += ['  0x%x%s' % (v, ',' if k + 1 < m else '') for k, v in enumerate(raws)] + [']', '']
    x = 'S3sCov.EscFastC.' + nm
    for k in range(m):
        L += ['theorem f_%d : S3sCov.EscFast.cellF %s.prog2 %s.out2 (cells.getD %d 0) = true := by decide +kernel' % (k, x, x, k),
              'theorem ch_%d : cellOK %s.body %s.outB (cells.getD %d 0) = true := %s.ok_of f_%d' % (k, ch, ch, k, x, k)]
    return '\n'.join(L + ['', 'end %s' % mod, '', '#print axioms %s.ch_%d' % (mod, m - 1), ''])


def older(mod, raws, ch, last):
    """thirteen files with the plain form of the test"""
    m = len(raws)
    L = ['import EBF2C.EscG1ChunkV2', 'import %s' % ch, '', 'set_option autoImplicit false', 'set_option maxRecDepth 1000000', 'set_option maxHeartbeats 0', '',
         '/-! # %s: %d packed single-zero cells of the far side on chart %s (decoder EBF2C.EscG1ChunkV2). EJ1ESC.LinkV4fV1 turns `ch` into the tube theorem of each cell. Boxes: %s.cells.tsv. -/' % (mod, m, ch, last), '',
         'namespace %s' % mod, 'open EBF2C.EscG1ChunkV2', '', 'noncomputable def cells : List Nat := [']
    L += ['  0x%x%s' % (v, ',' if k + 1 < m else '') for k, v in enumerate(raws)] + [']', '']
    L += ['theorem ch_%d : cellOK %s.body %s.outB (cells.getD %d 0) = true := by decide +kernel' % (k, ch, ch, k) for k in range(m)] + ['']
    L += ['theorem okRange_of (body : List MixHoTM.V0.Ins) (outB : List Nat) (cs : List Nat) (n : Nat)',
          '    (h : \u2200 i < n, cellOK body outB (cs.getD i 0) = true) : okRange body outB cs 0 n = true := by',
          '  unfold okRange',
          '  exact List.all_eq_true.mpr (fun i hi => by simpa using h i (List.mem_range.mp hi))', '',
          'theorem ch : okRange %s.body %s.outB cells 0 %d = true :=' % (ch, ch, m),
          '  okRange_of _ _ cells %d (fun i hi => match i, hi with' % m]
    L += ['    | %d, _ => ch_%d' % (k, k) for k in range(m)] + ['    | _ + %d, h => absurd h (by omega))' % m, '', 'end %s' % mod, '', '#print axioms %s.ch' % mod]
    return '\n'.join(L) + '\n'


def table(first, names):
    """the lines of the table of all names that begin with first = <first name>.<set>.<form>"""
    with lzma.open(os.path.join(DATA, first + '.xz'), 'rt') as f:
        for l in f:
            k, v = l.split('\t')
            if k in names:
                yield first + '.' + k, v


def job(a):
    mod, line, out = a
    t = text(mod, json.loads(line))
    if out != '-':
        p = os.path.join(out, *mod.split('.')) + '.lean'
        os.makedirs(os.path.dirname(p), exist_ok=True)
        open(p, 'w', encoding='utf-8').write(t)
    return mod, hashlib.sha256(t.encode()).hexdigest()


def main(names, out, nproc):
    want = {}
    for n in names:
        a, b = n.rsplit('.', 1)
        want.setdefault(a, set()).add(b)
    todo = ((m, l, out) for a in sorted(want) for m, l in table(a, want[a]))
    if nproc == 1:
        done = [job(t) for t in todo]
    else:
        import multiprocessing as mp
        done = []
        with mp.get_context('fork').Pool(nproc) as pool:
            for r in pool.imap_unordered(job, todo, chunksize=2):
                print('%s\t%s' % r, flush=True)
                done.append(r)
    miss = set(names) - {n for n, _ in done}
    if miss:
        sys.exit('no such module in the tables: ' + ' '.join(sorted(miss)[:5]))


if __name__ == '__main__':
    if sys.argv[1] == '-l':
        main([l.split()[0] for l in open(sys.argv[2]) if l.strip()], sys.argv[3], int(sys.argv[4]))
    else:
        main([sys.argv[1]], sys.argv[2], 1)
