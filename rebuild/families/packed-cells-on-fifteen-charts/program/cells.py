#!/usr/bin/env python3
"""cells.py MODULE OUT            writes the Lean text of one module of certified cells to OUT/<its path>.lean
   cells.py -l NAMES OUT NPROC   the same for every name of a list ("all": every module of the tables), NPROC processes; prints  name TAB SHA-256; OUT "-": only the sums
   cells.py -c MODULE            the names of the charts that this module needs ("all": every chart)

A cell is a box in three parameters with a tube around one root of eleven equations. The tables in data/ hold for every cell the box (centre, half widths), the root at the
centre with six digits, the rounding level (and ten times the number of the choice in STEPS), the outer and inner radii of the tube, and the few last digits in which the finished file differs from the numbers computed here.
Centre and preconditioner of the tube are computed by fixed.c (its name in FIXED_LIB) or, without a compiler, by fixed.py: the same numbers, only slower. They are rounded and
packed into one long integer a cell."""
import ctypes
import hashlib
import importlib.util
import json
import lzma
import os
import sys

sys.dont_write_bytecode = True
sys.set_int_max_str_digits(0)
HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(os.path.dirname(HERE), 'data')
sys.path.insert(0, HERE)

N = 11
M6 = [(d - i, i - j, j) for d in range(7) for i in range(d + 1) for j in range(i + 1)]     # the 84 terms of the centre
M2 = [m for m in M6 if sum(m) <= 2]                                                        # the 10 terms of the preconditioner
LEVEL = ((28, 38), (20, 30), (12, 22), (0, 0))
STEPS = (2, 8, 32, 128)                                                                    # steps from the centre of a box to its edge
# letter of the chart: its equations, the Lean module, the chart's name in it, the fast form of the test
CHART = {'h': ('h', 'PK2.ChartEsc12V4h', '', ''), 'y': ('y', 'PK2.ChartEsc13V4y', '', ''), 'q': ('q', 'PK2.ChartEsc23V4q', '', 'S3sCov.EscFastC.Q'),
         'p': ('p', 'PK2.ChartEsc23V4p', '', 'S3sCov.EscFastC.P'), 'P': ('p', 'EJ1ESC.ChartEsc23V4p', '', ''), 'm': ('m', 'EJ1ESC.ChartEsc23V4m', '', 'S3sCov.EscFastC.M'),
         'l': ('mn', 'EJ1ESC.ChartEsc23V4mn', '', 'S3sCov.EscFastC.L'), 'n': ('n', 'EJ1ESC.ChartEsc23V4n', '', 'S3sCov.EscFastC.I'),
         'e': ('e', 'EJ1ESC.ChartEsc23V4e', '', 'S3sCov.EscFastC.EBF2V4E'), 'E': ('5e', 'EBF2K.ChartEsc23V5e', '', 'S3sCov.EscFastC.EBF2V5E'), 'r': ('5r', 'EBF2K.ChartEsc23V5r', '', ''),
         's': ('5sm', 'EBF2K.ChartEsc23V5sm', '', ''), 't': ('5sp', 'EBF2K.ChartEsc23V5sp', '', ''),
         '0': ('s0', 'EBF2C.EBFCES40', 'PK2.EBFCES40', 'ECW2J.EscFastC.S40'), '1': ('s1', 'EBF2C.EBFCES41', 'PK2.EBFCES41', 'ECW2J.EscFastC.S41')}
# the head comments of the six layouts
FAR = ("= ebf2Esc1's ebf2e_pack_v1.py; owner endLegFam1, escBlowF2): %d packed single-zero cells of escBlowF2's far-side cells on chart %s "
       "(decoder EBF2C.EscG1ChunkV2). EJ1ESC.LinkV4fV1 turns `ch` into the tube theorem of each cell. Boxes and sources: %s.cells.tsv. -/")
STRIP = ("%d packed single-zero cells of the escape strip on the straight chart %s (decoder EBF2C.EscG1ChunkV2); `EBF2C.EscLinkV3.tube_%s` gives the tube theorem of each.  "
         "Source %s, boxes: %s.cells.tsv. -/")
HEAD = {'a': "/-! # %s (ebf2Esc1, ebf2e_pack_v2.py; owner escBlowF2): %d packed single-zero cells of escBlowF2's final v4 escape cells on chart %s "
             "(decoder EBF2C.EscG1ChunkV2). EBF2E.LinkV4V1 turns `ch<i>` (s = i, n = 1) into the tube theorem of cell i. Boxes and sources: %s.cells.tsv. -/",
        'b': "/-! # %s (ebf2Esc1, ebf2e_pack_v1.py; owner escBlowF2): %d packed single-zero cells of escBlowF2's final v4 escape cells on chart %s "
             "(decoder EBF2C.EscG1ChunkV2). EBF2E.LinkV4V1 turns `ch` into the tube theorem of each cell. Boxes and sources: %s.cells.tsv. -/",
        '1': "/-! # %s (endJunc1, ej1_pack_v1.py " + FAR, '3': "/-! # %s (endJunc1, ej1_pack_v3.py, inflated radii " + FAR,
        '5': "/-! # %s (ebf2Curve1, py/ebf2c_emitraw_v2.py): " + STRIP, '6': "/-! # %s (endExtCk1, py/ck1_emitraw_v1.py = ebf2Curve1 py/ebf2c_emitraw_v2.py with module root CK1S): " + STRIP}
LIB = ctypes.CDLL(os.path.abspath(os.environ['FIXED_LIB'])) if os.environ.get('FIXED_LIB') else None
ROWS = {}


def coefficients(name, box, z, steps=2):
    """centre (11 x 2 x 84 numbers) and preconditioner (11 x 11 x 2 x 10) of the tube, one after the other"""
    if LIB:
        d = ctypes.c_double
        ce, ye = (d * 1848)(), (d * 2420)()
        if LIB.coefficients(name.encode(), steps, (d * 3)(*box[:3]), (d * 3)(*box[3:]), (d * 22)(*z), ce, ye):
            sys.exit('the library does not know the chart ' + name)
        return ce, ye
    import fixed as F
    if name not in ROWS:
        s = importlib.util.spec_from_file_location('rows_' + name, os.path.join(HERE, 'rows_%s.py' % name))
        m = importlib.util.module_from_spec(s)
        s.loader.exec_module(m)
        ROWS[name] = m.rows
    ce, ye = F.coefficients(ROWS[name], box[:3], box[3:], [complex(z[2 * k], z[2 * k + 1]) for k in range(N)], steps)
    return [v for x in ce for u in x for v in u], [v for x in ye for e in x for u in e for v in u]


def rounded(v, s):
    """the real number v as a multiple of 2^(s-64)"""
    i = int(round(v * 2.0 ** 64))
    q = (abs(i) + (1 << s >> 1)) >> s
    return q if i >= 0 else -q


def numbers(chart, cell):
    """the rounded coefficients as computed here"""
    ce, ye = coefficients(CHART[chart][0], cell[0], cell[1], STEPS[cell[2] // 10])
    a, b = LEVEL[cell[2] % 10]
    return [rounded(v, a) for v in ce], [rounded(v, b) for v in ye]


def packed(cell, num, salt0):
    """one integer: salt, widths, radii, box, coefficients (lowest bits first)"""
    box, z, lev, rad, dif, rin, cor = cell[:7]
    c, y = list(num[0]), list(num[1])
    for i, d in cor:
        if i < len(c):
            c[i] += d
        else:
            y[i - len(c)] += d
    radii = rad + ([u + v for u, v in zip(rad, dif)] if dif else rad) + rin + rin
    pz = [v << 1 if v >= 0 else ((-v - 1) << 1) | 1 for v in [int(box[k + j] * 2.0 ** 64) for k in range(3) for j in (0, 3)]]
    dc, dy = [sum(m) for m in M6], [sum(m) for m in M2]
    w = [0] * 10
    for i, v in enumerate(c):
        g = dc[i % 84]
        w[g] = max(w[g], abs(v).bit_length() + 1)
    for i, v in enumerate(y):
        g = 7 + dy[i % 10]
        w[g] = max(w[g], abs(v).bit_length() + 1)
    bR, bP = max(v.bit_length() for v in radii), max(v.bit_length() for v in pz)
    f = [(salt0, 64)] + [(v, 8) for v in [*LEVEL[lev % 10], bR, bP] + w] + [(v, bR) for v in radii] + [(v, bP) for v in pz]
    f += [(abs(v) << 1 | (v < 0), w[dc[i % 84]]) for i, v in enumerate(c)] + [(abs(v) << 1 | (v < 0), w[7 + dy[i % 10]]) for i, v in enumerate(y)]
    return int(''.join([format(v, '0%db' % b) for v, b in reversed(f)]), 2)


def salt(mod, k):
    return int.from_bytes(hashlib.sha256(('%s:%d' % (mod, k)).encode()).digest()[:8], 'little')


def text(mod, form, cells, nums=None):
    return layout(mod, form, [packed(c, nums[k] if nums else numbers(form[0], c), c[7] if len(c) > 7 else salt(mod, k)) for k, c in enumerate(cells)])


def layout(mod, form, raws):
    """form: letter of the chart, letter of the layout, f when the fast form of the test stands in the file, and for the strips :source"""
    form, _, source = form.partition(':')
    imp, ch, fast = CHART[form[0]][1:]
    ch, lay, fast = ch or imp, form[1], fast if form[2:] == 'f' else ''
    m, last = len(raws), mod.split('.')[-1]
    head = HEAD[lay] % (mod, m, ch, 'S' + ch[-2:], source + '.cells.jsonl', last) if source else HEAD[lay] % (mod, m, ch, last)
    L = (['import ' + fast] if fast else []) + ['import EBF2C.EscG1ChunkV2', 'import %s' % imp, '', 'set_option autoImplicit false', 'set_option maxRecDepth 1000000', 'set_option maxHeartbeats 0', '',
         head, '', 'namespace %s' % mod, 'open EBF2C.EscG1ChunkV2', '', 'noncomputable def cells : List Nat := [']
    L += ['  0x%x%s' % (v, ',' if k + 1 < m else '') for k, v in enumerate(raws)] + [']', '']
    if lay == 'a':
        L += ['theorem ch%d : okRange %s.body %s.outB cells %d 1 = true := by decide +kernel' % (k, ch, ch, k) for k in range(m)] + ['', 'end %s' % mod, '']
        return '\n'.join(L + ['#print axioms %s.ch%d' % (mod, k) for k in range(m)]) + '\n'
    if lay == 'b':
        return '\n'.join(L + ['theorem ch : okRange %s.body %s.outB cells 0 %d = true := by decide +kernel' % (ch, ch, m), '', 'end %s' % mod, '', '#print axioms %s.ch' % mod]) + '\n'
    if source:
        for k in range(m):
            if fast:
                L += ['theorem f_%d : S3sCov.EscFast.cellF %s.prog2 %s.out2 (cells.getD %d 0) = true := by decide +kernel' % (k, fast, fast, k),
                      'theorem ch_%d : okRange %s.body %s.outB cells %d 1 = true := by' % (k, ch, ch, k),
                      '  simp only [okRange, List.range_one, List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero]', '  exact %s.ok_of f_%d' % (fast, k)]
            else:
                L += ['theorem ch_%d : okRange %s.body %s.outB cells %d 1 = true := by decide +kernel' % (k, ch, ch, k)]
        return '\n'.join(L + ['', 'end %s' % mod, ''] + ['#print axioms %s.ch_%d' % (mod, k) for k in range(m)]) + '\n'
    for k in range(m):
        if fast:
            L += ['theorem f_%d : S3sCov.EscFast.cellF %s.prog2 %s.out2 (cells.getD %d 0) = true := by decide +kernel' % (k, fast, fast, k),
                  'theorem ch_%d : cellOK %s.body %s.outB (cells.getD %d 0) = true := %s.ok_of f_%d' % (k, ch, ch, k, fast, k)]
        else:
            L += ['theorem ch_%d : cellOK %s.body %s.outB (cells.getD %d 0) = true := by decide +kernel' % (k, ch, ch, k)]
    L += ['', 'theorem okRange_of (body : List MixHoTM.V0.Ins) (outB : List Nat) (cs : List Nat) (n : Nat)',
          '    (h : ∀ i < n, cellOK body outB (cs.getD i 0) = true) : okRange body outB cs 0 n = true := by',
          '  unfold okRange', '  exact List.all_eq_true.mpr (fun i hi => by simpa using h i (List.mem_range.mp hi))', '',
          'theorem ch : okRange %s.body %s.outB cells 0 %d = true :=' % (ch, ch, m), '  okRange_of _ _ cells %d (fun i hi => match i, hi with' % m]
    L += ['    | %d, _ => ch_%d' % (k, k) for k in range(m)] + ['    | _ + %d, h => absurd h (by omega))' % m, '', 'end %s' % mod, '', '#print axioms %s.ch' % mod]
    return '\n'.join(L) + '\n'


def table(first, names):
    """the lines of the table data/<first>.xz: last part of the name, form, cells"""
    with lzma.open(os.path.join(DATA, first + '.xz'), 'rt') as f:
        for l in f:
            k, form, v = l.split('\t')
            if names is None or k in names:
                yield first + '.' + k, form, v


def job(a):
    mod, form, line, out = a
    t = text(mod, form, json.loads(line))
    if out != '-':
        p = os.path.join(out, *mod.split('.')) + '.lean'
        os.makedirs(os.path.dirname(p), exist_ok=True)
        q = '%s.%d' % (p, os.getpid())
        with open(q, 'w', encoding='utf-8') as f:
            f.write(t)
        os.replace(q, p)
    return mod, hashlib.sha256(t.encode()).hexdigest()


def main(names, out, nproc):
    want = {f[:-3]: None for f in os.listdir(DATA) if f.endswith('.xz')} if names is None else {}
    for n in names or ():
        a, b = n.rsplit('.', 1)
        want.setdefault(a, set()).add(b)
    for a in want:
        if not os.path.exists(os.path.join(DATA, a + '.xz')):
            sys.exit('no such module in the tables: ' + a + '.' + sorted(want[a])[0])
    todo = ((m, form, l, out) for a in sorted(want) for m, form, l in table(a, want[a]))
    done = set()
    if nproc == 1:
        for t in todo:
            done.add(job(t)[0])
    else:
        import multiprocessing as mp
        with mp.get_context('fork').Pool(nproc) as pool:
            for r in pool.imap_unordered(job, todo, chunksize=2):
                print('%s\t%s' % r, flush=True)
                done.add(r[0])
    miss = set(names or ()) - done
    if miss:
        sys.exit('no such module in the tables: ' + ' '.join(sorted(miss)[:5]))


if __name__ == '__main__':
    if sys.argv[1] == '-c':
        a, _, b = sys.argv[2].rpartition('.')
        c = {v[0] for v in CHART.values()} if not a or not os.path.exists(os.path.join(DATA, a + '.xz')) else {CHART[f[0]][0] for _, f, _ in table(a, {b})}
        print(' '.join(sorted(c)))
    elif sys.argv[1] == '-l':
        main(None if sys.argv[2] == 'all' else [l.split()[0] for l in open(sys.argv[2]) if l.strip()], sys.argv[3], int(sys.argv[4]))
    else:
        main([sys.argv[1]], sys.argv[2], 1)
