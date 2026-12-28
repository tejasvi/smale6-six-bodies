"""tubes.py: writes Lean texts from short tables.

python3 tubes.py MODULE OUT        the text of MODULE at OUT/<path>.lean
python3 tubes.py --all OUT [K N]   all texts of this folder (share K of N: 0 <= K < N)
python3 tubes.py --sums [K N]      writes nothing, prints module and SHA-256 of every text
python3 tubes.py --list            only the names

A text is a FRAME (the lines that all files of one sort have in common, data/frames.json.xz) with some short words filled in, and RECORDS.
A record stands in the table with
    n, z     its number and the number of the solution             k      kind and sign, for instance D1-
    pc, h    centre and half widths of the box, in units of 2^-64   u      the zero at the centre, to six digits (eight complex numbers)
    r        sixteen radii (real parts, then imaginary parts)       t, l   the tree of cuts of the box and one certificate for each small box
and everything else is computed: records.py gives the start values and the polynomials, the functions below the small boxes, their
names, and the lines in which Lean checks them.  links.py writes the files that join these tests with the tubes."""
import sys, os, json, lzma, hashlib
from fractions import Fraction
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import records as Q
if hasattr(sys, 'set_int_max_str_digits'):
    sys.set_int_max_str_digits(0)

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(os.path.dirname(HERE), 'data')
LAST = {'A+': 'A', 'B+': 'B', 'C+': 'Cp', 'C-': 'Cm', 'D2+': 'D2p', 'D2-': 'D2m', 'D1+': 'D1p', 'D1-': 'D1m'}
LEAN = {'A+': '.A', 'B+': '.B', 'C+': '(.C true)', 'C-': '(.C false)', 'D2+': '(.D2 true)', 'D2-': '(.D2 false)', 'D1+': '(.D1 true)', 'D1-': '(.D1 false)'}
z = lambda v: str(v) if v >= 0 else '(%d)' % v
zl = lambda l: '[%s]' % ', '.join(z(v) for v in l)
pl = lambda l: '[%s]' % ', '.join('(%s, %s)' % (z(a), z(b)) for a, b in l)


def _kit():
    """the small boxes whose tables stand in library modules Q12R.TB.<name>; all others are made in the file itself"""
    if not hasattr(_kit, 'v'):
        _kit.v = set(open(os.path.join(DATA, 'boxes_with_tables.txt')).read().split())
    return _kit.v


# ---------------------------------------------------------------- the tree of cuts: 0, 1, 2 = cut the first, second, third side in halves (lower half first), L = small box

def paths(t):
    """for every small box the cuts that lead to it: a, b, c the lower half of a side, A, B, C the upper one"""
    R, i = [], 0

    def go(p):
        nonlocal i
        c = t[i]
        i += 1
        if c == 'L':
            R.append(p)
        else:
            go(p + 'abc'[int(c)])
            go(p + 'ABC'[int(c)])
    go('')
    return R


def tree_text(t):
    n = i = 0

    def go():
        nonlocal n, i
        c = t[i]
        i += 1
        if c == 'L':
            n += 1
            return '(.lf %d)' % (n - 1)
        a = go()
        return '(.nd %s %s %s)' % (c, a, go())
    return go()[1:-1]


def small_box(p):
    """centre and half width of the three sides, the whole box being -1 .. 1 in units of 2^-64"""
    b = [[0, 1 << 64] for _ in range(3)]
    for c in p:
        s = b['abc'.index(c.lower())]
        s[1] //= 2
        s[0] += s[1] if c.isupper() else -s[1]
    return '⟨%s⟩' % ', '.join('%s, %d' % (z(m), h) for m, h in b)


def box_name(p):
    """name of the table of a small box, and the cuts sorted by sides"""
    b = [''.join('1' if c.isupper() else '0' for c in p if c.lower() == a) for a in 'abc']
    return 'x%sy%sz%s' % tuple(b), ''.join('abc'[i].upper() if u == '1' else 'abc'[i] for i in range(3) for u in b[i])


# ---------------------------------------------------------------- numbers in the remarks

def decimal(q, n):
    """a fraction to n digits, as the search programs printed it"""
    if q == 0:
        return '0.0'
    s, q = '-' if q < 0 else '', abs(q)
    e = len(str(q.numerator)) - len(str(q.denominator))
    if q < Fraction(10) ** e:
        e -= 1
    d = str(int(q / Fraction(10) ** (e - n - 2)))
    d, up = d[:n], d[n] in '56789'
    if up:
        d = str(int(d) + 1)
        if len(d) > n:
            d, e = d[:n], e + 1
    if min(-(n // 3), -5) < e < n:
        d = '0' * -e + d if e < 0 else d + '0' * (e + 1 - n)
        k = 1 if e < 0 else e + 1
        d = (d[:k] + '.' + d[k:]).rstrip('0')
        return s + d + ('0' if d[-1] == '.' else '')
    d = (d[0] + '.' + d[1:]).rstrip('0')
    return '%s%s%se%s%d' % (s, d, '0' if d[-1] == '.' else '', '+' if e >= 0 else '', e)


def box_text(R, n):
    return str(R['b']) if 'b' in R else str([[decimal(Fraction(c - h + 1, 1 << 64), n), decimal(Fraction(c + h - 1, 1 << 64), n)] for c, h in zip(R['pc'], R['h'])])


# ---------------------------------------------------------------- the record

def numbers(R):
    """x0, y0, width and packed polynomials of a record"""
    k = R['k']
    x0, y0 = Q.start(k[:-1], 1 if k[-1] == '+' else -1, R['pc'], R['u'])
    return x0, y0, Q.packed(Q.digits(k[:-1], 1 if k[-1] == '+' else -1, R['pc'], R['h'], x0, y0))


# forms of the leaves: type of the list, first words of a leaf theorem, value outside the list, first words of its proof, last theorem
FORM = {
    'f': ('Lf', 'lfB K6 ts6 pr6', '.mm', ' = true := leaf_of', 'tb : tubeB K6 ts6 pr6', ' = true := tubeB_of'),
    'n': ('Ln', 'LeafN', '(.old .mm)', ' := leafN_of', 'tn : TubeN', ' := tubeN_of'),
    'g': ('Lg', 'LeafG', '(.old .mm)', ' := leafG_of', 'tg : TubeG', ' := tubeG_of'),
    'h': ('Lh', 'LeafH', '(.old .mm)', ' := leafH_of', 'th : TubeH', ' := tubeH_of'),
    'd': ('Ld', 'LeafD', '(.old .mm)', ' := leafD_of', 'td : TubeD', ' := tubeD_of'),
    'x': ('Lx', 'LeafX', '(.old .mm)', ' := leafX_of', 'tx : TubeX', ' := tubeX_of'),
    'r': ('Lr', 'LeafR', '(.old .mm)', ' := leafR_of', 'tx : TubeR', ' := tubeR_of'),
    'y': ('Lz', 'LeafZ', '(.old .mm)', ' := leafZ_of', 'tx : TubeZ', ' := tubeZ_of'),
    'q': ('Lz', 'LeafZ', '(.old .mm)', ' := leafZ_of', 'tz : TubeZ', ' := tubeZ_of'),
    'z': ('Q12MZ.Lz', 'Q12MZ.LeafZ', '(.old .mm)', ' := Q12MZ.leafZ_of', 'tx : Q12MZ.TubeZ', ' := Q12MZ.tubeZ_of'),
    'o': ('Q12MO.Lo', 'Q12MO.LeafO', '(.old (.old .mm))', ' := Q12MO.leafO_of', 'tx : Q12MO.TubeO', ' := Q12MO.tubeO_of'),
}


def _args(s):
    """the bracketed arguments of  .two (..) (..)"""
    R, d, a = [], 0, 0
    for i, c in enumerate(s):
        if c in '([⟨':
            if d == 0:
                a = i
            d += 1
        elif c in ')]⟩':
            d -= 1
            if d == 0:
                R.append(s[a + 1:i])
    return R


def _same_list(w):
    """a certificate that names one of the straight-line programs carries the proof that it is that program"""
    while w.startswith(('.r (', '.x (', '.z (')) and w.endswith(')'):
        w = w[4:-1]
    v = w.split()
    if v[0] == '.g' and v[1].startswith('('):
        if v[1] in ('(.g', '(.n', '(.m)', '(.f', '(.h'):
            return _same_list(w[4:-1])
        return v[3] + '_ok'
    if v[0] == '.g':
        return v[2] + '_ok'
    if v[0] == '.h':
        return v[1] + '_ok'
    if v[0] == '.b':
        return v[3][1:] + '_ok'
    if v[0] == '.p':
        return v[1][1:] + '_okr'
    if v[0] == '.z':
        return v[2][2:] + '_okz'
    return 'trivial'


def leaf_proof(l, form, kind):
    """what a leaf theorem needs besides the computation"""
    if form in 'fnq':
        return ''
    if l.startswith('.old'):
        w = _args(l)[0]
        if form == 'o' and w.startswith('.two'):
            return '(And.intro %s %s) ' % tuple(_same_list(x) for x in _args(w))
        return 'trivial '
    a = [_same_list(x) for x in _args(l)]
    if form == 'g' and a == ['trivial', 'trivial'] and not any(x.startswith(('.n', '.g')) for x in _args(l)):
        return 'trivial '
    if form == 'h':
        a = [('gAt', 'gAf')[i] + '_ok' if x.startswith('.n') else y for i, (x, y) in enumerate(zip(_args(l), a))]
    return '(And.intro %s %s) ' % tuple(a)


def leaf_line(p, i, q, l, form, kind):
    F = FORM[form]
    a = box_name(q)[0]
    a = 'TB.' + a if a in _kit() else a
    s = LAST[kind]
    e = leaf_proof(l, form, kind)
    return 'theorem %s_p%d : %s %s_T %s (%s_ls.getD %d %s) %s%s (L := %s) G%s_ok rfl %s_ok %s(by decide +kernel)' % (p, i, F[1], p, LEAN[kind], p, i, F[2], small_box(q), F[3], a, s, a, e)


def record(R, form, long, n_digits):
    """the lines of one record; long: with start values and the proof that the digits come from them; form '-': a box without a tree"""
    p, k = R.get('p', 'r%d' % R['n']), R['k']
    s = LAST[k]
    x0, y0, (w, D) = numbers(R)
    d = 'noncomputable def %s_' % p
    L = []
    if form != '-':
        L.append('/-! line %d, solution %d, kind %s, sign %s1, box %s, pieces %d -/' % (R['n'], R['z'], k[:-1], k[-1], box_text(R, n_digits), R['t'].count('L')))
    L += [d + 'pc : List ℤ := ' + zl(R['pc']), d + 'h : List ℤ := ' + zl(R['h'])]
    if long:
        L += [d + 'x0 : List (ℤ × ℤ) := ' + pl(x0), d + 'y0 : List (List (ℤ × ℤ)) := [%s]' % ', '.join(pl(v) for v in y0)]
    L += [d + 'rR : List ℕ := ' + zl(R['r'][:8]), d + 'rI : List ℕ := ' + zl(R['r'][8:])]
    if long:
        L.append(d + 'X : List CT := (newton Ks 3 8 6 3 %s_pc %s_h %s_x0 %s_y0 prog%s out%s).1' % (p, p, p, p, s, s))
    L.append(d + 'T : RecD := ⟨%s_pc, %s_h, %s_rR, %s_rI, %d, %s⟩' % (p, p, p, p, w, pl(D)))
    rec = 'theorem %s_rec : recOK K9 K6 ts6 %s_X %s_T = true := rec_of (by decide +kernel)' % (p, p, p)
    if form == '-':
        return L + ([rec] if long else [])
    F, P = FORM[form], paths(R['t'])
    L += (d + 'ls : List %s := [%s]' % (F[0], ',\n  '.join(R['l']))).split('\n') + [d + 'c : Ct := ' + tree_text(R['t'])]
    if long:
        L.append(rec)
    bs = d + 'bs : List (ℕ × Bx) := [%s]' % ', '.join('(%d, %s)' % (i, small_box(q)) for i, q in enumerate(P))
    if form in 'xryzo':
        return L + [bs]
    L += [leaf_line(p, i, q, l, form, k) for i, (q, l) in enumerate(zip(P, R['l']))]
    return L + [bs, 'theorem %s_%s %s_T %s %s_ls %s_c%s %s_bs (by decide +kernel) (%strivial%s)' % (p, F[4], p, LEAN[k], p, p, F[5], p, ''.join('And.intro %s_p%d (' % (p, i) for i in range(len(P))), ')' * len(P))]


# ---------------------------------------------------------------- frames.  Marks in a frame: @me@ the module, @of@ the module that holds the record, @1@ the first word .., #1# the prefix of the first record ..; lines @I (imports of tables), @M (tables made here), @R.. (a record), @L.. @A (leaf theorems and their axiom lines), @J @Z.. (imports and theorem of a tree file)

def fill(frame, me, words, recs, look=None):
    """the text.  A leaf file or a tree file has no record of its own: recs = [{of: module with the record, a, b}] (leaves a to b; in a tree file: a leaf files with 'per' leaves each, b leaves in all), look(module) gives the record"""
    if 'of' in recs[0]:
        of, a, b = recs[0]['of'], recs[0]['a'], recs[0]['b']
        R0 = look(of)
        P, k, p0 = paths(R0['t']), R0['k'], 'r%d' % R0['n']
        ps, Bs = [p0], P[a:b + 1] if '@J' not in frame else []
    else:
        of, ps, Bs = None, [R.get('p', 'r%d' % R['n']) for R in recs], [q for R in recs if 't' in R for q in paths(R['t'])]
    B = sorted({box_name(q) for q in Bs} | ({('xyz', '')} if '@I+' in frame else set()))
    out, j = [], 0
    for l in frame:
        if l[:2] == '@I':
            out += ['import Q12R.TB.%s' % a for a, _ in B if a in _kit()]
        elif l == '@M':
            out += ['mktab %s "%s"' % x for x in B if x[0] not in _kit()]
        elif l[:2] == '@R':
            out += record(recs[j], l[2], l[3] == 'l', int(l[4:]))
            j += 1
        elif l[:2] == '@L':
            out += [leaf_line(p0, i, P[i], R0['l'][i], l[2], k) for i in range(a, b + 1)]
        elif l == '@A':
            out += ['#print axioms %s.%s_p%d' % (me, p0, i) for i in range(a, b + 1)]
        elif l == '@J':
            out += ['import %sL%d' % (of, i) for i in range(a)]
        elif l[:2] == '@Z':
            F, per = FORM[l[2]], recs[0]['per']
            out.append('theorem %s_%s %s_T %s %s_ls %s_c%s %s_bs %s_sh (%strivial%s)' % (p0, F[4], p0, LEAN[k], p0, p0, F[5], p0, p0, ''.join('And.intro %sL%d.%s_p%d (' % (of, i // per, p0, i) for i in range(b)), ')' * b))
        else:
            if '@me@' in l:
                l = l.replace('@me@', me)
            if '@of@' in l:
                l = l.replace('@of@', of)
            if '#' in l:
                for i, p in enumerate(ps):
                    l = l.replace('#%d#' % (i + 1), p)
            if '@' in l:
                for i, w in enumerate(words):
                    l = l.replace('@%d@' % (i + 1), str(w))
            out.append(l)
    return '\n'.join(out)


# ---------------------------------------------------------------- the tables: data/<package>.<group>.jsonl.xz or data/<package>.jsonl.xz, one line a module, sorted

def _file(module):
    a = module.split('.')
    for g in ('.'.join(a[:2]), a[0]):
        f = os.path.join(DATA, g + '.jsonl.xz')
        if os.path.exists(f):
            return f
    raise SystemExit('no table for ' + module)


def _frames():
    if not hasattr(_frames, 'v'):
        _frames.v = json.loads(lzma.open(os.path.join(DATA, 'frames.json.xz')).read())
    return _frames.v


def _row(module):
    want = '["%s",' % module
    for l in lzma.open(_file(module), 'rt', encoding='utf-8'):
        if l.startswith(want):
            return json.loads(l)
    raise SystemExit('not in the tables: ' + module)


def text(row, look=None):
    me, f, words, recs = row
    if 'c' in recs[0]:
        import links
        return links.fill(_frames()[f], me, words, recs, sys.modules[__name__])
    return fill(_frames()[f], me, words, recs, look or (lambda m: _row(m)[3][0]))


def _all(k, n):
    """module and text for every n-th line of all tables"""
    i = 0
    for f in sorted(os.listdir(DATA)):
        if not f.endswith('.jsonl.xz'):
            continue
        last, seen = None, {}
        for l in lzma.open(os.path.join(DATA, f), 'rt', encoding='utf-8'):
            if '"of":' not in l[:400]:
                last = l
            i += 1
            if i % n != k:
                continue
            row = json.loads(l)

            def look(m):
                if m not in seen:
                    seen.clear()
                    r = json.loads(last)
                    seen[m] = r[3][0] if r[0] == m else _row(m)[3][0]
                return seen[m]
            yield row[0], text(row, look)


def _write(out, module, t):
    p = os.path.join(out, module.replace('.', '/') + '.lean')
    os.makedirs(os.path.dirname(p), exist_ok=True)
    with open(p, 'w', encoding='utf-8') as g:
        g.write(t)


def main(a):
    if not a or a[0] in ('-h', '--help'):
        print(__doc__)
    elif a[0] == '--list':
        for f in sorted(os.listdir(DATA)):
            if f.endswith('.jsonl.xz'):
                for l in lzma.open(os.path.join(DATA, f), 'rt', encoding='utf-8'):
                    print(l[2:l.index('"', 2)])
    elif a[0] in ('--all', '--sums'):
        b = a[2:] if a[0] == '--all' else a[1:]
        k, n = (int(b[0]), int(b[1])) if len(b) > 1 else (0, 1)
        for m, t in _all(k, n):
            if a[0] == '--all':
                _write(a[1], m, t)
            else:
                print('%s\t%s' % (m, hashlib.sha256(t.encode()).hexdigest()))
    else:
        _write(a[1], a[0], text(_row(a[0])))


if __name__ == '__main__':
    main(sys.argv[1:])
