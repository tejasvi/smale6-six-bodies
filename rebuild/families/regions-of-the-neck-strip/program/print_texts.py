#!/usr/bin/env python3
"""Writes the Lean texts of the regions of the strip of the neck (standard library only, Python 3.9 or newer).

  print_texts.py MODULE OUT             the region that MODULE belongs to; a region is always written whole
  print_texts.py all OUT [LANES]        all regions, LANES of them side by side
  print_texts.py list FILE OUT [LANES]  the regions of the modules (or regions) named in FILE, one a line
  print_texts.py needs MODULE           the modules whose texts have to stand in OUT before
  print_texts.py names                  all modules, with the first 16 digits of the SHA-256 of their texts

A region is written from its input table and from the texts of its leaves. These texts are read out of OUT (or out of the
folder that the variable TEXTS names); those of the samples lie in data/leaves. Every text is compared with its SHA-256
before it is put in place. Code 0: all is there; 2: texts of leaves are missing; 3: a text came out otherwise.
SAME_BYTES=0: for a reader whose leaves have other last digits (another processor): the regions are written to fit those leaves,
with the same names and statements and other numbers (such texts were not tried in Lean).
"""
import fcntl, hashlib, lzma, os, re, subprocess, sys, tempfile, threading, queue

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LANES_LOCK = threading.Lock()
ANY = os.environ.get('SAME_BYTES') == '0'


def lines(name):
    with lzma.open(os.path.join(HERE, 'data', name), 'rt', encoding='utf-8') as f:
        for x in f:
            yield x.rstrip('\n')


def undelta(s):
    """a list of row numbers: differences, and a run of n rows that follow each other as '+n'"""
    out, k = [], -1
    for w in s.split():
        if w[0] == '+':
            for _ in range(int(w[1:])):
                k += 1
                out.append(k)
        else:
            k += int(w)
            out.append(k)
    return out


class Tables:
    def __init__(self):
        self.options, self.kinds, self.regions, self.sums = {}, {}, {}, {}
        for x in lines('options.tsv.xz'):
            k, edition, env, flags = x.split('\t')
            self.options[k] = (edition, [p.split('=', 1) for p in env.split(';') if p], flags.split())
        for x in lines('kinds.tsv.xz'):
            k, t = x.split('\t')
            self.kinds[k] = t
        for x in lines('regions.tsv.xz'):
            name, opt, kind, centre, half, more, rows = x.split('\t')
            self.regions[name] = (opt, kind, centre, half, more, rows)
        for x in lines('sums.tsv.xz'):
            m, s = x.split('\t')
            self.sums.setdefault('.'.join(m.split('.')[:2]), {})[m] = s
        self.rows = None

    def table(self, name):
        if self.rows is None:
            with LANES_LOCK:
                if self.rows is None:
                    self.rows = list(lines('rows.tsv.xz'))
        return [self.rows[i] for i in undelta(self.regions[name][5])]


def leaf(m, out, spare):
    """the text of a leaf: below OUT (or TEXTS); for the samples packed in data/leaves, then it is unpacked into the folder spare"""
    p = os.path.join(*m.split('.')) + '.lean'
    if os.path.exists(os.path.join(os.environ.get('TEXTS') or out, p)):
        return True
    q = os.path.join(HERE, 'data', 'leaves', p + '.xz')
    if spare and os.path.exists(q):
        os.makedirs(os.path.dirname(os.path.join(spare, p)), exist_ok=True)
        with lzma.open(q, 'rb') as a, open(os.path.join(spare, p), 'wb') as b:
            b.write(a.read())
    return os.path.exists(q)


JOINED = ('W2P', 'W2M', 'W3')


def needs(T, name):
    """the leaves of a region: the modules that its input table names; for a joined class of two solutions (charts W2P, W2M) the three
    texts of the tube of the pair; the numbers of the joined classes themselves lie in data/joined.tsv.xz. Rows that begin with
    '!' are other boxes, whose faces only cut the covering: their texts are not read"""
    seen = {}
    for r in T.table(name):
        a = r.split('\t')
        if a[0] == 'LEAF':
            if a[5] in ('W2P', 'W2M'):
                for x in ('', 'PT', 'IQ'):
                    seen['N3BW.W' + a[1].split('.')[-1][1:] + x] = 1
            elif a[5] != 'W3':
                seen[a[1]] = 1
    return sorted(seen)


def joined_classes(rows, roots, t):
    """for the rows of joined classes: their numbers as the files that the program reads, and the texts of the pair tubes in one folder"""
    names = {a[1].split('.')[-1][1:]: a[5] for a in (r.split('\t') for r in rows if r.lstrip('!').startswith('LEAF')) if a[5] in JOINED}
    if not names:
        return {}
    env = {k: os.path.join(t, 'joined', k) for k in ('W3FORMS', 'W3KEYS', 'W2KEYS', 'W3KEYM', 'W2SRC')}
    for d in env.values():
        os.makedirs(d)
    for x in lines('joined.tsv.xz'):
        k, n, text = x.split('\t')
        if n in names:
            with open(os.path.join(env[k], n + '.json'), 'w', encoding='utf-8') as f:
                f.write(text)
    for n in [n for n in names if names[n] != 'W3']:
        for x in ('', 'PT', 'IQ'):
            f = 'W' + n + x + '.lean'
            p = [os.path.join(r, 'N3BW', f) for r in roots]
            os.symlink(os.path.abspath(([q for q in p if os.path.exists(q)] or p)[0]), os.path.join(env['W2SRC'], f))
    return env


def there(T, modules, out):
    """do these texts stand in OUT, each with its checksum?"""
    for m in modules:
        p = os.path.join(out, *m.split('.')) + '.lean'
        if not os.path.exists(p):
            return False
        with open(p, 'rb') as f:
            if hashlib.sha256(f.read()).hexdigest()[:16] != T.sums['.'.join(m.split('.')[:2])][m] and not ANY:
                return False
    return True


def one_region(T, name, out, say, wanted=None):
    """a region once: calls for other files of the same region wait for it and find their texts"""
    if there(T, wanted or T.sums[name], out):
        return 0
    place = os.path.join(out, *name.split('.'))
    os.makedirs(place, exist_ok=True)
    d = os.open(place, os.O_RDONLY)
    try:
        fcntl.flock(d, fcntl.LOCK_EX)
        return 0 if there(T, wanted or T.sums[name], out) else write_region(T, name, out, say)
    finally:
        os.close(d)


def write_region(T, name, out, say):
    opt, kind, centre, half, more, _ = T.regions[name]
    edition, env0, flags = T.options[opt]
    miss = [m for m in needs(T, name) if not leaf(m, out, None)]
    if miss:
        say('%s: %d texts of leaves are not there, the first: %s (see INPUTS.tsv)' % (name, len(miss), miss[0]))
        return 2
    os.makedirs(out, exist_ok=True)
    package, short = name.split('.')
    with tempfile.TemporaryDirectory(prefix='.part_', dir=out) as t:
        for m in needs(T, name):
            leaf(m, out, os.path.join(t, 'leaves'))
        rt = [os.environ.get('TEXTS') or out, os.path.join(t, 'leaves')]
        rows = T.table(name)
        numbers = os.path.join(HERE, 'data', 'numbers')
        used = set()
        for i, r in enumerate(rows):
            if '@@/' in r:
                f = r.split('@@/')[1].split('\t')[0]
                rows[i] = r.replace('@@/', t + '/')
                if f not in used:
                    used.add(f)
                    with lzma.open(os.path.join(numbers, f + '.xz'), 'rb') as a, open(os.path.join(t, f), 'wb') as b:
                        b.write(a.read())
        with open(os.path.join(t, 'table.tsv'), 'w', encoding='utf-8') as f:
            f.write('\n'.join(['REGION\t%s\t%s\t%s' % (short, centre, half), 'KINDS\t' + T.kinds[kind]] + [r.lstrip('!') for r in rows]) + '\n')
        env = {'PATH': os.environ.get('PATH', ''), 'LANG': 'C.UTF-8', 'OMP_NUM_THREADS': '1', 'NSPKG': package}
        for k, v in env0 + [p.split('=', 1) for p in more.split(';;') if p]:
            env[k] = v if v != '@' else next(lines(k.lower() + '.txt.xz'))
        boxes = [r.split('\t')[1] for r in rows if r.startswith('NTPAIR')]
        if boxes:
            want = set(boxes)
            with open(os.path.join(t, 'pair_tubes.tsv'), 'w', encoding='utf-8') as f:
                for n, x in enumerate(lines('pair_tubes.tsv.xz')):
                    if n == 0 or x.split('\t')[0] in want:
                        f.write(x + '\n')
            env['CVTAB'] = os.path.join(t, 'pair_tubes.tsv')
        env.update(joined_classes(rows, rt, t))
        log = os.path.join(t, 'log')
        with open(log, 'w') as f:
            rc = subprocess.call([sys.executable, '-I', '-B', os.path.join(HERE, 'program', edition), os.path.join(HERE, 'program', 'lib'),
                                  os.path.join(t, 'table.tsv'), ':'.join(rt), os.path.join(t, 'src'), os.path.join(t, 'gen')] + flags,
                                 cwd=t, env=env, stdin=subprocess.DEVNULL, stdout=f, stderr=f)
        if 'REWRITE' in env:
            for r, _, fs in os.walk(os.path.join(t, 'src', package, short)):
                for x in fs:
                    p = os.path.join(r, x)
                    a = b = open(p, encoding='utf-8').read()
                    for rule in env['REWRITE'].split('+'):
                        if WHERE.get(rule, lambda x: x == 'PieceWZK.lean')(x):
                            b = REWRITE[rule](b)
                    if a != b:
                        with open(p, 'w', encoding='utf-8') as f:
                            f.write(b)
        good, other = [], []
        for m, s in T.sums[name].items():
            p = os.path.join(t, 'src', *m.split('.')) + '.lean'
            if os.path.exists(p) and (ANY or hashlib.sha256(open(p, 'rb').read()).hexdigest()[:16] == s):
                good.append((p, os.path.join(out, *m.split('.')) + '.lean'))
            else:
                other.append(m)
        for p, q in good:
            os.makedirs(os.path.dirname(q), exist_ok=True)
            os.replace(p, q)
        if other:
            say('%s: %d of %d texts came out otherwise and are not written (%s); the generator ended with code %d: %s' % (
                name, len(other), len(T.sums[name]), other[0], rc, open(log).read().strip().split('\n')[-1][:300]))
            return 3
    return 0


def run(T, names, out, lanes, say):
    q, bad = queue.Queue(), []
    for n in names:
        q.put(n)

    def lane():
        while True:
            try:
                n = q.get_nowait()
            except queue.Empty:
                return
            try:
                c = one_region(T, n, out, say)
            except Exception as e:
                say('%s: %r' % (n, e))
                c = 1
            if c:
                bad.append(c)

    ts = [threading.Thread(target=lane) for _ in range(max(1, lanes))]
    for t in ts:
        t.start()
    for t in ts:
        t.join()
    return max(bad) if bad else 0


def pairs_in_one_form(text):
    """In 32 regions the joined leaves of two zeros all have the form that needs no equality of the two charts
    (SM1K.TwoAny), also where both zeros lie in one chart: the files with at least one such pair were rewritten by this rule."""
    first, lines = 'import SM1K.TwoAnyV1', text.split('\n')
    if first not in lines:
        return text
    lines.remove(first)
    old, new, skip = 'SM1K.Parts.partK_two' + ' _' * 15 + ' ', 'SM1K.TwoAny.partK_twoAny' + ' _' * 14 + ' ', False
    out = [first]
    for x in lines:
        if skip:
            skip = x != ''
            continue
        if x.startswith(('theorem hza : ', 'theorem hzb : ')) and x.endswith('lnNTepKind.zOf := by'):
            skip = True
            continue
        if 'SM1K.Two.ofTwoK UREC.KeyDX.keyLaw_kapDX' in x:
            x = x.replace('SM1K.Two.ofTwoK', 'SM1K.TwoAny.ofTwoAny', 1).replace(' (hza.trans hzb.symm)', '', 1)
        out.append(x.replace(old, new, 1))
    return '\n'.join(out)


def imports_added(text):
    """Imports that an earlier edition of the generator left out, put before the first one."""
    add = [m for use, m in (('K1RK.KeyDivT.', 'K1RK.KeyDivTV1'), ('K1RK.KeyDivR.', 'K1RK.KeyDivRV1'), ('K1RK.KeyPin.', 'K1RK.KeyPinV1'))
           if use in text and 'import %s\n' % m not in text]
    i = text.index('import ')
    return text[:i] + ''.join('import %s\n' % m for m in add) + text[i:]


def import_in_front(text):
    """An earlier edition left the import of the sharper division out; here it stands among the others: taken out, and put in front where it is used."""
    return imports_added(text.replace('import K1RK.KeyDivTV1\n', '', 1))


def split_over_pins(text):
    """Corner regions at v = 0: the four split leaves of the closing file are taken over the smaller base with the pins."""
    text, n = re.subn(r'(K1RB\.\w+\.Kk\w+)\.leaf_(\d+) rfl \1\.crt_\2\b',
                      r'(K1RK.KeyPin.LeafWZ.mono inRP_le \1.leaf_\2) rfl (K1RK.KeyPinE.certL3_mono inRP_le \1.crt_\2)', text)
    i = text.index('import ')
    return text[:i] + 'import K1RK.KeyPinEV1\n' + text[i:] if n else text


def rows_in_pieces(text, size=16):
    """The pair table of a closing file as a list of pieces of 16 rows: the same list, the same name."""
    kind = 'List (List (ℕ × (ℕ × ℕ)))'
    out, on, n, k = [], False, 0, 0
    for x in text.split('\n'):
        if x == 'noncomputable def rows : %s := [' % kind:
            on = True
            continue
        if not on:
            out.append(x)
            continue
        last = x.endswith(']]')
        x = x[:-1]
        if n == 0:
            out.append('noncomputable def rows_%d : %s := [' % (k, kind))
        else:
            out[-1] += ','
        out.append(x)
        n += 1
        if n == size or last:
            out[-1] += ']'
            out.append('')
            k, n = k + 1, 0
        if last:
            on = False
            out.append('noncomputable def rows : %s := List.flatten [%s]' % (kind, ', '.join('rows_%d' % i for i in range(k))))
    return '\n'.join(out)


def checks_joined(text, size=24):
    """24 neighbouring checks of a closing file as one check: the statement of hrows stays."""
    lines = text.split('\n')
    pat = re.compile(r'theorem hrc_[0-9]+ : (UREC\.rowsChkN?) ms rows ([0-9]+) ([0-9]+) = true := by decide \+kernel$')
    m = [pat.match(x) for x in lines]
    m = [(x[1], int(x[2]), int(x[3])) for x in m if x]
    g = [(m[i][1], sum(x[2] for x in m[i:i + size])) for i in range(0, len(m), size)]
    f, out, skip = m[0][0], [], False
    for x in lines:
        if x.startswith('theorem hrc_0 : '):
            for i, (a, n) in enumerate(g):
                out += ['theorem hrc_%d : %s ms rows %d %d = true := by decide +kernel' % (i, f, a, n), '']
            out += ['theorem hrs_0 : %s ms rows 0 %d = true := hrc_0' % (f, g[0][1]), '']
            for i, (a, n) in enumerate(g[1:], 1):
                out += ['theorem hrs_%d : %s ms rows 0 %d = true :=' % (i, f, a + n),
                        '  %s_cat (a := 0) (n := %d) (m := %d) hrs_%d hrc_%d' % (f, a, n, i - 1, i), '']
            skip = True
            continue
        if x.startswith('theorem hrows : '):
            skip = False
            x = re.sub(r':= hrs_[0-9]+$', ':= hrs_%d' % (len(g) - 1), x)
        if not skip:
            out.append(x)
    return '\n'.join(out)


REWRITE = {'one': pairs_in_one_form, 'front': import_in_front, 'added': imports_added, 'pins': split_over_pins, 'pieces': rows_in_pieces, 'joined': lambda t: checks_joined(rows_in_pieces(t)),
           'joined16': lambda t: checks_joined(rows_in_pieces(t), 16)}
WHERE = {'one': lambda x: x != 'PieceWZK.lean', 'front': lambda x: x.startswith('KP'), 'added': lambda x: True}      # the other rules: closing files only


def region_of(T, w):
    n = '.'.join(w.split('.')[:2])
    if n not in T.regions or (w != n and w not in T.sums[n]):
        sys.exit('no such module here: ' + w)
    return n


def main():
    a = sys.argv[1:]
    say = lambda x: print(x, file=sys.stderr, flush=True)
    if not a or a[0] in ('-h', '--help'):
        sys.exit(__doc__)
    T = Tables()
    if a[0] == 'names':
        for n in T.sums:
            for m, s in T.sums[n].items():
                print(m, s, sep='\t')
        return 0
    if a[0] == 'needs':
        print('\n'.join(needs(T, region_of(T, a[1]))))
        return 0
    if a[0] == 'all':
        return run(T, list(T.regions), os.path.abspath(a[1]), int(a[2]) if len(a) > 2 else 1, say)
    if a[0] == 'list':
        ns = dict.fromkeys(region_of(T, x.strip()) for x in open(a[1]) if x.strip())
        return run(T, list(ns), os.path.abspath(a[2]), int(a[3]) if len(a) > 3 else 1, say)
    n = region_of(T, a[0])
    return one_region(T, n, os.path.abspath(a[1]), say, None if a[0] == n else [a[0]])


if __name__ == '__main__':
    sys.exit(main())
