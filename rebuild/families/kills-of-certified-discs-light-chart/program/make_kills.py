#!/usr/bin/env python3
"""make_kills.py FOLDER OUT MODULE [MODULE ..]: writes the Lean text of a module E1FLK.* to OUT/E1FLK/<name>.lean.

Such a file shows for certified discs of the package GCPL that no solution of the full problem lies in them.  It was found by a search in floating point: a box is halved until
a test of one of a few kinds excludes every part; the tree of cuts with the data of the tests is the proof.  This program runs the same search again: the writer that the table names,
with the certificates that the file needs, under the settings that were in use.  A text is written only if it has the SHA-256 of the table.
It reads the texts GCPL.* from OUT/GCPL (the folder certified-discs-light-chart writes them) and says which one is missing.
Needs Python 3.14, numpy 2.5.3, the program zstd, and a processor with AVX-512 (the last digits of the search depend on it; see README.md)."""
import sys, os, re, json, hashlib, itertools, shutil, subprocess, tempfile, zlib, math
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE + '/discs'); SET = json.load(open(HERE + '/settings.json')); ROUNDS = json.load(open(HERE + '/rounds.json')); LIMIT = int(os.environ.get('SECONDS_A_RUN', '7200'))
NOAVX = 'X86_V4 AVX512_ICL AVX512_SPR'; CUT_SHORT = True; WIDER = (1 << 17, 1 << 21, 1 << 22, 0)
MATH = [dict(), dict(OPENBLAS_CORETYPE='Haswell', NPY_DISABLE_CPU_FEATURES=NOAVX), dict(OPENBLAS_CORETYPE='Haswell'), dict(OPENBLAS_CORETYPE='SkylakeX'), dict(OPENBLAS_CORETYPE='Zen')]
FAST = dict(FAST_MODELS=HERE + '/fast') if os.path.exists(HERE + '/fast/fast_models.abi3.so') else {}                    # only speed: see fast/build.sh
sha = lambda t: hashlib.sha256(t.encode()).hexdigest()

# ---------------------------------------------------------------- the certificates that a file needs, in the form that the writers read
def wanted_blocks(text, names):
    L = text.split('\n'); start = [i for i, l in enumerate(L) if re.match(r'/-! (solution|pair) \d', l)]; end = max(i for i, l in enumerate(L) if l == 'end'); head = L[:start[0]]; out = []; got = set()
    for a, b in zip(start, start[1:] + [end]):
        c = re.match(r'(?:noncomputable )?def (c\d+)_pc', L[a + 1]).group(1)
        if c in names: got.add(c); out += original(L[a:b], c)
    if got != names: raise SystemExit('certificates not found: %s' % sorted(names - got))
    return '\n'.join(head + out + L[end:])
def original(B, c):
    """a converted certificate has no start values: they are computed again from its box and its centre"""
    if any('def %s_x0 ' % c in l for l in B): return B
    import make_certificates as M
    g = lambda k: [int(x) for x in re.findall(r'-?\d+', next(l for l in B if 'def %s_%s ' % (c, k) in l).split(':=')[1])]; ok = next(l for l in B if l.startswith('theorem %s_ok ' % c)); m = re.search(r'\(checkE K(\d+) K(\d+) K(\d+) K(\d+) \S+ \S+ 3 (\d+) (\S+) (\S+) ', ok); gR, gM, cd, yd, n = map(int, m.groups()[:5]); pr = m.group(6); prog, res = M.PROGS[pr]
    q = g('B'); start = [(q[4 * i], q[4 * i + 1]) for i in range(n)]; box = re.search(r'box \[([^\]]*)\]', B[0]); cen = [v << (M.P - 64) for v in g('pc')]
    if box and [round(float(x) * 2 ** 64) for x in box.group(1).split(',')[:3]] == g('pc'): cen = [M.fixed(x) for x in box.group(1).split(',')[:3]]
    x0, y0 = M.zero(prog, res, n, cen, start); o = []
    for l in B:
        if 'def %s_nw ' % c in l: o += ['def %s_x0 : List (ℤ × ℤ) := %s' % (c, M.pl(x0)), 'def %s_y0 : List (List (ℤ × ℤ)) := [%s]' % (c, ', '.join(map(M.pl, y0))), 'def %s_nw : List CT × List (List CT) := newton Ks 3 %d %d %d %s_pc %s_h %s_x0 %s_y0 %s %s' % (c, n, cd, yd, c, c, c, c, pr, m.group(7))]
        elif not l.startswith('theorem %s_f ' % c): o.append(l)
    return o

def other_radii(text, wid):
    """the certificates with the radii that come out on their boxes before they were made wider by wid: some files were made from an older edition of the certificates, with radii found in another way"""
    import make_certificates as M
    L = text.split('\n'); z = lambda v: str(v) if v >= 0 else '(%d)' % v; new = {}
    for c in [m.group(1) for l in L if (m := re.match(r'(?:noncomputable )?def (c\d+)_pc ', l))]:
        g = lambda k: [int(x) for x in re.findall(r'-?\d+', next(l for l in L if 'def %s_%s ' % (c, k) in l).split(':=')[1])]; ok = next(l for l in L if l.startswith('theorem %s_ok ' % c)); m = re.search(r'\(checkE K(\d+) K(\d+) K(\d+) K(\d+) \S+ \S+ 3 (\d+) (\S+) ', ok); gR, gM, cd, yd, n = map(int, m.groups()[:5]); prog, res = M.PROGS[m.group(6)]
        pc, h, x, y = g('pc'), g('h'), g('x0'), g('y0'); x0 = list(zip(x[::2], x[1::2])); y0 = [list(zip(y[i:i + 2 * n:2], y[i + 1:i + 2 * n:2])) for i in range(0, 2 * n * n, 2 * n)]; short = any('def %s_Xd ' % c in l for l in L); check = lambda q, s=False: M.Check(prog, res, n, (cd, yd, gR, gM), pc, q, x0, y0, s); last = check(h, short)
        r = (check(h) if short else last).radii(12) if wid == 0 else check([v - wid for v in h]).radii(6 if n == 12 else 9, n == 12)
        if not (r and last.ok(r, last.B(r))): r = last.radii(12)
        if r is None: return text
        K = last.KR; t = [M.T.csub(K, M.T.caddErr(last.XR[j], r[j], r[n + j]), (M.T.pconst(K, x0[j][0]), M.T.pconst(K, x0[j][1]))) for j in range(n)]
        new[c + '_rR'] = '[%s]' % ', '.join(map(str, r[:n])); new[c + '_rI'] = '[%s]' % ', '.join(map(str, r[n:])); new[c + '_B'] = '[%s]' % ', '.join('(%s, %s, %d, %d)' % (z(x0[j][0]), z(x0[j][1]), M.T.mag1(K, t[j][0]) + 1, M.T.mag1(K, t[j][1]) + 1) for j in range(n))
    return '\n'.join(l.split(' := ')[0] + ' := ' + new[m.group(1)] if (m := re.match(r'(?:noncomputable )?def (c\d+_(?:rR|rI|B)) ', l)) and m.group(1) in new else l for l in L)

# ---------------------------------------------------------------- what was done to a text after the search
def digits_apart(t):
    o = []
    for l in t.split('\n'):
        m = re.match(r'def (c\d+)_pd : PD := ', l)
        if m: i = l.index('unpY ['); e = l.rindex(']'); o += ['def %s_L : List (ℕ × ℕ × ℕ) := %s' % (m.group(1), l[i + 5:e + 1]), l[:i + 5] + m.group(1) + '_L' + l[e + 1:]]
        else: o.append(l)
    return '\n'.join(o)
def forms(t, imports, work):
    """the text as the writer left it, and in the form with the faster check"""
    f = re.sub(r'(?m)^kchk ', 'fchk ', t); k = 'import CSL1.KthV1\n'; kit = next((x for x in imports.split() if x.startswith('CSPK.')), None)
    if kit is None: return [t, f]
    f = f.replace(k, k + 'import %s\n' % kit, 1); r = [f, digits_apart(f)]
    if 'CBLP.PackV1' in imports:
        a, b = work + '/a.lean', work + '/b.lean'; open(a, 'w').write(r[1]); subprocess.run([sys.executable, '-B', '-I', HERE + '/lc/pack_leaves.py', a, b], check=True, stdout=subprocess.DEVNULL); r = [open(b).read()] + r
    return r
def wide_bounds(t, cell):
    """the early writers set the two bounds of the test by the mass ratios (the leaves with 10) only one percent above their numbers; some texts were given wider ones afterwards, as wide as the test allows"""
    B = [int(x) / 2 ** 64 for x in re.findall(r'-?\d+', cell.split(' ', 1)[1])[:4]]; lo, hi = 1 + B[0] + B[2], 1 + B[1] + B[3]
    def f(m):
        y, z = int(m.group(2)), int(m.group(3))
        for e in (.69, .29, .09, .04):
            u, v = int(y * math.exp(e)) + 1, int(z * math.exp(e)) + 1
            if 1.5401 * u / 2 ** 20 * (1 + hi * v / 2 ** 20) < lo ** 3 * .9999: return m.group(1) + '%d, %d' % (u, v) + m.group(4)
        return m.group(0)
    return re.sub(r'(⟨\d+, \d+, )(\d+), (\d+)(, 0, 0, 0, 0, 0, 0, 0, 0⟩, \d+, \d+, \d+⟩, \[\], 10⟩)', f, t)
def one_sign(b):
    """the certificate without its lines for one of the two signs"""
    L = b.split('\n'); return ['\n'.join(l for l in L if not re.match(r'(?:def|fchk|kchk|kjoin|theorem) c\d+_t?%s\d*\b' % s, l)) for s in 'mp']
def settle(t, name, made, head): return re.sub(r'(?m)^/-! .*?-/$', lambda m: '/-! %s -/' % head, t.replace(made, name), count=1)
def in_order(t, C):
    """the certificates in the order of the table: some files hold them in another order than the text of the certificates"""
    P, B, e = blocks(t); K = [re.match(r'/-- (?:pair )?certificate GCPL\.(\w+)\.(c\d+)', b).groups() for b in B]; W = [(r, c) for r, cs in C for c in cs]
    if K == W or sorted(K) != sorted(W): return t
    tail = [b[len(b.rstrip('\n')):] for b in B]; D = dict(zip(K, (b.rstrip('\n') for b in B))); return P + ''.join(D[k] + z for k, z in zip(W, tail)) + e
def blocks(t):
    P = re.split(r'(?m)^(?=/-- (?:pair )?certificate GCPL\.)', t); e = P[-1].rindex('\nend E1FLK.'); tail = P[-1][e:]; P[-1] = P[-1][:e]; return P[0], P[1:], tail

# ---------------------------------------------------------------- one file
def run(cmd, env, work):
    try: subprocess.run([sys.executable, '-B', HERE + '/start.py'] + cmd, env=dict(PATH=os.environ.get('PATH', ''), OMP_NUM_THREADS='1', OPENBLAS_NUM_THREADS='1', MKL_NUM_THREADS='1', **FAST, **env), cwd=work, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=LIMIT)
    except subprocess.TimeoutExpired: pass
def settings(name, key, head):
    """the settings that were in use for a kind of files, the most likely one first; files _lq<number>n.. name their round, and rounds.json has the setting of every round"""
    S = SET[key + ' later'] if key in ('lp1', 'lp2') and re.search(r'_[pqr][gh]\d+$', name) else SET[key]; m = re.search(r'_(lq\d*n)e?(?:i\d+?)?(d?)\d+$', name)
    o = re.search(r'_(am\d+q|ag)\d+(?:x\d+)?$', name); o = SET['order'].get(key, {}).get(o.group(1), []) if o else []; S = [S[i] for i in o] + [s for i, s in enumerate(S) if i not in o]          # rounds of large trees: the setting that was right for most of them first
    if not m or m.group(1) not in ROUNDS: return S
    e = dict(ROUNDS[m.group(1)]); l, p = e.pop('MAXLD', None), e.pop('MAXPD', None)
    if m.group(2) and l: e['MAXL'], e['MAXP'] = l, p
    e.setdefault('STRAT', 'by kind'); W = ['emit_lc_c36.py', 'emit_lc_h36.py', 'emit_lc_j36.py', 'emit_lc_k36.py']                        # four editions of one writer: another one if a round began with it
    if e['writer'] not in W: return [e] + [s for s in S if s != e]
    o = dict(e, ONLYO='1'); V = [w for w in W if w != e['writer']]                                                      # ONLYO: no other strategy where the first one does not come to an end
    return [e, o] + [dict(o, writer=w) for w in V] + [dict(e, writer=w) for w in V] + [s for s in S if s != e]
def neighbour(out, r):
    """a text GCPL.* that is not there: written by the folder certified-discs-light-chart, if it lies beside this one"""
    d = os.path.join(os.path.dirname(os.path.dirname(HERE)), 'certified-discs-light-chart')
    if os.path.exists(d + '/program/make_certificates.py'):
        t = tempfile.mkdtemp(prefix='discs_')
        try:
            subprocess.run([sys.executable, '-B', d + '/program/make_certificates.py', d, t, 'GCPL.' + r], stdout=subprocess.DEVNULL); f = '%s/GCPL/%s.lean' % (t, r)
            if os.path.exists(f): os.makedirs(out + '/GCPL', exist_ok=True); g = '%s/GCPL/%s.lean' % (out, r); shutil.copyfile(f, '%s.%d' % (g, os.getpid())); os.replace('%s.%d' % (g, os.getpid()), g)
        finally: shutil.rmtree(t, ignore_errors=True)
def wide():
    """has this processor AVX-512? Asked of numpy, without the switch that turns it off"""
    ask = 'import sys\nfrom numpy._core._multiarray_umath import __cpu_features__ as f\nsys.exit(0 if f.get("X86_V4") or f.get("AVX512F") else 1)'
    return subprocess.run([sys.executable, '-B', '-c', ask], env={k: v for k, v in os.environ.items() if k != 'NPY_DISABLE_CPU_FEATURES'}).returncode == 0
SAVED = {}
def saved(name):
    """the few texts that no search gives again lie in data/saved_texts.tar.zst"""
    if not SAVED:
        import io, tarfile
        with tarfile.open(fileobj=io.BytesIO(subprocess.run(['zstd', '-dcq', os.path.join(os.path.dirname(HERE), 'data', 'saved_texts.tar.zst')], stdout=subprocess.PIPE, check=True).stdout)) as T: SAVED.update({os.path.basename(m.name)[:-5]: T.extractfile(m).read().decode() for m in T if m.isfile()})
    return SAVED.get(name)
def text(row, out, work):
    name, want, head, imports, cell, certs = row; full = 'E1FLK.' + name; w = re.search(r'emit_(l[bcp])_v(\d+c?)\.py', head); kind, ver = w.group(1), w.group(2); C = [(r.split(':')[0], r.split(':')[1].split(',')) for r in certs.split(';')]; os.makedirs(work + '/txt', exist_ok=True)
    x = saved(name)
    if x is not None and sha(x) == want: return x
    for r in {r for r, _ in C}:
        f = '%s/GCPL/%s.lean' % (out, r)
        if not os.path.exists(f): neighbour(out, r)
        if not os.path.exists(f): raise SystemExit('missing: GCPL.' + r)
        open('%s/txt/%s.lean' % (work, r), 'w').write(wanted_blocks(open(f).read(), {c for a, b in C if a == r for c in b}))
    files = ['%s/txt/%s.lean' % (work, r) for r in dict.fromkeys(r for r, _ in C)]; cn, ci = cell.split(' ', 1); open(work + '/cell.tsv', 'w').write('\t'.join([cn] + re.findall(r'-?\d+', ci)[:10]) + '\n'); open(work + '/want.txt', 'w').write(''.join('%s %s b\n' % (r, c) for r, cs in C for c in cs)); open(work + '/lifts.txt', 'w').write(''.join('%s %s %s\n' % (r, c, q) for r, cs in C for c in cs for q in 'pm'))
    seen = {}; n = 0; S = settings(name, kind + ver, head); usual = files
    def older(k):
        o = ['%s/txt%d/%s' % (work, k, os.path.basename(f)) for f in usual]; os.makedirs('%s/txt%d' % (work, k), exist_ok=True)
        for f, g in zip(usual, o): open(g, 'w').write(other_radii(open(f).read(), WIDER[k]))
        return o
    kept = {}
    clock = kind == 'lp' and int(ver.rstrip('c')) >= 10
    def cut_short(mt, st):
        """a certificate with one sign only (the other one was not needed and was taken out), or as it stood when a clock stopped its search: the combinations with the fewest such certificates first"""
        nonlocal n
        P = kept.get(str((mt, st))) or texts(usual, mt, st); K = [(r, c) for r, cs in C for c in cs]; key = lambda b: re.match(r'/-- (?:pair )?certificate GCPL\.(\w+)\.(c\d+)', b).groups(); V = []
        n += 1; d = search(usual, mt, st, EVERY_STATE='1') if clock else ''; L = sorted((x for x in os.listdir(d + '/E1FLK') if x.endswith('.lean')), key=lambda x: int(re.search(r'(\d+)\.lean$', x).group(1))) if d and os.path.isdir(d + '/E1FLK') else []
        for x in L: V.append([settle(y, full, 'E1FLK.' + x[:-5], head) for y in forms(open('%s/E1FLK/%s' % (d, x)).read(), imports, work)])
        for i, x in enumerate(P):
            h, b, e_ = blocks(x); D = {}; m = len(V[0]) if V else 1
            for T in V:
                for v in blocks(T[i % m])[1]: D.setdefault(key(v), {})[v.rstrip('\n')] = 1
            M = {key(v): v.rstrip('\n') for v in b}; ends = ['\n\n'] * (len(K) - 1) + [b[-1][len(b[-1].rstrip('\n')):]]; W = [[M[k]] if k in M else [] for k in K]
            for w, k in zip(W, K):
                for v in [*D.get(k, {}), *(o for v in [*w, *D.get(k, {})] for o in one_sign(v))]:
                    if v not in w: w.append(v)
            if not all(W): continue
            G = [[v for v in D.get(k, {}) if v != w[0]] for w, k in zip(W, K)]; far = sorted((j for j in range(len(K)) if G[j]), key=lambda j: -len(W[j][0]))          # a clock stops the longest searches: the z longest ones as they stood, the others whole
            for z in range(1, len(far) + 1):
                for s in range(max(len(G[j]) for j in far[:z])):
                    for back in (True, False):
                        u = [w[0] for w in W]
                        for j in far[:z]: u[j] = G[j][max(len(G[j]) - 1 - s, 0) if back else min(s, len(G[j]) - 1)]
                        y = h + ''.join(v + g for v, g in zip(u, ends)) + e_
                        if sha(y) == want: return y
            tried = 0
            for z in range(len(K) + 1):
                for s in itertools.combinations(range(len(K)), z):
                    for q in itertools.product(*[W[j][1:] for j in s]):
                        tried += 1
                        if tried > 30000: break
                        u = [w[0] for w in W]
                        for j, v in zip(s, q): u[j] = v
                        y = h + ''.join(v + g for v, g in zip(u, ends)) + e_
                        if sha(y) == want: return y
    def attempts():
        for m in MATH[:2]:                                                                                             # the two usual forms of the arithmetic
            for i, st in enumerate(S):
                yield usual, m, st
                if clock and i == 0 and re.search(r'_bg\d+$', name): yield None, m, st                                 # in these rounds one file of 150 was stopped by a clock
        if CUT_SHORT: yield from ((None, m, st) for m in MATH[:2] for st in S)                                         # certificates with one sign only, searches that a clock had stopped
        for k in range(len(WIDER)): o = older(k); yield from ((o, m, st) for m in MATH[:2] for st in (S if kind == 'lp' else S[:2]))          # the certificates of an older edition
        for m in MATH[2:]: yield from ((usual, m, st) for st in S)
    def search(files, mt, st, **more):
        d = '%s/o%d' % (work, n); e = dict({k: v for k, v in st.items() if k != 'writer'}, **more)
        if e.get('STRAT') == 'by kind': e['STRAT'] = 'e' if all(k in 'AB' for k in re.findall(r', kind (\w+), ', ''.join(open(f).read() for f in files))) else 'ec'
        if kind == 'lb': run([HERE + '/lb/lc/emit_lb_v%s.py' % ver, d, 'E1FLK', work + '/cell.tsv', '1000000000'] + files, dict(mt, TMDEG='3', SUF='zq', LKR=HERE + '/lb', WANT=work + '/want.txt', TCAP='1000000', **e), work)
        else: run([HERE + '/lc/lc/' + st['writer'], d, 'E1FLK', work + '/cell.tsv', '1000000000'] + files, dict(mt, SUF='zq', LIFTS=work + '/lifts.txt', H84=HERE + '/lc', LKR=HERE + '/lb', TCERT='1000000', **e), work)
        return d
    def texts(files, mt, st):
        """one search; the text that it writes, in every form that occurs"""
        nonlocal n
        n += 1; d = search(files, mt, st)
        made = sorted(os.listdir(d + '/E1FLK')) if os.path.isdir(d + '/E1FLK') else []; made = [x for x in made if x.endswith('.lean')]
        if len(made) != 1: return []
        t = open('%s/E1FLK/%s' % (d, made[0])).read(); T = [t]; own = 'E1FLK.' + made[0][:-5]
        if kind == 'lb':
            if int(ver) <= 5: run([HERE + '/lb/lc/conv3_v1.py', d + '/c', '%s/E1FLK/%s' % (d, made[0])], {}, work); T.append(open('%s/c/E1FLK/%s' % (d, made[0])).read())
            a = [x.replace('\nend ' + own, '\n\nend ' + own) for x in T]; T += a; T += [x.replace('\nset_option autoImplicit', '\n\nset_option autoImplicit', 1) for x in T]
        else:
            T = forms(t, imports, work); T += [x.replace('\nend ' + own, '\n\nend ' + own) for x in T]
            if int(ver.rstrip('c')) <= 8 and '], 10⟩' in t: T += [wide_bounds(x, cell) for x in T]
        return [in_order(settle(x, full, own, head), C) for x in T]
    for files, mt, st in attempts():
        if files is None:
            x = cut_short(mt, st)
            if x: return x
            continue
        T = texts(files, mt, st)
        if files is usual: kept[str((mt, st))] = T
        for i, x in enumerate(T):
            if sha(x) == want: return x
            # certificates of one file can come from different settings: every combination of the blocks seen so far
            h, b, e_ = blocks(x); q = seen.setdefault((i, h, e_), [dict() for _ in b])
            if len(q) != len(b): continue
            new = False
            for u, v in zip(q, b): new |= v not in u; u.setdefault(v, 1)
            size = 1
            for u in q: size *= len(u)
            if new and 1 < size <= 20000:
                for combo in itertools.product(*q):
                    y = h + ''.join(combo) + e_
                    if sha(y) == want: return y
    if not wide(): print('%s: this file was made on a processor with AVX-512, and this one has none: its bytes do not come out here (see README.md)' % full, file=sys.stderr); sys.exit(3)
    raise SystemExit('%s: no setting gives the text with the listed sum' % full)
def part(name): return zlib.crc32(re.match(r'Qm?\d+_m?\d+_\d+', name).group(0).encode()) % 64
if __name__ == '__main__':
    folder, out, names = sys.argv[1], os.path.abspath(sys.argv[2]), [n.split('.', 1)[1] if n.startswith('E1FLK.') else n for n in sys.argv[3:]]; os.makedirs(out + '/E1FLK', exist_ok=True); W = {}
    for n in names: W.setdefault(part(n), set()).add(n)
    left = set(names)
    for k, S in W.items():
        for l in subprocess.run(['zstd', '-dcq', '--long=27', '%s/data/kills_%02d.tsv.zst' % (folder, k)], stdout=subprocess.PIPE, check=True).stdout.decode().split('\n'):
            if l[:l.find('\t')] in S:
                row = l.split('\t'); work = tempfile.mkdtemp(prefix='kills_')
                try:
                    t = text(row, out, work); f = '%s/E1FLK/%s.lean' % (out, row[0]); open('%s.%d' % (f, os.getpid()), 'w').write(t); os.replace('%s.%d' % (f, os.getpid()), f); left.discard(row[0])          # only whole files
                finally: shutil.rmtree(work, ignore_errors=True)
    if left: raise SystemExit('not in the table: ' + ' '.join(sorted(left)))
