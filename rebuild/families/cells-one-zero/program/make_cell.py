"""make_cell.py MODULE OUT                      the text of MODULE below OUT, and of the other half of the same ten cells
make_cell.py --list TAG OUT [SHARD NUMBER]   all files of the list TAG (those with file number = SHARD mod NUMBER)
A module name is <first part>.<TAG>B<4 digits> (heavy file) or <first part>.<TAG>L<4 digits> (light file).  data/lists.tsv says for every TAG which first parts belong to it, the form of the last test, and whether
the list was written in two files (light and heavy) or in the long form (one file), whose shared head file it uses, and whether refused cells were tried again; data/cells/<TAG>.xz holds the cells, one line a cell: middle, half widths, start value of the zero, bound, [DC, DY, LR, LM].
File number n holds the cells 10 n .. 10 n + 9 of the list, without those whose last test fails."""
import contextlib, io, json, lzma, os, re, runpy, shutil, subprocess, sys, tempfile
P = os.path.dirname(os.path.abspath(__file__)) + '/'; D = os.path.dirname(os.path.dirname(P)) + '/data/'
PROG = {'FK': 'cells_mixed.py', 'FB': 'cells_bodyform.py', 'FWI': 'cells_infinite.py', 'WWI': 'cells_infinite.py'}


def table():
    T = {}
    for l in open(D + 'lists.tsv'):
        if l[0] != '#': a = l.rstrip('\n').split('\t'); T[a[0]] = dict(tag=a[0], heavy=a[1], light=a[2], form=a[3], files=a[4], shared=a[5], cells=int(a[6]), retry=a[7], wchart=a[8], digits=a[9] if len(a) > 9 else 'a')
    return T


def kinds(t):
    """kind of the last digits (kit/digits.py) of every file of a list: field "digits" = one letter for all files, then exceptions, for instance  a b:12,40-43 c:7"""
    w = t['digits'].split(); K = {}
    for x in w[1:]:
        k, r = x.split(':')
        for y in r.split(','): u, v = (y.split('-') + [y])[:2]; K.update({n: k for n in range(int(u), int(v) + 1)})
    return lambda n: K.get(n, w[0])


def kind_env(k):
    """the environment that a kind needs before numpy is loaded"""
    return dict(DIGITS=k, **(dict(OPENBLAS_CORETYPE='HASWELL', NPY_DISABLE_CPU_FEATURES='X86_V4 AVX512_ICL AVX512_SPR') if k == 'c' else {}))


def script(name, *argv, **env):
    """one of the programs beside this file, inside this process; what it prints comes back as text"""
    old, av, o = dict(os.environ), sys.argv, io.StringIO(); os.environ.update(env); sys.argv = [name, *argv]
    try:
        with contextlib.redirect_stdout(o): runpy.run_path(P + name, run_name='__main__')
    except SystemExit as e:
        if e.code not in (None, 0): raise RuntimeError('%s: %s' % (name, e.code))
    finally: sys.argv = av; os.environ.clear(); os.environ.update(old)
    return o.getvalue()


def make(t, out, shard, number, tmp, kind='a', only=None):
    """writes the files of the list t with number = shard mod number below out (only: those for which only(number) holds); returns [(heavy module, light module or None)] and what the program said"""
    src = tmp + '/cells.jsonl'
    if not os.path.exists(src):
        with lzma.open(D + 'cells/%s.xz' % t['tag'], 'rt') as f, open(src, 'w') as o: o.writelines('{"cell": %s}\n' % l.rstrip('\n') for l in f)
    k = t['form']; long = tmp + '/long'; env = dict(PKGC=t['heavy'], PKGL=t['light'], RETRY=t['retry'], HEADS=t['shared'], WCHART=t['wchart'], **kind_env(kind)); done = []
    say = script(PROG.get(k, 'cells.py'), src, t['tag'], '10', long, tmp + '/work', str(shard), str(number), CHART=k[:-1] if k == 'FK' else k, **env); d = long + '/' + t['heavy'].replace('.', '/')
    for f in sorted(os.listdir(d)):
        m = f[:-5]; h = '%s/%s/%s' % (out, t['heavy'].replace('.', '/'), f); os.makedirs(os.path.dirname(h), exist_ok=True)
        if '\ntheorem held ' not in open(d + '/' + f).read() or only and not only(int(m[-4:])): os.remove(d + '/' + f); continue      # no cell of these ten passed the last test
        if t['files'] == 'long': shutil.move(d + '/' + f, h); done.append((t['heavy'] + '.' + m, None)); continue
        w = tmp + '/two'; script('light_form.py', d + '/' + f, w, 'E3W' if k.startswith('W') else 'E3F', **env); x = w + '/' + t['heavy'].replace('.', '/') + '/' + f; lm = m[:-5] + 'L' + m[-4:]; y = '%s/%s/%s.lean' % (w, t['light'].replace('.', '/'), lm)
        if t['shared'] != 'no': script('shared_head.py', x, x + '.2', **env); os.replace(x + '.2', x)
        l = '%s/%s/%s.lean' % (out, t['light'].replace('.', '/'), lm); os.makedirs(os.path.dirname(l), exist_ok=True); shutil.move(x, h); shutil.move(y, l); os.remove(d + '/' + f); done.append((t['heavy'] + '.' + m, t['light'] + '.' + lm))
    return done, say


if __name__ == '__main__':
    T = table(); a = sys.argv[1:]; want = None
    if not a: sys.exit(__doc__)
    if a[0] == '--list':
        t, out, shard, number = T[a[1]], a[2], int(a[3]) if len(a) > 3 else 0, int(a[4]) if len(a) > 4 else 1; of = kinds(t); K = sorted({of(n) for n in range(shard, (t['cells'] + 9) // 10, number)})
        if len(a) < 6 and len(K) > 1:      # one process for every kind of last digits
            for k in K: subprocess.run([sys.executable, os.path.abspath(__file__), '--list', a[1], out, str(shard), str(number), k], check=True)
            sys.exit(0)
        kind = a[5] if len(a) > 5 else K[0] if K else 'a'; only = lambda n: of(n) == kind
    else:
        q = re.fullmatch(r'(.+)\.([A-Za-z0-9_]+?)([BL])(\d{4})', a[0]); t = T.get(q.group(2)) if q else None
        if not t or q.group(1) != t['heavy' if q.group(3) == 'B' else 'light']: sys.exit('no list for ' + a[0])
        out, shard, number, want = a[1], int(q.group(4)), 10 ** 6, a[0]; kind = kinds(t)(shard); only = None
    os.environ.update(kind_env(kind)); tmp = tempfile.mkdtemp(prefix='cells_')
    try: done, say = make(t, os.path.abspath(out), shard, number, tmp, kind, only)
    finally: shutil.rmtree(tmp, ignore_errors=True)
    if want and want not in [m for z in done for m in z]: sys.exit('not made: ' + want + ' | ' + say.strip()[-300:])
    print('\n'.join(m for z in done for m in z if m))
