"""make_box.py MODULE OUT                        the texts of a box, both halves (WHPF.<name> and WHPL.<name>), below OUT
make_box.py --part NR OUT [SHARD NUMBER]     all boxes of data/boxes/<NR>.xz (those with line number = SHARD mod NUMBER)
data/boxes/<NR>.xz: one box a line, sorted by name (see certificate.py for the entries); data/index.tsv: the first name of every part."""
import bisect, contextlib, io, json, lzma, os, runpy, shutil, subprocess, sys, tempfile
P = os.path.dirname(os.path.abspath(__file__)) + '/'; D = os.path.dirname(os.path.dirname(P)) + '/data/'; KEYS = ('name', 'J', 'chart', 'wall', 'digits', 'orders', 'box', 'start', 'fine', 'al')


def kind_env(k):
    """the environment that a kind of last digits needs before numpy is loaded"""
    return dict(DIGITS=k, **(dict(OPENBLAS_CORETYPE='HASWELL', NPY_DISABLE_CPU_FEATURES='X86_V4 AVX512_ICL AVX512_SPR') if k == 'c' else {}))


def part(nr): return [dict(zip(KEYS, json.loads(l))) for l in lzma.open(D + 'boxes/%s.xz' % nr, 'rt')]


def script(name, *argv, **env):
    """one of the programs beside this file, inside this process; what it prints comes back as text"""
    old, av, o = dict(os.environ), sys.argv, io.StringIO(); os.environ.update(env); sys.argv = [name, *argv]
    try:
        with contextlib.redirect_stdout(o): runpy.run_path(P + name, run_name='__main__')
    except SystemExit as e:
        if e.code not in (None, 0): raise RuntimeError('%s: %s' % (name, e.code))
    finally: sys.argv = av; os.environ.clear(); os.environ.update(old)
    return o.getvalue()


def make(r, out, tmp):
    """both texts of one box; None, or what went wrong"""
    from certificate import certificate
    m, J = r['name'], str(r['J']); c = certificate(r)
    if c is None: return 'no certificate'
    os.makedirs(tmp + '/c', exist_ok=True); json.dump(c, open('%s/c/%s.json' % (tmp, m), 'w'))
    if r['chart'] == 'h': say = script('box_scaled.py', tmp + '/c', tmp + '/long', tmp + '/work', m, PKG='WHPF', J=J, CH4='ChartWHHP4V1', CHK='WHCJ.ChartKitV1'); lc = 'WHH4'
    else: say = script('box.py', tmp + '/c', tmp + '/long', tmp + '/work', m, PKG='WHPF', J=J, JGEN='1', WALLP=str(r['wall']), CH4='ChartE3FPV1' if J == '2' else 'ChartE3FP%sV1' % J, CHK='WHPF.ChartKit%sV1' % J); lc = 'E3FP' + J
    s = '%s/long/WHPF/%s.lean' % (tmp, m); os.remove('%s/c/%s.json' % (tmp, m))
    if not os.path.exists(s): return say.strip()[-300:]
    script('light_box.py', s, out, lc); os.remove(s); return None


if __name__ == '__main__':
    a = sys.argv[1:]
    if not a: sys.exit(__doc__)
    sys.path.insert(0, P)
    if a[0] == '--part':
        nr, out, sh, nu = a[1], a[2], int(a[3]) if len(a) > 3 else 0, int(a[4]) if len(a) > 4 else 1; R = [r for i, r in enumerate(part(nr)) if i % nu == sh]; K = sorted({r['digits'] for r in R})
        if len(a) < 6 and len(K) > 1:      # one process for every kind of last digits
            for k in K: subprocess.run([sys.executable, os.path.abspath(__file__), '--part', nr, out, str(sh), str(nu), k], check=True)
            sys.exit(0)
        kind = a[5] if len(a) > 5 else K[0] if K else 'a'; R = [r for r in R if r['digits'] == kind]
    else:
        n = a[0].split('.', 1)[1] if a[0].startswith(('WHPF.', 'WHPL.')) else sys.exit('no box ' + a[0]); I = [l.rstrip('\n').split('\t') for l in open(D + 'index.tsv')]; i = bisect.bisect_right([x[0] for x in I], n) - 1; R = [r for r in part(I[i][1]) if r['name'] == n] if i >= 0 else []
        if not R: sys.exit('no box ' + a[0])
        out, kind = a[1], R[0]['digits']
    os.environ.update(kind_env(kind)); tmp = tempfile.mkdtemp(prefix='boxes_'); bad = 0
    try:
        for r in R:
            e = make(r, os.path.abspath(out), tmp); bad += e is not None; print('WHPF.%s WHPL.%s' % (r['name'], r['name']) if e is None else '%s NOT MADE: %s' % (r['name'], e), flush=True)
    finally: shutil.rmtree(tmp, ignore_errors=True)
    sys.exit(1 if bad else 0)
