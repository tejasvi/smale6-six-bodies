"""make_light.py MODULE OUT                    the text of MODULE below OUT
make_light.py --run RUN OUT [SHARD NUMBER]    all files of a run (those whose line number = SHARD mod NUMBER)
A module name is <first part>.<name>L<4 digits>, its run <first part>.<name>.
data/<first part>/<name>.xz: one file a line: [number, kind of last digits, heavy file, chart, folder of the equations, cells]; a cell: [number, [DC, DY, LR, LM], box, start, fine] (see light.py), as a sixth entry the parameters to which the start value belongs, when these are not the middle of the box."""
import json, lzma, os, re, subprocess, sys
P = os.path.dirname(os.path.abspath(__file__)) + '/'; D = os.path.dirname(os.path.dirname(P)) + '/data/'


def kind_env(k):
    """the environment that a kind of last digits needs before numpy is loaded"""
    return dict(DIGITS=k, **(dict(OPENBLAS_CORETYPE='HASWELL', NPY_DISABLE_CPU_FEATURES='X86_V4 AVX512_ICL AVX512_SPR') if k == 'c' else {}))


def rows(run):
    f = D + run.replace('.', '/') + '.xz'
    if not os.path.exists(f): sys.exit('no run ' + run)
    return [json.loads(l) for l in lzma.open(f, 'rt')]


def make(run, r, out):
    """writes one file; None, or what went wrong"""
    import light
    first, name = run.split('.'); m = '%s.%sL%04d' % (first, name, r[0]); C = [light.certificate(r[3], *c[1:]) for c in r[5]]; bad = [c[0] for c, q in zip(r[5], C) if q is None]
    if bad: return '%s: no certificate for cell %s' % (m, bad)
    t = light.file_text(m, r[2], r[3], r[4], ['%sC%05d' % (name, c[0]) for c in r[5]], C); f = '%s/%s.lean' % (out, m.replace('.', '/')); d, b = os.path.split(f); os.makedirs(d, exist_ok=True); p = '%s/.%s.part%d' % (d, b, os.getpid())
    open(p, 'w').write(t); os.replace(p, f); print(m, flush=True)      # in one step to its place, also beside other calls


def wide(kind):
    """the kinds a and b need AVX-512: without it the text is written, but its last digits can differ"""
    if kind == 'c': return True
    try: from numpy._core._multiarray_umath import __cpu_features__ as f
    except ImportError: from numpy.core._multiarray_umath import __cpu_features__ as f
    if f.get('X86_V4', f.get('AVX512_SKX')): return True
    sys.stderr.write('written, but this processor has no AVX-512: the last digits, and so the SHA-256, can differ from the published file (see README.md)\n'); return False


if __name__ == '__main__':
    a = sys.argv[1:]
    if not a: sys.exit(__doc__)
    if a[0] == '--run':
        run, out, sh, nu = a[1], a[2], int(a[3]) if len(a) > 3 else 0, int(a[4]) if len(a) > 4 else 1; R = [r for i, r in enumerate(rows(run)) if i % nu == sh]; K = sorted({r[1] for r in R})
        if len(a) < 6 and len(K) > 1:      # one process for every kind of last digits
            Q = [subprocess.run([sys.executable, os.path.abspath(__file__), '--run', run, out, str(sh), str(nu), k]).returncode for k in K]; sys.exit(max(Q, key=lambda r: (r not in (0, 3), r)))
        kind = a[5] if len(a) > 5 else K[0] if K else 'a'; R = [r for r in R if r[1] == kind]
    else:
        q = re.fullmatch(r'(\w+\.\w+)L(\d{4})', a[0]) or sys.exit('no light file ' + a[0]); run, out = q.group(1), a[1]; R = [r for r in rows(run) if r[0] == int(q.group(2))]
        if not R: sys.exit('no file ' + a[0])
        kind = R[0][1]
    os.environ.update(kind_env(kind)); sys.path.insert(0, P); E = [e for e in (make(run, r, os.path.abspath(out)) for r in R) if e]
    if E: sys.exit('NOT MADE: ' + '; '.join(E))
    if not wide(kind): sys.exit(3)
