#!/usr/bin/env python3
"""write_files.py OUT MODULE [MODULE ..]   or   write_files.py OUT @LIST [LANES]
Writes the Lean texts of the named modules of the packages LWF and LWZ to OUT/LWF/ and OUT/LWZ/. One root box makes its files together, so all files of the box are written.
data/steps.tsv says for every root box which steps it needs, in which variant, and with which kind of last digits:
  G<n>        a box round the curve of five zeros: cells LWF.Gr<n>c.., trees LWZ.GKr<n>..       (fam_g_v1, v2 or v5; then split_loc, split_b2)
  S R N <n>   a box of the strip, of the rim, or with the other sign of one zero                (strip_v2 or strip_v3; then split_loc, split_b2)
  C<n>        a box of the corner family: LWF.Cr<n>.., LWZ.FKr<n>..                             (emit_lwfam, emit_lwloc, emit_lwedge, emit_lwpart, emit_lwneg, tree_kill, ..)
  Z<zero><kind><n>  a root box of one of the four first zeros in one of four charts             (emit_lw; then split_tree)
Every step runs in a process of its own."""
import gzip, lzma, os, re, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor

P = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(P, '..', 'data')
FORM = {'amd512': 'a', 'intel512': 'b', 'avx2': 'c'}      # kinds of last digits, see kit/digits.py


def box_of(m):
    for r, f in ((r'(?:LWF\.Gr|LWZ\.GKr)(\d+)(?:\D.*)?', 'G%s'), (r'(?:LWF\.Cr|LWZ\.FKr)(\d+)(?:\D.*)?', 'C%s')):
        g = re.fullmatch(r, m)
        if g: return f % g.group(1)
    g = re.fullmatch(r'(?:LWF\.|LWZ\.F)([SRN])r(\d+)(?:\D.*)?', m)
    if g: return g.group(1) + g.group(2)
    g = re.fullmatch(r'LWZ\.(Z\d+)(A|K|Sm|Sp)r(\d+)(?:\D.*)?', m)
    if g: return ''.join(g.groups())
    sys.exit('not a module of this program: ' + m)


def py(form, prog, *a, **env):
    e = dict(os.environ, OMP_NUM_THREADS='1', OPENBLAS_NUM_THREADS='1', PYTHONDONTWRITEBYTECODE='1', TREELIM='1000000', KIND=FORM[form]); e.update(env)
    r = subprocess.run([sys.executable, '-B', '%s/%s.py' % (P, prog)] + [str(x) for x in a], env=e, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if r.returncode: raise RuntimeError(prog + ': ' + r.stdout.strip().split('\n')[-1][-200:])


def leaves(p): return os.path.exists(p) and len(re.findall(r'(?m)^namespace C', open(p).read())) > 10


def split_box(s1, src, n, form, x, names):
    """the trees of one box: each zero in a module of its own, large trees in parts of at most ten cells"""
    if not os.path.islink(s1 + '/LWF'):
        shutil.rmtree(s1 + '/LWF', ignore_errors=True); os.symlink(src + '/LWF', s1 + '/LWF')
    for s, b in names:
        if not os.path.exists('%s/LWZ/%s.lean' % (s1, b)): continue
        py(form, 'split_loc_v1_' + x, s1, n, 10, src, *([b] if x == 'G' else []))
        if os.path.exists('%s/LWZ/%sb2.lean' % (s1, b)):
            shutil.copy('%s/LWZ/%sb2.lean' % (s1, b), src + '/LWZ/')
            if leaves('%s/LWZ/%sb2.lean' % (src, b)): py(form, 'split_b2_v1_' + x, src, 10, n + s)


def move_cells(s1, src):
    for f in os.listdir(s1 + '/LWF'): shutil.move(s1 + '/LWF/' + f, src + '/LWF/' + f)


def box_g(n, S, w, src):
    v, form = S['all']; s1 = w + '/s1'; k = int(n); v, _, skip = v.partition('+skip=')      # skip = trees that the published files leave out
    if k < 5000: a = (DATA + '/FAM_BD1.jsonl.gz', k, 0)
    elif k < 10000: a = (DATA + '/FAM_EXT.jsonl.gz', k - 5000, 5000)
    elif k < 50000: a = (DATA + '/FAM_BD1.jsonl.gz', k - 10000, 10000)
    else:
        for l in lzma.open(DATA + '/cells/boxes_from_50000.jsonl.xz', 'rt'):
            i, t = l.split('\t', 1)
            if i == n: break
        else: raise RuntimeError('no cells for box ' + n)
        with gzip.open(w + '/one.jsonl.gz', 'wt') as o: o.write(t)
        a = (w + '/one.jsonl.gz', 0, k)
    py(form, 'fam_g_' + v, a[0], a[1], s1, a[2], SKIP=skip, RGK='T' if k < 10000 or 50000 <= k < 60000 else 'U' if k < 20000 or 60000 <= k < 70000 else 'L')
    move_cells(s1, src); split_box(s1, src, n, form, 'G', (('', 'GKr' + n), ('P', 'GKr' + n + 'P')))


def box_s(kind, n, S, w, src):
    v, form = S['all']; s1 = w + '/s1'; env = {'PX': kind}
    if v.startswith('ONLY='): env['ONLY'] = v[5:]
    py(form, 'strip_v3' if kind == 'N' else 'strip_v2', DATA + ('/RIM_v1.jsonl.gz' if kind == 'R' else '/STRIP_v2.jsonl.gz'), n, s1, **env)
    move_cells(s1, src); split_box(s1, src, n, form, kind, (('', 'F%sr%s' % (kind, n)),))


def box_c(n, S, w, src):
    A = (DATA + '/FAMILY_class1__LW1K_BDP.jsonl.gz', DATA + '/GROUPS_v1.tsv'); CUT = DATA + '/FAMILY_ROOT_BOXES_CUT__LW1K.jsonl.gz'
    py(S['cells'][1], 'emit_lwfam_v1', A[0], n, src, 'LWF.C', 12)
    if 'cellkill' in S: py(S['cellkill'][1], 'emit_lwfam_kill_v1', A[0], n, src, 'LWF.C', 12)
    def tree(step, suf, prog, a, **env):
        v, form = S[step]; how = v.split('+'); d = '%s/%s' % (w, step); os.makedirs(d + '/LWZ'); os.symlink(src + '/LWF', d + '/LWF')
        if how[0].startswith('fast:'):       # the largest boxes: the same writer with a faster search for the tree
            _, prog, only, ed = how[0].split(':'); env = dict(SUF=suf, ONLY=only, EDITION=ed)      # ed = older | empty: which edition of the search
            py(form, 'emit_lwfast_v1', prog + '.py', *a, d, src, **env)
        else: py(form, prog, *a, d, src, **env)
        b = 'FKr%s%s' % (n, suf)
        if 'split' in how:
            p = d + '/p'; os.makedirs(p + '/LWZ'); py('amd512', 'split_loc_v1', d, n, 10, p, b)
            if os.path.exists('%s/LWZ/%sb2.lean' % (d, b)):
                shutil.copy('%s/LWZ/%sb2.lean' % (d, b), p + '/LWZ/')
                for h in how:
                    if h.startswith('b2s:'): py('amd512', 'split_b2_v1', p, h[4:], n + suf)      # bridge cells in pieces of this size
            for f in os.listdir(p + '/LWZ'): shutil.copy(p + '/LWZ/' + f, d + '/LWZ/' + f)
        for f in os.listdir(d + '/LWZ'): shutil.copy(d + '/LWZ/' + f, src + '/LWZ/' + f)
    if 'root' in S:
        v = S['root'][0].split('+')[0]; tree('root', '', 'emit_lwloc_v1' if v == 'v1' else 'emit_lwloc_v2', (A[0], A[1], n), **({} if v == 'v1' else dict(BSUF=v[2:])))
    if 'E' in S: tree('E', 'E', 'emit_lwedge_v1', (A[0], A[1], CUT, n))
    if 'P' in S: tree('P', 'P', 'emit_lwpart_v1', (A[0], A[1], CUT, n))
    if 'N' in S: tree('N', 'N', 'emit_lwneg_v1', (A[0], A[1], CUT, n), NEG=S['N'][0].split('+')[0])
    if 'X' in S: tree('X', 'X', 'emit_lwedge_v2', (A[0], A[1], CUT, n), SUF='X', ONLY=S['X'][0].split('+')[0])
    if 'k' in S: py('amd512', 'tree_kill_v1', src, n)


def box_z(z, k, n, S, w, src):
    v, form = S['all']; how = v.split('+'); py(form, how[0], k, z, '%s/cells/%s__LW1%s.jsonl.gz' % (DATA, z, k), n, src, 'LWZ.%s%sr' % (z, k), 12)
    if len(how) > 1: py(form, how[1].split(':')[0], src, '%s%sr%s' % (z, k, n), how[1].split(':')[1])


def one(b, S, out):
    with tempfile.TemporaryDirectory() as w:
        src = w + '/src'; [os.makedirs(src + x) for x in ('/LWF', '/LWZ', '/fam')]
        try:
            if b[0] == 'G': box_g(b[1:], S, w, src)
            elif b[0] in 'SRN': box_s(b[0], b[1:], S, w, src)
            elif b[0] == 'C': box_c(b[1:], S, w, src)
            else: box_z(*re.fullmatch(r'(Z\d{4})(A|K|Sm|Sp)(\d+)', b).groups(), S, w, src)
        except Exception as ex: return '%s: %s' % (b, ex)
        for d in ('LWF', 'LWZ'):
            for f in os.listdir('%s/%s' % (src, d)):
                if f.endswith('.lean'): q = '%s/%s/.%s.part%d' % (out, d, f, os.getpid()); shutil.copy('%s/%s/%s' % (src, d, f), q); os.replace(q, '%s/%s/%s' % (out, d, f))      # in one step, a reader never sees half a file
    return ''


def main():
    out = os.path.abspath(sys.argv[1]); lanes = 1
    if sys.argv[2].startswith('@'): mods = [l.split()[0] for l in open(sys.argv[2][1:]) if l.strip()]; lanes = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    else: mods = sys.argv[2:]
    kept = [m for m in mods if re.fullmatch(r'LWZ\.FKr596E.*', m)]
    if kept: sys.exit('published as a text, not written by this program (texts.list): ' + ' '.join(kept[:3]))
    B = {box_of(m) for m in mods}; S = {}
    for l in open(DATA + '/steps.tsv'):
        f = l.rstrip('\n').split('\t')
        if f[0] in B: S.setdefault(f[0], {})[f[1]] = (f[2], f[3])
    no = sorted(B - set(S))
    if no: sys.exit('not in data/steps.tsv: ' + ' '.join(no[:10]))
    [os.makedirs(out + x, exist_ok=True) for x in ('/LWF', '/LWZ')]
    with ThreadPoolExecutor(lanes) as ex: bad = [r for r in ex.map(lambda b: one(b, S[b], out), sorted(B)) if r]
    if bad: sys.exit('\n'.join(bad[:20]))


main()
