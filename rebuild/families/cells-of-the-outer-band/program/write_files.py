#!/usr/bin/env python3
"""write_files.py OUT MODULE [MODULE ..]   or   write_files.py OUT @LIST [LANES]
Writes the Lean texts of the named modules BDA.<list>c<job>_<k> and BDA.<list>t<job> to OUT/BDA/. One job makes the files of a few boxes together, so all files of the job are written.
data/jobs.tsv says which form of the program, which chart, region and kind of last digits belong to a job; data/cells/<list>.jsonl.xz holds its cells: centre, half widths, an approximate zero and the degrees.
Every job runs in a process of its own (about 5 seconds)."""
import lzma, os, re, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, '..', 'data')
FORM = {'amd512': 'a', 'intel512': 'b', 'avx2': 'c'}      # kinds of last digits, see kit/digits.py


def jobs_of(mods):
    want = {}
    for m in mods:
        g = re.fullmatch(r'BDA\.([A-Za-z]+)[ct](\d+)(?:_\d+)?', m)
        if not g:
            sys.exit('not a module of this program: ' + m)
        want.setdefault(g.group(1), set()).add(g.group(2))
    return want


def main():
    out = os.path.abspath(sys.argv[1])
    lanes = 1
    if sys.argv[2].startswith('@'):
        mods = [l.split()[0] for l in open(sys.argv[2][1:]) if l.strip()]
        lanes = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    else:
        mods = sys.argv[2:]
    want = jobs_of(mods)
    how = {}
    for l in open(os.path.join(DATA, 'jobs.tsv')):
        f = l.rstrip('\n').split('\t')
        if f[0] in want and f[1] in want[f[0]]:
            how[f[0], f[1]] = f[2:6]
    for a in want:
        for k in want[a]:
            if (a, k) not in how:
                sys.exit('BDA.%s, job %s: not in data/jobs.tsv, its files go out as texts' % (a, k))
    os.makedirs(out, exist_ok=True)
    with tempfile.TemporaryDirectory() as tmp:
        def run(a, k, line):
            x, ch, reg, form = how[a, k]
            w = os.path.join(tmp, a + k)
            os.makedirs(w)
            open(w + '/job.json', 'w').write(line)
            env = dict(os.environ, CH=ch, REGION=reg, NC='26', OMP_NUM_THREADS='1', OPENBLAS_NUM_THREADS='1', PYTHONDONTWRITEBYTECODE='1', KIND=FORM[form])
            r = subprocess.run([sys.executable, '-B', '%s/write_%s.py' % (HERE, x), w + '/job.json', out, 'BDA', w + '/work'], env=env, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True)
            return '' if r.returncode == 0 else 'BDA.%s job %s: %s' % (a, k, r.stderr.strip().split('\n')[-1])
        T = []
        for a in sorted(want):
            for l in lzma.open(os.path.join(DATA, 'cells', a + '.jsonl.xz'), 'rt'):
                k = re.search(r'"job": (\d+)', l[:200]).group(1)
                if k in want[a]:
                    T.append((a, k, l))
        with ThreadPoolExecutor(lanes) as ex:
            bad = [b for b in ex.map(lambda t: run(*t), T) if b]
    if bad:
        sys.exit('\n'.join(bad[:20]))


main()
