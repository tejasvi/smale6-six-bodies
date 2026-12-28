"""make.py MODULE OUT, or make.py --many NAMES OUT: the Lean text of one module FarE6C1.B70.<name>_c<number>, or of every module named in a file, at OUT/<its path>.lean

A file holds up to eight certificates (certificates.py). Each is computed in a process of its own setting, because numpy has to be loaded under it (settings.py).
24 files, in which a certificate came from a tile whose centre is not kept, stand as they are in data/other_files.xz."""
import json, lzma, os, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import tables
from settings import missing, surroundings

HEAD = 'import EBC1S.CheckV2\nimport NKDSharp3.CloseAnyV1\n\nset_option autoImplicit false\n\n/-! exact whole-box checks, difference rows (farE6C1, e6any_v1.py) -/\n\n'


def put(module, text, out):
    p = os.path.join(out, *module.split('.')) + '.lean'
    os.makedirs(os.path.dirname(p), exist_ok=True)
    with open(p, 'w', encoding='utf-8') as f:
        f.write(text)


def work():
    """in a process with one setting: numbers of certificates on stdin, their texts on stdout"""
    import numpy as np
    import certificates as C
    T = tables.trees()
    for line in sys.stdin:
        m, k = line.split()
        name, t, box, z, rd, ell, wide = tables.certificates(m)[int(k)]
        t = T[t]
        print(json.dumps([m, int(k), C.text(name, t['form'], t['chart'], t['E'], t['scale'], box, np.array(z), t['bits'], wide or t['wide'], t['exchange'], rd, ell)]))


def write(job):
    """some files: their certificates sorted by setting, a process each"""
    names, out = job
    todo, text = {}, {}
    for m in names:
        for k, c in enumerate(tables.certificates(m)):
            todo.setdefault(tables.trees()[c[1]]['setting'], []).append('%s %d' % (m, k))
            text.setdefault(m, []).append(None)
    for s, L in todo.items():
        r = subprocess.run([sys.executable, '-I', '-B', os.path.abspath(__file__), '--work'], input='\n'.join(L) + '\n', env=surroundings(s), text=True, stdout=subprocess.PIPE)
        if r.returncode:
            return 1
        for line in r.stdout.splitlines():
            m, k, t = json.loads(line)
            text[m][k] = t
    for m, parts in text.items():
        put(m, HEAD + ''.join(t + '\n' for t in parts), out)
    return 0


def main():
    if sys.argv[1] == '--work':
        return work()
    many = sys.argv[1] == '--many'
    names = open(sys.argv[2]).read().split() if many else [sys.argv[1]]
    with lzma.open(os.path.join(tables.DATA, 'other_files.xz'), 'rt') as f:
        other = dict(part.split('\n', 1) for part in f.read().split('\n#### '))
    for m in names:
        if m in other:
            put(m, other[m], sys.argv[-1])
    names = sorted((m for m in names if m not in other), key=tables.group_of)
    tables.trees()
    for m in names:
        tables.certificates(m)
    with ThreadPoolExecutor(int(os.environ.get('LANES') or len(os.sched_getaffinity(0))) if many else 1) as pool:
        if any(pool.map(write, [(names[i:i + 40], sys.argv[-1]) for i in range(0, len(names), 40)])):
            sys.exit('a process ended with a fault')
    return missing(tables.trees()[c[1]]['setting'] for m in names for c in tables.certificates(m))


sys.exit(main())
