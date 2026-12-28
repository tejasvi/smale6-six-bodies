#!/usr/bin/env python3
"""write_tubes.py OUT MODULE [MODULE ..]   or   write_tubes.py OUT all [LANES]   or   write_tubes.py OUT @LIST [LANES]

Writes the Lean text of modules R0O.., R0O2.. to R0O16.. at OUT/<path>.lean, about ten tubes a file.  With - in place of OUT
the texts are only compared with their sums and no file is written.
  data/modules.tsv.zst   module, kind of processor (a, b or d, see certificate.py), chart, number of tubes, SHA-256 of the text
  data/tubes.tsv.zst     the tubes in the same order: name, setting, exact box (six integers at scale 2^64), start value
The certificates are computed anew (certificate.py).  Every text is compared with its published SHA-256; code 3 and a line for
each text that is not the published one.
"""
import collections
import hashlib
import multiprocessing
import os
import subprocess
import sys

for v in ('OPENBLAS_NUM_THREADS', 'OMP_NUM_THREADS', 'MKL_NUM_THREADS'):       # before numpy is loaded
    os.environ.setdefault(v, '1')
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.dont_write_bytecode = True
if hasattr(sys, 'set_int_max_str_digits'):
    sys.set_int_max_str_digits(0)
KERNELS = {}


def lines(name):
    return subprocess.run(['zstd', '-dcq', '--long=27', os.path.join(HERE, '..', 'data', name)], stdout=subprocess.PIPE, check=True).stdout.decode().splitlines()


def table(wanted):
    """{module: (kind, chart, SHA-256, its tubes)} for the wanted names (None = all)"""
    tubes, at, out = lines('tubes.tsv.zst'), 0, collections.OrderedDict()
    for line in lines('modules.tsv.zst'):
        module, kind, chart, n, total = line.split('\t')
        if wanted is None or module in wanted:
            out[module] = kind, chart, total, tubes[at:at + int(n)]
        at += int(n)
    return out


def triples(ms):
    return '[' + ', '.join('(%d, %d, %d)' % m for m in ms) + ']'


def pairs(p):
    return '[(%d, %d)]' % p


def text(module, kind, chart, tubes):
    import certificate
    head, one = (open(os.path.join(HERE, f), encoding='utf-8').read() for f in ('head.template', 'tube.template'))
    out = [head.replace('<chart>', chart).replace('<module>', module).replace('<cell>', module.split('.')[1])]
    unit = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
    for line in tubes:
        name, setting, box, start = line.split('\t')
        key = kind, chart, setting
        if key not in KERNELS:
            KERNELS[key] = certificate.Kernel(chart, *map(int, setting.split(',')), kind)
        w, box = [float.fromhex(x) for x in start.split()], [int(x) for x in box.split()]
        c = KERNELS[key].cell(box, [complex(a, b) for a, b in zip(w[::2], w[1::2])])
        if c is None:
            return None
        f = dict(name=name, module=module, chart=chart, LR='K%d' % c['LR'], LM='K%d' % c['LM'], DY='%d' % c['DY'], ts6=triples(certificate.monomials(c['DC'])), tsY=triples(certificate.monomials(c['DY'])),
                 radN='[' + ', '.join(map(str, c['radN'])) + ']', rinN='[' + ', '.join(map(str, c['rinN'])) + ']',
                 pcs='[' + ',\n  '.join('[((0, 0, 0), (%d)), ((%d, %d, %d), (%d))]' % ((box[2 * b],) + unit[b] + (box[2 * b + 1],)) for b in range(3)) + ']',
                 cenSt='[' + ',\n  '.join(pairs(p) for p in c['cen']) + ']', ySt='[' + ',\n  '.join('[' + ', '.join(pairs(p) for p in row) + ']' for row in c['inv']) + ']')
        s = one
        for k, v in f.items():
            s = s.replace('<%s>' % k, v)
        out.append(s)
    if len(tubes) == 1:                             # a file with a single tube has four more lines at its end
        out.append(4 * ('#print axioms PK2.%s.tube\n' % name))
    return ''.join(out)


def write(job):
    out, module, kind, chart, total, tubes = job
    s = text(module, kind, chart, tubes)
    if s is None:
        return module, 'a tube without certificate'
    b = s.encode()
    if out != '-':
        p = os.path.join(out, *module.split('.')) + '.lean'
        os.makedirs(os.path.dirname(p), exist_ok=True)
        with open(p + '.part', 'wb') as f:
            f.write(b)
        os.replace(p + '.part', p)
    return module, 'right' if hashlib.sha256(b).hexdigest() == total else 'not the published text'


def main():
    out, names, lanes = sys.argv[1], sys.argv[2:], 1
    wanted = set(names)
    if names[0] == 'all' or names[0].startswith('@'):
        lanes = int(names[1]) if len(names) > 1 else os.cpu_count()
        wanted = None if names[0] == 'all' else {l.strip() for l in open(names[0][1:]) if l.strip()}
    T = table(wanted)
    if wanted is not None and len(T) != len(wanted):
        sys.exit('no such module: ' + ' '.join(sorted(wanted - set(T))[:5]))
    jobs, r = [(out, m) + t for m, t in T.items()], {}
    if lanes > 1:
        with multiprocessing.get_context('spawn').Pool(lanes) as pool:
            r.update(pool.imap_unordered(write, jobs, 2))
    else:
        r.update(map(write, jobs))
    for m, w in sorted(r.items()):
        if w != 'right':
            print(m, w)
    print('WRITTEN %d, equal to the list %d' % (len(r), sum(w == 'right' for w in r.values())))
    sys.exit(0 if len(r) == len(T) and all(w == 'right' for w in r.values()) else 3)


if __name__ == '__main__':
    main()
