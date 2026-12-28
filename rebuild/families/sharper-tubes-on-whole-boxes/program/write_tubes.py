#!/usr/bin/env python3
"""write_tubes.py OUT MODULE [MODULE ..]   or   write_tubes.py OUT all [LANES]

Writes the Lean text of tube modules C7S.T.. at OUT/C7S/<name>.lean; with - in place of OUT the texts are only compared.  `data/tubes.tsv.zst` gives for every module
    name, chart, tube it sharpens, edition of the first writer (2 or 3), the exact box (six integers at scale 2^64),
    the start value of the solution at the centre, and for edition 3 the smallest outer radii that are allowed.
The certificate is computed anew (certificate.py): settings are tried in the order of LADDER, the first that passes is used.
Every text is compared with its published SHA-256; code 3 and a line for each text that is not the published one.
"""
import hashlib
import multiprocessing
import os
import subprocess
import sys

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ.setdefault(v, '1')                 # one thread: the same sums in the same order
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.dont_write_bytecode = True
if hasattr(sys, 'set_int_max_str_digits'):
    sys.set_int_max_str_digits(0)
LADDER = ((10, 5, 12, 8), (8, 5, 12, 8), (8, 3, 10, 6))
KERNELS = {}


def table():
    raw = subprocess.run(['zstd', '-dcq', os.path.join(HERE, '..', 'data', 'tubes.tsv.zst')], stdout=subprocess.PIPE, check=True).stdout.decode()
    out = {}
    for line in raw.splitlines():
        name, chart, old, edition, box, start, floor, total = line.split('\t')
        w = [float.fromhex(x) for x in start.split()]
        out['C7S.' + name] = dict(name=name, chart=chart, old=old, edition=edition, box=[int(x) for x in box.split()], start=[complex(a, b) for a, b in zip(w[::2], w[1::2])],
                                  floor=None if floor == '-' else [int(x) for x in floor.split()], total=total)
    return out


def triples(ms):
    return '[' + ', '.join('(%d, %d, %d)' % m for m in ms) + ']'


def pairs(p):
    return '[(%d, %d)]' % p


def text(d):
    """the Lean text of one module, or None when no setting passes"""
    import certificate
    for setting in LADDER:
        key = (d['chart'], setting)
        if key not in KERNELS:
            KERNELS[key] = certificate.Kernel(d['chart'], *setting)
        c = KERNELS[key].cell(d['box'], d['start'], d['floor'])
        if c is not None:
            break
    else:
        return None
    unit = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
    note = 'slimLean1, sharp_emit_v%s.py): sharper certificate, settings (%d, %d, %d, %d), on the exact box of the finished tube C7T.%s' % ((d['edition'],) + setting + (d['old'],))
    f = dict(name=d['name'], chart=d['chart'], note=note, N='%d' % c['N'], N3='%d' % (c['N'] + 3), LR='K%d' % c['LR'], LM='K%d' % c['LM'], DY='%d' % c['DY'],
             ts6=triples(certificate.monomials(c['DC'])), tsY=triples(certificate.monomials(c['DY'])), none='[' + ', '.join(['[]'] * c['N']) + ']',
             radN='[' + ', '.join(map(str, c['radN'])) + ']', rinN='[' + ', '.join(map(str, c['rinN'])) + ']',
             pcs='[' + ',\n  '.join('[((0, 0, 0), (%d)), ((%d, %d, %d), (%d))]' % ((d['box'][2 * b],) + unit[b] + (d['box'][2 * b + 1],)) for b in range(3)) + ']',
             cenSt='[' + ',\n  '.join(pairs(p) for p in c['cen']) + ']', ySt='[' + ',\n  '.join('[' + ', '.join(pairs(p) for p in row) + ']' for row in c['inv']) + ']')
    s = open(os.path.join(HERE, 'text.template'), encoding='utf-8').read()
    for k, v in f.items():
        s = s.replace('<%s>' % k, v)
    return s


def one(job):
    out, m, d = job
    s = text(d)
    if s is None:
        return m, 'no certificate'
    b = s.encode()
    if out != '-':
        p = os.path.join(out, *m.split('.')) + '.lean'
        os.makedirs(os.path.dirname(p), exist_ok=True)
        with open(p + '.part', 'wb') as f:
            f.write(b)
        os.replace(p + '.part', p)
    return m, 'right' if hashlib.sha256(b).hexdigest() == d['total'] else 'not the published text'


def main():
    out, names, T = sys.argv[1], sys.argv[2:], table()
    if names and names[0] == 'all':
        lanes = int(names[1]) if len(names) > 1 else os.cpu_count()
        jobs = sorted(((out, m, d) for m, d in T.items()), key=lambda j: (j[2]['chart'], j[1]))
        with multiprocessing.get_context('spawn').Pool(lanes) as pool:
            r = dict(pool.imap_unordered(one, jobs, 4))
    else:
        r = dict(one((out, m, T[m])) for m in names)
    for m, w in sorted(r.items()):
        if w != 'right':
            print(m, w)
    print('WRITTEN %d, equal to the list %d' % (len(r), sum(w == 'right' for w in r.values())))
    sys.exit(0 if all(w == 'right' for w in r.values()) else 3)


if __name__ == '__main__':
    main()
