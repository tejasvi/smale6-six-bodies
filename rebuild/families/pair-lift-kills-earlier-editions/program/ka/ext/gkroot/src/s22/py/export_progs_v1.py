#!/usr/bin/env python3

# built sources lean/MixHoTM/{Rows,Kill}{F,H}M{1,2,3}.lean and RowsPM{1,2,3}.lean), so the production mirror evaluates the same
# instruction lists the kernel checker runs.  Output: data/progs_v1/<id>.json + data/progs_v1/MANIFEST.tsv.
# Instruction tuples (hotm_exact_v1.SLP form): ('v', i) | ('c', re, im) | ('a', i, j) | ('s', i, j) | ('m', i, j) | ('n', i) |
# ('k', i, re, im) | ('p', i, e).  Variables: 0..k-1 = parameters (rho2, rho3, s[, te, sg]), k..k+5 = chart unknowns (envOf k 6).
import hashlib
import json
import os
import re

R = '/pair-lift-kit/src/s22'
SRC = R + '/lean/MixHoTM'
OUT = R + '/data/progs_v1'

OPS = {'var': 'v', 'cst': 'c', 'add': 'a', 'sub': 's', 'mul': 'm', 'neg': 'n', 'kmul': 'k', 'pow': 'p'}


def parse_list(txt, name, kind):
    m = re.search(r'^def ' + name + r' : List ' + kind + r' := \[(.*)\]\s*$', txt, re.M)
    if not m:
        raise ValueError('no def ' + name)
    body = m.group(1)
    if kind == 'Nat':
        return [int(x) for x in body.split(',')]
    ins = []
    for tok in re.findall(r'\.(\w+)((?:\s+(?:\(-?\d+\)|-?\d+))*)', body):
        op, args = tok
        nums = [int(a.strip('()')) for a in args.split()]
        ins.append([OPS[op]] + nums)
    return ins


def sha16(b):
    return hashlib.sha256(b).hexdigest()[:16]


def main():
    os.makedirs(OUT, exist_ok=True)
    rows = []
    jobs = []
    for ch, k in (('F', 3), ('H', 3)):
        for c in (1, 2, 3):
            jobs.append(('Rows%sM%d' % (ch, c), 'prog', 'out', k, 'rows', ch))
            jobs.append(('Kill%sM%d' % (ch, c), 'prog', 'out', k, 'kill', ch))
    for c in (1, 2, 3):
        jobs.append(('RowsPM%d' % c, 'progR', 'outR', 5, 'rows', 'P'))
        jobs.append(('RowsPM%d' % c, 'progK', 'outK', 5, 'kill', 'P'))
    chart = {'F': 'factored', 'H': 'huge', 'P': 'pole'}
    for mod, pn, on, k, role, ch in jobs:
        f = SRC + '/' + mod + '.lean'
        raw = open(f, 'rb').read()
        txt = raw.decode()
        ins = parse_list(txt, pn, 'Ins')
        out = parse_list(txt, on, 'Nat')
        cls = 'mix' + mod[-1]
        body = json.dumps({'ins': ins, 'out': out}, separators=(',', ':')).encode()
        rec = dict(id='%s_%s_%s' % (chart[ch], cls, role), chart=chart[ch], cls=cls, role=role, k=k, n=6,
                   lean_module='MixHoTM.' + mod, lean_defs=[mod + '.' + pn, mod + '.' + on], lean_src_sha16=sha16(raw),
                   params=['rho2', 'rho3', 's'] + (['te', 'sg'] if k == 5 else []), ins=ins, out=out, prog_sha16=sha16(body))
        p = OUT + '/' + rec['id'] + '.json'
        with open(p, 'w') as fo:
            json.dump(rec, fo, separators=(',', ':'))
            fo.write('\n')
        rows.append('\t'.join([rec['id'], rec['lean_module'], pn + '/' + on, str(k), str(len(ins)), str(out),
                               rec['lean_src_sha16'], rec['prog_sha16']]))
    with open(OUT + '/MANIFEST.tsv', 'w') as fo:
        fo.write('id\tlean_module\tdefs\tk\tn_ins\tout\tlean_src_sha16\tprog_sha16\n')
        for r in rows:
            fo.write(r + '\n')
    print('\n'.join(rows))


if __name__ == '__main__':
    main()
