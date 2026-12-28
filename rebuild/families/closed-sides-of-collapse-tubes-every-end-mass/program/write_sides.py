"""python3 -B write_sides.py MODULE OUT : writes the Lean file of one module C1MS.<set>.<source>_c<part> below OUT.

The table data/modules.tsv says for every module: edition of the generator, form of the last digits (a or b), module of the tubes that it
closes, and its tubes with the sides A, B or both. The numbers of the tubes are read from the Lean text of that module, OUT/<its path>.lean, or data/tubes/<its path>.lean.
"""
import importlib
import os
import shutil
import sys
import tempfile
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(os.path.dirname(HERE), 'data')
for name in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[name] = '1'
EDITIONS = {'7': ('e7', 'ea_gen_v7', 'v7', 'CB2M.LowListV1', 40), '10': ('e10', 'ea_gen_v10f', 'v10', 'CB2M.HomLeafV5', 60)}
HEAD = ('/-! # %s (coneBoth2 py/ea_cbatch_%s.py, 2026-12-23; input 3 hRestAll): collapse sides of %s, both end equations, EVERY end mass `T`. '
        'Standard axioms only. -/')


def look(mod):
    for l in open(os.path.join(DATA, 'modules.tsv')):
        p = l.rstrip('\n').split('\t')
        if p[0] == mod:
            return p[1], p[2], p[3], [(t.split(':')[0], tuple('AB'.index(s) for s in t.split(':')[1])) for t in p[4].split(',')]
    raise SystemExit('not in the table: ' + mod)


def record(src):
    p = src.split('.')
    return {'TCP': 'TCL.' + '.'.join(p[1:]), 'R0OD': 'EKSL.Ev.COLL.' + src, 'R0OA': 'EKSL.Ev.COLL.' + src}[p[0]]


def same_digits():
    """numpy multiplies complex numbers with one rounding less where the processor has fused steps (x86 since about 2013); the published texts were written so"""
    import numpy as np
    a, b, c, d = 1 + 2.0 ** -30, 1 + 2.0 ** -29, 1 - 2.0 ** -31, 1 + 2.0 ** -28
    w = np.full(8, complex(a, b)) * np.full(8, complex(c, d))
    return all(v == complex(float(Fraction(a) * Fraction(c) - Fraction(b * d)), float(Fraction(a) * Fraction(d) + Fraction(b * c))) for v in w.tolist())


def text(mod, out):
    ed, form, src, want = look(mod)
    os.environ['DIGITS'] = form
    folder, gen, ver, lib, most = EDITIONS[ed]
    path = src.replace('.', '/') + '.lean'
    found = [p for p in (os.path.join(out, path), os.path.join(DATA, 'tubes', path)) if os.path.exists(p)]
    if not found:
        raise SystemExit('the text of the tubes is missing: %s (put it at OUT/%s)' % (src, path))
    os.environ['EMTMP'] = tmp = tempfile.mkdtemp()
    sys.path.insert(0, os.path.join(HERE, folder))
    try:
        X, EC = importlib.import_module(gen), importlib.import_module('ea_coll_v1')
        tubes = {T.name: T for T in EC.tubes([found[0]])}
        rec, name = record(src), mod.split('.')[1]
        body, pre, imp, charts, checks = [], [], [], set(), []
        for t, sides in want:
            T = tubes[t]
            k = {'mix1': 1, 'mix2': 2, 'mix3': 3}[T.cls]
            ns = 'C1MS.%s.%s' % (name, t)
            info, im, pr, lines = X.tube_text(T, '%s.%s.td' % (rec, t), 'EKSL.CE.ChartR0CollMix%dV1.collOK' % k, ns, most, sides)
            if set(sides) - set(info['closed']):
                raise SystemExit('a side stays open: %s %s' % (t, info['why']))
            charts.add(k)
            body += lines
            pre += pr
            imp += im
            checks += ['#print axioms %s.side%s' % (ns, 'AB'[s]) for s in sides]
    finally:
        shutil.rmtree(tmp, ignore_errors=True)
    imports = [rec] + list(dict.fromkeys(['EKSL.CE.ChartR0CollMix%dV1' % k for k in sorted(charts)] + [lib] + imp))
    return '\n'.join(['import %s' % a for a in imports] + [''] + X.HDR + [HEAD % (mod, ver, src), ''] + pre + body + checks + [''])


def main():
    mod, out = sys.argv[1:3]
    t = text(mod, out)
    p = os.path.join(out, mod.replace('.', '/') + '.lean')
    os.makedirs(os.path.dirname(p), exist_ok=True)
    part = '%s.part%d' % (p, os.getpid())
    with open(part, 'w') as f:
        f.write(t)
    os.replace(part, p)
    if not same_digits():
        sys.stderr.write('other last digits than the published text: this processor or this numpy multiplies complex numbers without fused steps\n')
        raise SystemExit(3)


if __name__ == '__main__':
    main()
