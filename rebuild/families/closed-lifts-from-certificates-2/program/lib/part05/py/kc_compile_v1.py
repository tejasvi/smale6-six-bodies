#!/usr/bin/env python3
import json
import sys

SC = 2 ** 80

def compile_ce(m, nr, x):
    op = x[0]
    if op == 'cst':
        re, im = (x[1] * SC, 0) if len(x) == 2 else (x[1], x[2])
        return [['d', re, im, 80]], nr
    if op == 'var':
        return [], m[x[1]]
    if op in ('add', 'sub', 'mul'):
        ix, rx = compile_ce(m, nr, x[1])
        iy, ry = compile_ce(m, nr + len(ix), x[2])
        return ix + iy + [[{'add': 'a', 'sub': 's', 'mul': 'm'}[op], rx, ry]], nr + len(ix) + len(iy)
    if op in ('neg', 'conj'):
        ix, rx = compile_ce(m, nr, x[1])
        return ix + [['n' if op == 'neg' else 'j', rx]], nr + len(ix)
    raise ValueError(op)

def compile_prog(steps, n0):
    kins = [['v', i] for i in range(n0)]
    m = {i: i for i in range(n0)}
    nr = n0
    n = n0
    for st in steps:
        if st['kind'] == 'ce':
            ins, r = compile_ce(m, nr, st['x'])
            kins += ins
            m[n] = r
            nr += len(ins)
        elif st['kind'] == 'rcp':
            kins.append(['i', m[st['x']]])
            m[n] = nr
            nr += 1
        else:
            raise ValueError('compileSteps stops at %s' % st['kind'])
        n += 1
    return kins, m

if __name__ == '__main__':
    r5 = json.load(open(__import__('os').environ['LIBROOT'] + '/part11/py/r5c0tprog_V1.json'))
    ref = json.load(open(__import__('os').environ['LIBROOT'] + '/part11/eng/r5t/r5c0t_kc_prog_v1.json'))
    regs = json.loads(open(__import__('os').environ['LIBROOT'] + '/part11/eng/r5t/r5c0t_kc_regs_v1.txt').read())
    kins, m = compile_prog(r5['steps'], 24)
    same = kins == ref
    firstdiff = next((i for i, (a, b) in enumerate(zip(kins, ref)) if a != b), None)
    regok = all(m[k] == regs[k] for k in range(min(len(regs), 94)))
    print(json.dumps(dict(n_mine=len(kins), n_lean=len(ref), identical=same, first_diff=firstdiff, regof_identical=regok,
                          mine_at=(kins[firstdiff] if firstdiff is not None else None),
                          lean_at=(ref[firstdiff] if firstdiff is not None else None))))
