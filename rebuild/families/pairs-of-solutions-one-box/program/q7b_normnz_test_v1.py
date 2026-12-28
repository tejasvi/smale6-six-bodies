#!/usr/bin/env python3
"""q7b_normnz_test_v1"""


import importlib.util
import json
import os
import subprocess
import sys

sys.dont_write_bytecode = True
sys.set_int_max_str_digits(0)
KP = __import__('os').path.dirname(__import__('os').path.abspath(__file__))
FL = __import__('os').path.dirname(__import__('os').path.abspath(__file__))
sys.path.insert(0, FL)
sys.path.insert(0, KP)
import pair_lib_v1 as P
G = P.G
TMPL = '''"""nz_norm.py (written by q7b_normnz_test_v1.py): norm rows N(q) = A^2 - D B^2 of the positivity file nz_ntc.py at both zeros of the pair
box (pair unknowns c_0 .. c_8, v_j (j != J = %(J)d), D); pins-only expressions as they are.  All need Re > 0."""
import sys
if %(kp)r not in sys.path:
    sys.path.insert(0, %(kp)r)
import pair_lib_v1 as _P
NX = %(nx)d
BODY = %(body)r
OUTS = %(outs)r


def nz(x, p): return _P.replay(BODY, OUTS, x, p, %(nin)d)
'''


def load(f, n):
    s = importlib.util.spec_from_file_location(n, f)
    m = importlib.util.module_from_spec(s)
    s.loader.exec_module(m)
    return m


def trace(m, N):
    Q = G.Prog()
    x = [G.Reg(Q, Q.var(a)) for a in range(N)]
    p = [G.Reg(Q, Q.var(N + b)) for b in range(3)]
    o = m.nz(x, p)
    return Q.ins[N + 3:], [r.i for r in o]


def norm_body(N, J, nz, nzOut):
    pb = P.pair_body(N, J, nz)
    st = P.pair_t(N, J, nz)[1]
    n = 2 * N + 3 + len(pb)
    rD = 2 * N - 1
    ins, outs = [], []
    for o in nzOut:
        x, x1 = st[o]
        if x1 is None:
            outs.append(x)
            continue
        ins += [('mul', x, x), ('mul', x1, x1), ('mul', rD, n + 1), ('sub', n, n + 2)]
        outs.append(n + 3)
        n += 4
    return pb + ins, outs


def main():
    for pd in sys.argv[1:]:
        C = json.load(open(os.path.join(pd, 'cert.json')))
        J, N2 = int(C['J']), int(C['N'])
        N = N2 // 2
        mb = load(os.path.join(pd, 'nz_ntc.py'), 'nzb_' + os.path.basename(pd))
        b, o = trace(mb, N)
        body, outs = norm_body(N, J, b, o)
        f = os.path.join(pd, 'nz_norm.py')
        open(f, 'w').write(TMPL % dict(J=J, kp=KP, nx=N2, body=[tuple(t) for t in body], outs=outs, nin=N2 + 3))
        res = os.path.join(pd, 'nzres_norm.json')
        r = subprocess.run([sys.executable, '-I', '-B', os.path.join(KP, 'nz_dc_v1.py'), os.path.join(pd, 'cert.json'), f, res], capture_output=True,
                           text=True)
        open(os.path.join(pd, 'nzdc_norm.out'), 'w').write(r.stdout + '\n' + r.stderr)
        if not os.path.exists(res):
            print('%s: twin failed %s' % (pd, r.stderr[-500:]), flush=True)
            continue
        S = C['SDATA']
        Z = json.load(open(res))
        names = ['K3P', 'K3fP', 'U2', 'U3c', 'X', 'Yc', 'dom', 'Wi']
        line = []
        allok = True
        for i, c in enumerate(Z['cs']):
            kr, ki, e, rad = int(c[0]), int(c[1]), int(c[2]), int(c[3])
            ok = rad * 2 ** e < kr * 2 ** S
            allok = allok and ok
            ratio = (rad * 2.0 ** (e - S) / kr) if kr > 0 else float('inf')
            line.append('%s %.2f%s' % (names[i] if i < len(names) else str(i), ratio, '' if ok else '!'))
        print('%s: NORM ROWS %s | %s' % (os.path.basename(pd), 'ALL Re > radius' if allok else 'FAIL', ' '.join(line)), flush=True)


if __name__ == '__main__':
    main()
