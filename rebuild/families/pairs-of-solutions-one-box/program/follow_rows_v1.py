#!/usr/bin/env python3
"""follow_rows_v1.py PARTDIR PROGRAM SUFFIX [MAXDEGREE] [CONSTANTS]: sign of X conj Y at BOTH members of a pair box with a multiplier A = A0 + A1 z_J close to 1 / Y at both members (A0, A1 polynomials in the parameters), and C is not 0.
Writes nz_norm<SUFFIX>.py, nzres_norm<SUFFIX>.json and signm<SUFFIX>.json. Exit 0: all rows pass."""
import json, math, os, sys
import numpy as np
sys.dont_write_bytecode = True; sys.set_int_max_str_digits(0)
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import signc_rows_v1 as SC, pair_sym_v1 as E
NW, V1 = SC.NW, SC.V1; S, S2, U = 1 << 20, 1 << 40, 4096


def ev(b, x, p):
    R = [complex(t) for t in x[:8]] + [complex(t) for t in p]
    for t in b:
        k = t[0]
        R.append(R[t[1]] * R[t[2]] if k == 'mul' else R[t[1]] + R[t[2]] if k == 'add' else R[t[1]] - R[t[2]] if k == 'sub' else -R[t[1]] if k == 'neg' else R[t[1]] * complex(t[2], t[3]) if k == 'kmul' else complex(t[1], t[2]) if k == 'cst' else complex(t[1], t[2]) * 2. ** -t[3])
    return R


def rect(z, r):   # turned rectangle of E
    u = np.conj(z) / abs(z) if abs(z) > 0 else 1.; p, q = int(round(complex(u).real * U)), int(round(complex(u).imag * U)); zu = complex(p, q) * z; m = (abs(p) + abs(q)) * r; return p, q, int(math.ceil((abs(zu.real) + m) * 1.0003 * S2)) + 64, int(math.ceil((abs(zu.imag) + m) * 1.0003 * S2)) + 64


def gap(p, q, u, v, d2):   # least g with (u^2 + v^2) (d2)^2 S^4 <= g^4 (p^2 + q^2) S2^2
    L = (u * u + v * v) * d2 * d2 * S ** 4; Q = (p * p + q * q) * S2 ** 2; g = max(1, int((L / Q) ** .25) - 2)
    while g ** 4 * Q < L: g += max(1, g >> 40)
    return g


def main(pd, nzf, suf, maxdeg='4'):
    C, name = json.load(open(os.path.join(pd, 'cert.json'))), os.path.basename(pd.rstrip('/')); b, o = V1.trace(V1.load(nzf, 'nzm_' + os.path.basename(nzf)[:-3]), int(C['N']) // 2); b = [tuple(t) for t in b]; J = int(C['J']); n0 = len(b); T = E.Twin(C); sc = 2. ** C['SDATA']
    cn = [(SC.dyad(complex(c), 20), SC.dyad(complex(1 / h), 6)) for c, h in zip(C['p0'], C['H'])]; val = lambda q: q[0] * 2. ** -q[2]
    for d in range(1, int(maxdeg) + 1):
        if d not in NW.MON:
            import itertools
            NW.MON[d] = [()] + [m for k in range(1, d + 1) for m in itertools.combinations_with_replacement(range(3), k)]
        f0, f1, us = [], [], []
        for p, x in NW.points(C, min(d + 3, 6)):
            x = np.array(x, complex); c = x[:8]; v = np.insert(x[8:15], J, 1.); s = np.sqrt(x[15]); s = s if abs(s) > 1e-6 else 1e-6; z = [c + s * v, c - s * v]; y = [ev(b, q, p)[o[1]] for q in z]; A1 = (1 / y[0] - 1 / y[1]) / (z[0][J] - z[1][J]); f1.append(A1); f0.append(1 / y[0] - A1 * z[0][J]); us.append([(p[i] - val(cn[i][0])) * val(cn[i][1]) for i in range(3)])
        A = np.array([[np.prod([u[i] for i in m]) if m else 1. for m in NW.MON[d]] for u in us], complex); sz = 1 / np.abs(f0); fit = lambda f: np.linalg.lstsq(A * sz[:, None], np.array(f) * sz, rcond=None)[0]
        q, u = SC.pins(11 + n0, 8, cn); e = b + [tuple(t) for t in q]; q, r0 = SC.poly(11 + len(e), u, fit(f0), d); e += [tuple(t) for t in q]; q, r1 = SC.poly(11 + len(e), u, fit(f1), d); e += [tuple(t) for t in q]; n = 11 + len(e); e += [('mul', r1, J), ('add', r0, n), ('mul', o[0], n + 1), ('mul', o[1], n + 1)]; rA, rw, rt = n + 1, n + 2, n + 3
        sb, so = E.sym_base(J, e, [rw, rt, o[2]]); sb = [tuple(t) for t in sb]; cs = T.run(sb, [r for k in so for r in k]); Z = [complex(q[0], q[1]) / sc for q in cs]; R = [q[3] / sc for q in cs]; B = {}
        for k in range(3): B['p%d' % k], B['q%d' % k], B['u%d' % k], B['v%d' % k] = rect(Z[2 * k + 1], R[2 * k + 1])
        g1 = gap(B['p1'], B['q1'], B['u1'], B['v1'], 1); dl = int(math.ceil((max(1 - Z[2].real, abs(Z[2].imag)) + R[2]) * 1.0005 * S)) + g1 + 8
        if dl >= S * .93: print('%s: degree %d: t not near 1 (%.3f)' % (name, d, dl / S), flush=True); continue
        Dn = U; Nn = min(64 * Dn, Dn * (S - dl) // dl)
        if Nn < 1: continue
        g0 = gap(B['p0'], B['q0'], B['u0'], B['v0'], Nn * Nn + Dn * Dn); dc = np.conj(Z[4]) / abs(Z[4]) * U; x2, y2 = int(round(dc.real)), int(round(dc.imag)); g2 = gap(B['p2'], B['q2'], B['u2'], B['v2'], x2 * x2 + y2 * y2); B.update(Dn=Dn, Nn=Nn, g0=g0, dl=dl, g1=g1, x2=x2, y2=y2, g2=g2); one = 19
        rows = [(so[0][0], one, -Nn * S, Dn * S, g0), (so[0][0], one, -Nn * S, -Dn * S, g0), (so[1][0], one, S, 0, S - dl + g1), (so[1][0], one, 0, S, -dl + g1), (so[1][0], one, 0, -S, -dl + g1), (so[2][0], one, x2 * S, y2 * S, g2)]
        for k in range(3): p, q, u_, v_ = (B['%s%d' % (c_, k)] for c_ in 'pquv'); f = so[k][1]; rows += [(f, one, -p * S2, -q * S2, -u_), (f, one, p * S2, q * S2, -u_), (f, one, q * S2, -p * S2, -v_), (f, one, -q * S2, p * S2, -v_)]
        nb = list(sb); L0 = 19 + len(sb); outs = []
        for i, (f, h, a_, b_, t_) in enumerate(rows): q = L0 + 3 * i; nb += [('kmul', f, a_, b_), ('kmul', h, t_, 0), ('sub', q, q + 1)]; outs.append(q + 2)
        r = SC.run(pd, C, suf, nb, outs, dict(J=J))
        if r is None: continue
        ok, q_ = r; dat = dict(ok=ok, J=J, nzfile=nzf, nz0=n0, ext=[list(t) for t in e[n0:]], oX=o[0], oY=o[1], oC=o[2], rA=rA, rw=rw, rt=rt, SB=B, ratios=q_, deg=d, need=[g0 / S, g1 / S, g2 / S], a=[[z.real, z.imag] for z in Z[::2]], r=R[::2]); json.dump(dat, open(os.path.join(pd, 'signm%s.json' % suf), 'w'))
        print('%s: MULTIPLIER ROWS (Lean test, degree %d, %d + %d instr) %s | worst of w %.3f, t %.3f, C %.3f, E %.3f; dl %.4f' % (name, d, n0, len(e) - n0, 'ALL PASS' if ok else 'FAIL', max(q_[:2]), max(q_[2:5]), q_[5], max(q_[6:]), dl / S), flush=True)
        if ok: return 0
    return 1


if __name__ == '__main__': sys.exit(main(*sys.argv[1:]))
