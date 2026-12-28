import sys, re
sys.dont_write_bytecode = True
import numpy as np
import hkill_emit_v8 as V8
from hkill_emit_v8 import *
from hkill_emit_v7 import colweights, rowpow, pivots, pivinv, fpiv
from hkill_emit_v5 import packp, scale_of


def hmod9_(o, s, mode=0, cw=7):
    r = [o.rb(s, 'R', i) for i in range(3)]
    if None in r: return dict(kill=False, why='ratio')
    t0, t2, t3 = [x[0] for x in r]; S = o.dm(o.bt, 1 << 64, [M3], [M2])
    if S is None: return dict(kill=False, why='forcing')
    S = (S >> 64) + 1; q1 = o.dm(o.bt, 1 << 64, [M1], [M3]); q0 = o.dm(o.bt, 1 << 64, [], [M3])
    if q1 is None or q0 is None: return dict(kill=False, why='forcing')
    q1, q0 = q1 / 2.0 ** 128, q0 / 2.0 ** 128; s_ = S / 2.0 ** 64; f0, f2, f3 = [(x / 2.0 ** 32) ** 3 for x in (t0, t2, t3)]
    g = ((q1 + f0 * q0 + f3) * s_ + f2) / (s_ + 1 + (q1 + q0) * s_)
    if g > f0: g = ((q1 + f3) * s_ + f2) / (s_ + 1 + q1 * s_)
    GN = max(t2 ** 3, int(g * (1 + 2.0 ** -30) * 2.0 ** 96) + 1); A_ = None
    for _ in range(4):
        if GN >= .97 * 2 ** 96: return dict(kill=False, why='G %.2f' % (GN / 2.0 ** 96))
        a = [o.dm(o.bt, (1 << 96) - GN, [M1], [M3]), o.dm(o.bt, max(t0 ** 3 - GN, 0), [], [M3])]
        if None in a: return dict(kill=False, why='forcing')
        A_ = (sum(a) >> 64) + 1
        if (A_ + t3 ** 3) * S + (t2 ** 3 << 64) <= GN * (S + T64): break
        GN = GN + (GN >> 12) + 1
    else: return dict(kill=False, why='G bound')
    if GN >= .97 * 2 ** 96: return dict(kill=False, why='G %.2f' % (GN / 2.0 ** 96))
    rN = -(-((t0 ** 3 + GN) << 64) // ((1 << 96) - GN)); rr = rN / 2.0 ** 64; res = dict(kill=False, r=rr, G=GN / 2.0 ** 96); A = o.matA(s); Aa = np.abs(A); m1 = o.v[M1].real; N = np.zeros((8, 8))
    PVm = pivots(A) if mode == 2 else PV[s]
    for l, u in enumerate(PVm): N[u] = Aa[CEN, l] / Aa[CEN, l, u]; N[u, u] = 0
    N[1, 0] = N[6, 7] = rr / m1[CEN]; e1 = o.bt[M1][4]; sl = tuple(-x for x in e1); f, wc = o.flat(Aa, N, [(1, 0, sl), (6, 7, sl)]) if cw == 5 else colweights(o, A, rr, mode, PVm); mu = np.array([monom(o.xs, f[j]) * wc[j] for j in range(8)]); As = A * mu.T[:, None, :]
    ac = np.einsum('nlj,lj->nl', As.conj(), As[CEN]) / np.einsum('nlj,nlj->nl', As.conj(), As).real / np.sqrt((np.abs(As[CEN]) ** 2).sum(axis=1))[None, :]
    if mode == 2: ac = np.stack([1 / As[:, l, u] for l, u in enumerate(PVm)], axis=1)

    exs = [e[2] for e in o.env] + [ONE] * 6 + [tuple(x) for x in f]; T = SIDES[s][2]
    for t in PRG[s]: te = [tuple(sum(exs[i][k] for i in l) for k in range(3)) for _, l in t]; exs.append(tuple(min(e[k] for e in te) for k in range(3)))
    gs = []
    for l in range(6):
        es = [exs[k] for ll, j, k in T if ll == l]; fx = np.linalg.lstsq(np.c_[np.ones(len(NODE)), np.log(o.xs)], np.log(np.abs(ac[:, l]) + 1e-300), rcond=None)[0]; p = packp(ac[:, l], tuple(-min(e[k] for e in es) if o.lz[k] or mode == 1 else (int(round(fx[1 + k])) if cw == 5 else rowpow(o, k, fx[1 + k], es)) for k in range(3)), o.xs)
        if p is None: return dict(res, why='row factor')
        gs.append(p)
    for j in range(8): gs.append((max(1, int(wc[j] * 2.0 ** 64)), 0, tuple(f[j]), ONEP, 0))
    q = o.run(o.env + [o.ent(*p, 0) for p in gs], o.val + [complex(p[0], p[1]) / 2.0 ** 64 * o.mono(p[2]) * complex(upoly(p[3])[0], upoly(p[4])[0] if p[4] else 0) for p in gs], PRG[s])
    if q is None: return dict(res, why='side steps')
    env, val, st, mx = q; Bc = np.zeros((6, 8), complex)
    for l, j, k in T: Bc[l, j] = val[k]
    try: Di = pivinv(Bc, PVm) if mode == 2 else np.linalg.inv(Bc[:, PIV])
    except np.linalg.LinAlgError: return dict(res, why='singular')
    SC = scale_of(Di)
    Dm = [[(int(round(z.real * 2 ** SC)), int(round(z.imag * 2 ** SC))) for z in row] for row in Di]; ops = []
    for i in range(6):
        for j in range(8): ops.append(([((1 << SC, 0), [])] if PIV[i] == j else []) + [((-Dm[i][l][0], -Dm[i][l][1]), [k]) for l, jj, k in T if jj == j])
    Fs, mxE = o.shifts([e[2] for e in env], ops); tb = o.tabs(mxE); KE = (1 << 64 + SC, 0); En = [o.op(env, t, KE, F, tb) for t, F in zip(ops, Fs)]
    if None in En: return dict(res, why='E steps')
    bF = [o.bnd(e, False) for e in En] + [o.bnd(env[i]) for i in PICK]
    if any(b[3] == 0 for b in bF[48:]): return dict(res, why='column bounds')
    N = np.zeros((8, 8))
    for i in range(6):
        for j in range(8):
            v = o.dm(bF, 1, [8 * i + j], [], 1 << 64)
            if v is None: return dict(res, why='powers')
            N[PIV[i], j] = v / 2.0 ** (128 + SC)
    m = [o.dm(bF, rN, [49], [48, 50], 1 << 64), o.dm(bF, rN, [56], [48, 55], 1 << 64)]
    if None in m: return dict(res, why='powers')
    N[1, 0], N[6, 7] = m[0] / 2.0 ** 192, m[1] / 2.0 ** 192; rho = float(max(abs(np.linalg.eigvals(N)))); res['num'] = rho
    if rho >= .995: return dict(res, why='number %.2f' % rho)
    w = np.linalg.solve(np.eye(8) - N * min(1.0005, .5 + .5 / rho), np.ones(8))
    if not (w > 0).all(): return dict(res, why='weights')
    ws = [int(x / w.max() * 2.0 ** 60) + 1 for x in w]

    for i in range(6):
        if sum(o.dm(bF, 1, [8 * i + j], [], ws[j]) for j in range(8)) >= ws[PIV[i]] << 64 + SC: return dict(res, why='exact row')
    if o.dm(bF, rN, [49], [48, 50], ws[0]) >= ws[1] << 128 or o.dm(bF, rN, [56], [48, 55], ws[7]) >= ws[6] << 128: return dict(res, why='exact modulus row')
    return dict(res, kill=True, why='', dat=dict(kind='hm', r=r, A=A_, S=S, GN=GN, rN=rN, gs=gs, mx=mx, st=st, dm=Dm, mxE=mxE, stE=[(KE, F) for F in Fs], bF=bF, ws=ws))


def hmod9(o, s, mode=0):
    best = None
    for cw in ((7, 5) if mode == 2 else (5, 7)):
        try: q = hmod9_(o, s, mode, cw)
        except (OverflowError, FloatingPointError, ZeroDivisionError, ValueError) as e: q = dict(kill=False, why=repr(e)[:40])
        if q['kill']: return q
        n = q['num'] if 'num' in q else 50.
        if best is None or n < best[0]: best = (n, q)
        if q.get('why', '').startswith(('ratio', 'forcing', 'G')): break
    return best[1]


_ld = V8.lean_dat
def lean_dat(o, cert, name='hdat'): return re.sub(r'NKDSharp3\.(HStart|HRen|HTri|HKill5|HQV6|H023V5|HSwap)\b', r'COPSG.\1', _ld(o, cert, name))


H1.Kill.hmod = hmod9; solve = V8.solve; work = V3.work

if __name__ == '__main__':
    A = sys.argv; from multiprocessing import get_context; L = open(A[2]).read().splitlines(); dp = int(A[5]) if len(A) > 5 else 0; s = [0, 0, 0, 0]
    with get_context('fork').Pool(int(A[4])) as p, open(A[3], 'w') as f:
        for tg, nd, n, op, w, sec in p.imap_unordered(work, [(l, dp) for l in L]): print(tg, nd, 'pieces %d' % n, 'open %d' % op, '%.0f s' % sec, ' | '.join(x if isinstance(x, str) else 'X %s W %s' % x for x in w), sep='\t', file=f, flush=True); s[0] += 1; s[1] += n; s[2] += op == 0; s[3] += n == 1 and op == 0
    print(A[2].split('/')[-1], 'tubes %d, pieces %d, closed completely %d, of these whole %d' % tuple(s))
