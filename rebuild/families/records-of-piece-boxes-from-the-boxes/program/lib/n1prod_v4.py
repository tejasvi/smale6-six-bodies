import json
import gzip
import hashlib
import os
import sys
import time
from fractions import Fraction as Fr
import numpy as np
ARGV = list(sys.argv)
sys.argv = ['core_census_v3', 'PM', '1/64', '1', '-1/8', '/dev/null', '3000']
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import core_census_v3 as CC
sys.argv = ARGV
import mpmath as mp
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import gk_aa_v1 as GA
import gk_tm2_v1 as TM
SC = GA.SC
BOXLIST, PART, NPARTS, OUTD = (ARGV[1], int(ARGV[2]), int(ARGV[3]), ARGV[4])
ROWSF = __import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), '..', '..', 'data', 'not_used.json')
RQF = __import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), '..', '..', 'data', 'rows.json')
CEF = __import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), '..', '..', 'data', 'kills.json')
CEQF = __import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), '..', '..', 'data', 'kills_wide.json')
ROWNAMES = {'L': ['A', 'B', 'G', 'R12', 'R13', 'R23', 'K'], 'X': ['A', 'B', 'G', 'R12', 'R13', 'R23', 'K'], 'B': ['A', 'B', 'G', 'R12', 'R13', 'R23', 'K', 'Rb']}
KILLS = ['T2p', 'T2m', 'T3rep', 'T3rem', 'T3ab', 'S']
KNAMES = {'L': KILLS + ['K10'], 'X': KILLS + ['K10'], 'B': list(KILLS)}
KBASE = {'L': 0, 'X': 0, 'B': 6}
HALF = ('cst', SC // 2, 0)

def tup(e):
    op = e[0]
    if op == 'cst':
        return ('cst', int(e[1]), int(e[2]))
    if op == 'var':
        return ('var', int(e[1]))
    if op == 'atom':
        return ('atom', e[1])
    if op in ('add', 'sub', 'mul'):
        return (op, tup(e[1]), tup(e[2]))
    if op in ('neg', 'conj'):
        return (op, tup(e[1]))
    raise ValueError(op)

def sigma_tau():
    tau = ('var', 0)
    S3 = ('mul', ('mul', tau, tau), tau)
    HB = ('mul', ('var', 1), S3)
    M2B = ('mul', HALF, ('mul', ('sub', ONE, S3), ('add', ONE, HB)))
    TB = ('sub', ONE, ('mul', S3, ('var', 2)))
    return (tau, S3, HB, M2B, TB)

def subst(e, sig):
    op = e[0]
    if op == 'cst':
        return e
    if op == 'var':
        return sig(e[1])
    if op == 'atom':
        raise ValueError('atom left')
    if op in ('add', 'sub', 'mul'):
        return (op, subst(e[1], sig), subst(e[2], sig))
    if op in ('neg', 'conj'):
        return (op, subst(e[1], sig))
    raise ValueError(op)

def atoms_rq(e, ch):
    op = e[0]
    if op == 'atom':
        return ('var', {'p': 11 if ch == 'B' else 0, 'M2': 1, 'T': 10}[e[1]])
    if op in ('cst', 'var'):
        return e
    if op in ('add', 'sub', 'mul'):
        return (op, atoms_rq(e[1], ch), atoms_rq(e[2], ch))
    return (op, atoms_rq(e[1], ch))

def chart_trees(ch, rq, ce, ceq):
    tau, S3, HB, M2B, TB = sigma_tau()
    nunk = len(ROWNAMES[ch]) if ch != 'B' else 8

    def sig_row(i):
        if i == 0:
            return S3
        if i == 1:
            return M2B
        if i == 10:
            return TB
        if i == 11:
            return tau
        if i == 12:
            return HB
        if 2 <= i < 2 + nunk:
            return ('var', i + 1)
        return ('cst', 0, 0)

    def sig_kill(i):
        if i == 0:
            return tau if ch == 'B' else S3
        if i == 1:
            return M2B
        if 2 <= i < 2 + nunk:
            return ('var', i + 1)
        raise ValueError('kill var %d' % i)
    F = [subst(atoms_rq(tup(rq['trees']['RQ_%s_PM_%s' % (ch, r)]), ch), sig_row) for r in ROWNAMES[ch]]
    KT = {k: subst(tup(ce['trees']['%s_%s' % (ch, k)]), sig_kill) for k in KILLS + ['M5n', 'M5d', 'num', 'L0n', 'L0d']}
    if ch in ('L', 'X'):
        K10 = ('cst', 10 * SC, 0)
        KT['K10'] = subst(tup(ceq['trees']['%s_kKgt' % ch]), lambda i: K10 if i == 9 else sig_kill(i))
    return (F, nunk, KT)

def ce_float(e, env):
    op = e[0]
    if op == 'cst':
        return complex(e[1], e[2]) / SC
    if op == 'var':
        return env[e[1]]
    if op == 'add':
        return ce_float(e[1], env) + ce_float(e[2], env)
    if op == 'sub':
        return ce_float(e[1], env) - ce_float(e[2], env)
    if op == 'mul':
        return ce_float(e[1], env) * ce_float(e[2], env)
    if op == 'neg':
        return -ce_float(e[1], env)
    if op == 'conj':
        return ce_float(e[1], env).conjugate()
    raise ValueError(op)

def posT(D, e):
    k, n = (D['k'], D['n'])
    N = k + n
    X = TM.Ctx(k, D['h'])
    P = X.P

    def par(t):
        lin = [SC if s == t else 0 for s in range(k)]
        return ((D['pc'][t], lin, {p: 0 for p in P}, 0), TM.tconst(0, k))

    def unk(j):
        return ((D['cR'][j], list(D['V'][j][:k]), {p: 0 for p in P}, D['rR'][j]), (D['cI'][j], list(D['V'][n + j][:k]), {p: 0 for p in P}, D['rI'][j]))

    def envX(t):
        if t < k:
            return par(t)
        if t < N:
            return unk(t - k)
        return (TM.tconst(0, k), TM.tconst(0, k))
    T = TM.real_value(e, D, X) or TM.ceval(e, envX, X, {})[0]
    dev = TM.linmag(T, X.h) + TM.quadmag(T, X.h) + T[3]
    return (dev < T[0], (T[0] - dev) / max(abs(T[0]), 1))

def pick_kill(D, KT, w, pc, names):
    env = [complex(v) for v in pc] + [complex(v) for v in w]
    tried, best = ([], None)
    for kid in names:
        try:
            v = ce_float(KT[kid], env).real
        except (ZeroDivisionError, OverflowError):
            v = float('nan')
        if not v > 0:
            tried.append((kid, float('%.4g' % v) if v == v else None, None))
            continue
        ok, mg = posT(D, KT[kid])
        tried.append((kid, float('%.4g' % v), round(float(mg), 6)))
        if ok and (best is None or mg > best[1]):
            best = (kid, float(mg))
    if best is None:
        return (None, None, tried)
    return (best[0], best[1], tried)
K = 3
ONE = ('cst', SC, 0)
TQ = 1 << 12
TB_EDGE = Fr(1661, 4096)
assert TB_EDGE ** 3 >= Fr(1, 15) > (TB_EDGE - Fr(1, 4096)) ** 3

def cmul(a, b):
    return ('mul', a, b)

def build_F_tau(entry):
    n = len(entry['unk'])
    tau, A, Tau = (('var', 0), ('var', 1), ('var', 2))
    T3 = cmul(cmul(tau, tau), tau)
    H = cmul(A, T3)
    T = ('sub', ONE, cmul(T3, Tau))
    isB = entry['chart'] == 'B'
    F = []
    for row in list(entry['pre']) + list(entry['fib']):
        acc = None
        for t in row:
            ex = t[:n]
            i, j, k = (t[n], t[n + 1], t[n + 2])
            assert k % 2 == 0
            term = ('cst', int(t[n + 3]) * SC, int(t[n + 4]) * SC)
            fac = []
            for q in range(n):
                fac += [('var', K + q)] * ex[q]
            if isB:
                fac += [tau] * i
            else:
                assert i % 2 == 0
                fac += [tau] * (3 * i // 2)
            fac += [H] * j + [T] * (k // 2)
            for f in fac:
                term = cmul(term, f)
            acc = term if acc is None else ('add', acc, term)
        F.append(acc)
    return (F, n)

def ce_ad(e, env, N, memo):
    key = id(e)
    if key in memo:
        return memo[key]
    op = e[0]
    if op == 'cst':
        r = (complex(e[1], e[2]) / SC, None)
    elif op == 'var':
        g = [0j] * N
        g[e[1]] = 1.0 + 0j
        r = (env[e[1]], g)
    elif op in ('add', 'sub'):
        a, b = (ce_ad(e[1], env, N, memo), ce_ad(e[2], env, N, memo))
        sg = 1 if op == 'add' else -1
        g = None if a[1] is None and b[1] is None else [x + sg * y for x, y in zip(a[1] or [0j] * N, b[1] or [0j] * N)]
        r = (a[0] + sg * b[0], g)
    elif op == 'mul':
        a, b = (ce_ad(e[1], env, N, memo), ce_ad(e[2], env, N, memo))
        g = None if a[1] is None and b[1] is None else [x * b[0] + a[0] * y for x, y in zip(a[1] or [0j] * N, b[1] or [0j] * N)]
        r = (a[0] * b[0], g)
    elif op == 'neg':
        a = ce_ad(e[1], env, N, memo)
        r = (-a[0], [-x for x in a[1]] if a[1] is not None else None)
    else:
        raise ValueError(op)
    memo[key] = r
    return r

def jac(F, n, w, p):
    N = K + n
    env = list(p) + list(w)
    vals, Jw, Jp = ([], np.zeros((n, n), dtype=complex), np.zeros((n, K), dtype=complex))
    for i, f in enumerate(F):
        v, g = ce_ad(f, env, N, {})
        vals.append(v)
        g = g or [0j] * N
        for j in range(n):
            Jw[i, j] = g[K + j]
        for s in range(K):
            Jp[i, s] = g[s]
    return (np.array(vals), Jw, Jp)

def newton(F, n, w, p, it=60):
    w = np.array(w, dtype=complex)
    for _ in range(it):
        Fv, Jw, _ = jac(F, n, w, p)
        try:
            dw = np.linalg.solve(Jw, -Fv)
        except np.linalg.LinAlgError:
            return (w, False)
        w = w + dw
        if not np.all(np.isfinite(w)):
            return (w, False)
        if np.max(np.abs(dw)) < 1e-15 * max(1.0, np.max(np.abs(w))):
            return (w, True)
    return (w, False)

def realify(Mc):
    n = Mc.shape[0]
    R = np.zeros((2 * n, 2 * n))
    R[:n, :n] = Mc.real
    R[:n, n:] = -Mc.imag
    R[n:, :n] = Mc.imag
    R[n:, n:] = Mc.real
    return R

def make_record(F, n, w0, pc, hp):
    _, Jw, Jp = jac(F, n, w0, [float(v) for v in pc])
    Yc = np.linalg.inv(Jw)
    V = -Yc @ Jp
    Y1 = []
    for s in range(K):
        d = 1e-06
        dp = np.array([d if q == s else 0.0 for q in range(K)])
        pcf = np.array([float(v) for v in pc])
        wp, _ = newton(F, n, w0 + V @ dp, pcf + dp)
        wm, _ = newton(F, n, w0 - V @ dp, pcf - dp)
        _, Jpp, _ = jac(F, n, wp, pcf + dp)
        _, Jmm, _ = jac(F, n, wm, pcf - dp)
        Y1.append((np.linalg.inv(Jpp) - np.linalg.inv(Jmm)) / (2 * d))
    D = dict(k=K, n=n, pc=[int(v * SC) for v in pc], h=[-(-v * SC).__floor__() for v in hp], cR=[int(round(w0[j].real * SC)) for j in range(n)], cI=[int(round(w0[j].imag * SC)) for j in range(n)])
    assert all((Fr(x, SC) == v for x, v in zip(D['pc'], pc))), 'piece box centre not on the 2^-80 grid'
    Vr = [[0] * K for _ in range(2 * n)]
    for j in range(n):
        for s in range(K):
            Vr[j][s] = int(round(V[j, s].real * SC))
            Vr[n + j][s] = int(round(V[j, s].imag * SC))
    D['V'] = Vr
    Yr = realify(Yc)
    D['Y'] = [[int(round(Yr[a, b] * SC)) for b in range(2 * n)] for a in range(2 * n)]
    D['Y1'] = []
    for s in range(K):
        Y1r = realify(Y1[s])
        D['Y1'].append([[int(round(Y1r[a, b] * SC)) for b in range(2 * n)] for a in range(2 * n)])
    return (D, float(np.linalg.cond(Jw)))

def tune2(D, F, S, iters=30):
    n = D['n']
    m2 = 2 * n
    D['F'] = F
    D['rR'], D['rI'] = ([1] * n, [1] * n)
    YFm, Mm = TM.parts(D, S)
    r = [2 * YFm[a] + 1 for a in range(m2)]
    for _ in range(iters):
        D['rR'], D['rI'] = (r[:n], r[n:])
        YFm, Mm = TM.parts(D, S)
        T = [YFm[a] * SC + sum((Mm[a][b] * r[b] for b in range(m2))) for a in range(m2)]
        if all((T[a] < r[a] * SC for a in range(m2))):
            ok, worst = TM.kcheck(D, S)
            del D['F']
            return (ok, worst, r)
        contr = max((sum((Mm[a][b] for b in range(m2))) for a in range(m2))) / SC
        if contr >= 1.0:
            del D['F']
            return (False, contr, r)
        r = [max(r[a], 13 * T[a] // (10 * SC) + 1) for a in range(m2)]
    del D['F']
    return (False, None, r)

def subboxes(lo, hi, m):
    out = []
    for i in range(m):
        for j in range(m):
            for k in range(m):
                a = [lo[q] + (hi[q] - lo[q]) * (i, j, k)[q] / m for q in range(3)]
                b = [lo[q] + (hi[q] - lo[q]) * ((i, j, k)[q] + 1) / m for q in range(3)]
                out.append(([(x + y) / 2 for x, y in zip(a, b)], [(y - x) / 2 for x, y in zip(a, b)], a, b))
    return out

def cube_floor(q, den):
    a, b = (q.numerator, q.denominator)
    k = int(round(float(q) ** (1.0 / 3.0) * den)) if q > 0 else 0
    while k > 0 and k ** 3 * b > a * den ** 3:
        k -= 1
    while (k + 1) ** 3 * b <= a * den ** 3:
        k += 1
    return k

def cube_ceil(q, den):
    k = cube_floor(q, den)
    return k if k ** 3 * q.denominator == q.numerator * den ** 3 else k + 1

def tau_bounds(S0, S1):
    ta = Fr(cube_floor(Fr(S0) ** 2, TQ), TQ)
    tb = Fr(cube_ceil(Fr(S1) ** 2, TQ), TQ)
    assert ta ** 3 <= Fr(S0) ** 2 and tb ** 3 >= Fr(S1) ** 2
    assert (ta + Fr(1, TQ)) ** 3 > Fr(S0) ** 2 and (tb == 0 or (tb - Fr(1, TQ)) ** 3 < Fr(S1) ** 2)
    return (ta, tb)

def dump_atomic(obj, path):
    tmp = path + '.part'
    if path.endswith('.gz'):
        with gzip.open(tmp, 'wt', compresslevel=6) as fo:
            json.dump(obj, fo)
    else:
        with open(tmp, 'w') as fo:
            json.dump(obj, fo)
    os.replace(tmp, path)

def axis_scores(D, hp):
    ymax = max((abs(v) for row in D['Y'] for v in row)) or 1
    return [float(hp[s]) * max((abs(v) for row in D['Y1'][s] for v in row)) / ymax for s in range(K)]

def try_record(ctx, lo, hi):
    F, n, S, KT, names, kbase, wc, Vc, pcf, seed = ctx
    cpt = [(x + y) / 2 for x, y in zip(lo, hi)]
    hp = [(y - x) / 2 for x, y in zip(lo, hi)]
    cptf = [float(v) for v in cpt]
    s0 = seed if Vc is None else wc + Vc @ np.array([x - y for x, y in zip(cptf, pcf)])
    w, okN = newton(F, n, s0, cptf)
    if not okN and Vc is not None:
        w, okN = newton(F, n, seed, cptf)
    if not okN:
        return (None, dict(why='newton'), None)
    sd = float(np.max(np.abs(w - np.array(s0, dtype=complex))) / max(float(np.max(np.abs(w))), 1e-300))
    D, cond = make_record(F, n, w, cpt, hp)
    ok, worst, r = tune2(D, F, S)
    if not ok:
        return (None, dict(why='tube', worst=worst, cond=cond, seeddist=sd), axis_scores(D, hp))
    kid, kmg, tried = pick_kill(D, KT, w, cpt, names)
    if kid is None:
        return (None, dict(why='kill', tried=tried, cond=cond, seeddist=sd), axis_scores(D, hp))
    return (dict(sub=[str(v) for v in lo + hi], cond=cond, worst=worst, seeddist=sd, kill=kid, kill_c=kbase + names.index(kid), kill_margin=kmg, kill_tried=tried, D=D), None, None)

def cover(ctx, lo, hi, path, depth, out, fails, budget, maxdepth):
    rec, fail, sc = try_record(ctx, lo, hi)
    budget[0] -= 1
    if rec is not None:
        rec['path'] = path
        out.append(rec)
        return True
    fail.update(depth=depth, path=path)
    fails.append(fail)
    if depth >= maxdepth or budget[0] <= 0:
        return False
    ax = depth % K if sc is None else max(range(K), key=lambda q: sc[q])
    mid = (lo[ax] + hi[ax]) / 2
    hi1, lo2 = (list(hi), list(lo))
    hi1[ax], lo2[ax] = (mid, mid)
    return cover(ctx, list(lo), hi1, path + '%dL' % ax, depth + 1, out, fails, budget, maxdepth) and cover(ctx, lo2, list(hi), path + '%dR' % ax, depth + 1, out, fails, budget, maxdepth)

def census_n1(tau_c, A_c, Tau_c):
    eps = mp.mpf(tau_c.numerator) / tau_c.denominator
    eps = eps ** 3
    A = mp.mpf(A_c.numerator) / A_c.denominator
    Tau = mp.mpf(Tau_c.numerator) / Tau_c.denominator
    a = -2 * A / (1 + A * eps)
    tauC4 = (mp.cbrt(1 - eps * Tau) - 1) / eps
    b = CC.base_point('PM', eps, a, tauC4)
    D, rts = CC.uroots(b)
    r0 = rts[0]
    cl, info = CC.classes_at(b, r0['u2'], r0['u3'])
    return (float(eps), complex(r0['u2']), complex(r0['u3']), cl, info, float(abs(D) / b['m1']))

def main():
    t00 = time.time()
    os.makedirs(OUTD, exist_ok=True)
    rq = json.load(open(RQF))
    ce = json.load(open(CEF))
    ceq = json.load(open(CEQF))
    KX = {}
    CMP = os.environ.get('NPCC_CMP') == '1'
    CHARTS = os.environ.get('NPCC_CHARTS', 'L,X,B').split(',')
    MAXDEPTH = int(os.environ.get('NPCC_MAXDEPTH', '10'))
    BUDGET = int(os.environ.get('NPCC_BUDGET', '800'))
    if CMP:
        dv = json.load(open(ROWSF))
        FV = {ch: build_F_tau(dv['entries']['%s|PM|-1' % ch]) for ch in ('L', 'X', 'B')}
    FX, SX, HX = ({}, {}, {})
    for ch in ('L', 'X', 'B'):
        F, n, KT = chart_trees(ch, rq, ce, ceq)
        KX[ch] = KT
        tp = os.path.join(OUTD, 'trees_%s.json' % ch)
        if not os.path.exists(tp):
            tmp = tp + '.tmp%d' % PART
            with open(tmp, 'w') as fo:
                json.dump(dict(rows=F, kills=KT), fo)
            os.replace(tmp, tp)
        FX[ch] = (F, n)
        SX[ch] = [[GA.slope3(F[i], K + j, K + n) for j in range(n)] for i in range(n)]
        HX[ch] = hashlib.sha256(json.dumps(F).encode()).hexdigest()[:16]
    boxes = []
    for ln in open(BOXLIST):
        f = ln.split()
        if len(f) >= 7 and (not f[0].startswith('#')):
            sc_, rs_ = (Fr(f[1]), Fr(f[2]))
            dy = lambda v, up: Fr(-(-Fr(v) * 2 ** 24).__floor__() if up else (Fr(v) * 2 ** 24).__floor__(), 2 ** 24)
            boxes.append((f[0], [sc_ - rs_, sc_ + rs_, dy(f[3], False), dy(f[4], True), dy(f[5], False), dy(f[6], True)]))
    mine = [b for i, b in enumerate(boxes) if i % NPARTS == PART]
    fi = open(os.path.join(OUTD, 'index_%d.tsv' % PART), 'a')
    for bid, (S0, S1, A0, A1, T0, T1) in mine:
        outp = os.path.join(OUTD, 'box_%s.json.gz' % bid.replace(':', '__'))
        if os.path.exists(outp):
            continue
        t0 = time.time()
        ta, tb = tau_bounds(S0, S1)
        clip = tb > TB_EDGE
        tb = min(tb, TB_EDGE)
        if ta >= tb:
            continue
        lo, hi = ([ta, A0, T0], [tb, A1, T1])
        pc = [(x + y) / 2 for x, y in zip(lo, hi)]
        eps, u2, u3, cl, info, admc = census_n1(*pc)
        rec = dict(id=bid, slab=[str(S0), str(S1)], piece=[str(v) for v in (ta, tb, A0, A1, T0, T1)], trees=HX, admc=admc, clip=clip, classes=[])
        if cl is None:
            rec['err'] = 'census %s' % info
            dump_atomic(rec, outp)
            fi.write('%s\tCENSUSFAIL\t%.0f\n' % (bid, time.time() - t0))
            fi.flush()
            continue
        fam = {'L': 0, 'X': 0, 'B': 0, 'PDL': 0}
        tau = eps ** (1 / 3)
        for ci, c in enumerate(cl):
            z = [complex(v) for v in c['z']]
            ax, ac = (abs(z[0]), abs(z[4]))
            if ax * eps > 10:
                ch = 'PDL'
            elif ax > 5 * eps ** (-0.5):
                ch = 'X'
            elif ac > eps ** (2 / 3):
                ch = 'B'
            else:
                ch = 'L'
            fam[ch] += 1
            row = dict(ci=ci, chart=ch, records=[])
            if ch == 'PDL':
                row.update(z=[[v.real, v.imag] for v in z], u=[[u2.real, u2.imag], [u3.real, u3.imag]], pc=[str(v) for v in pc])
                rec['classes'].append(row)
                continue
            u2t, u3t = (u2 / eps, u3 / eps)
            if ch == 'X':
                seed = [u2t, u3t, eps * z[0], eps * z[1], z[2] / eps, z[3] / eps, eps * z[4]]
            elif ch == 'B':
                xt, yt = (z[0] / eps, z[1] / eps)
                seed = [u2t, u3t, xt, yt, z[2] / eps, z[3] / eps, z[4] / tau, (u2t ** 2 * yt ** 2 - u3t ** 2 * xt ** 2) / tau ** 4]
            else:
                seed = [u2t, u3t] + [v / eps for v in z]
            F, n = FX[ch]
            S = SX[ch]
            if CMP:
                pcf = [float(v) for v in pc]
                wq, okq = newton(F, n, seed, pcf)
                wv, okv = newton(FV[ch][0], n, seed, pcf)
                sc0 = max((abs(complex(v)) for v in seed))
                row['cmp'] = dict(okq=bool(okq), okv=bool(okv), drift=float(np.max(np.abs(wq - wv)) / max(np.max(np.abs(wv)), 1e-300)), seeddrift=float(np.max(np.abs(wq - np.array(seed, dtype=complex))) / max(sc0, 1e-300)))
            if ch not in CHARTS:
                row.update(skipped=True)
                rec['classes'].append(row)
                continue
            pcf = [float(v) for v in pc]
            wc, okc = newton(F, n, seed, pcf)
            Vc = None
            if okc:
                _, Jw, Jp = jac(F, n, wc, pcf)
                try:
                    Vc = -np.linalg.solve(Jw, Jp)
                except np.linalg.LinAlgError:
                    Vc = None
            ctx = (F, n, S, KX[ch], KNAMES[ch], KBASE[ch], wc, Vc, pcf, seed)
            recs, fails, budget = ([], [], [BUDGET])
            ok = cover(ctx, list(lo), list(hi), '', 0, recs, fails, budget, MAXDEPTH)
            row.update(ok=ok, split='adaptive', records=recs if ok else [], nrec=len(recs), attempts=BUDGET - budget[0], maxdepth=max((len(q['path']) // 2 for q in recs), default=0))
            if fails:
                why = {}
                for q in fails:
                    why[q['why']] = why.get(q['why'], 0) + 1
                row['fails_n'] = why
                row['fails'] = fails[:4] + ([fails[-1]] if len(fails) > 4 else [])
            rec['classes'].append(row)
        rec['families'] = fam
        rec['sec'] = round(time.time() - t0, 1)
        nok = sum((1 for c in rec['classes'] if c.get('ok')))
        nreq = sum((1 for c in rec['classes'] if c['chart'] != 'PDL' and (not c.get('skipped'))))
        dump_atomic(rec, outp)
        nrec = sum((c.get('nrec', 0) for c in rec['classes']))
        fi.write('%s\t%s\tok %d / %d\trecords %d\t%.0f\n' % (bid, ','.join(('%s:%d' % kv for kv in sorted(fam.items()))), nok, nreq, nrec, time.time() - t0))
        fi.flush()
    fi.close()
    print('PART %d / %d done: %d boxes, %.0f s' % (PART, NPARTS, len(mine), time.time() - t00), flush=True)
if __name__ == '__main__':
    main()
