import glob, json, sys
AV = list(sys.argv); A = '@ROOT@/'; sys.path.insert(0, A + 'p17/szb/tw'); sys.argv = ['x']
import eb_twin_v2 as EB
sys.argv = AV
import mpmath as mp
mp.mp.dps = 60; X5 = EB.G.X5; PR, OUT = X5.rows('factored'); NM = {v: k for k, v in EB.NM.items()}


def chart(v):
    r = []
    for t in PR:
        k = t[0]
        if k == 'v': r.append(v[t[1]])
        elif k == 'c': r.append(mp.mpc(t[1], t[2]))
        elif k == 'p': r.append(r[t[1]] ** t[2])
        elif k == 'k': r.append(r[t[1]] * mp.mpc(t[2], t[3]))
        elif k == 'a': r.append(r[t[1]] + r[t[2]])
        elif k == 's': r.append(r[t[1]] - r[t[2]])
        elif k == 'm': r.append(r[t[1]] * r[t[2]])
        elif k == 'n': r.append(-r[t[1]])
        else: raise SystemExit(t)
    return [r[i] for i in OUT]


def newton(par, z):
    for it in range(12):
        F = chart(par + z); J = mp.matrix(6, 6)
        for j in range(6):
            h = mp.mpf(10) ** -25 * (1 + abs(z[j])); w = list(z); w[j] += h; G = chart(par + w)
            for i in range(6): J[i, j] = (G[i] - F[i]) / h
        d = mp.lu_solve(J, -mp.matrix(F)); z = [a + d[i] for i, a in enumerate(z)]
        if max(abs(d[i]) / abs(z[i]) for i in range(6)) < mp.mpf(10) ** -45: break
    return z, max(abs(x) for x in chart(par + z))


def center(rec):
    par = [mp.mpc(int(a)) / 2 ** 64 for a in rec['box']['pc']]; z = [mp.mpc(int(a), int(b)) / 2 ** 64 for a, b in rec['seed']['x0']]; return par, z


def run(v, sg, steps, err=None):
    R = dict(enumerate(v)); E = {i: (abs(x) if err is None else err[i]) for i, x in R.items()}; P = 2.0 ** 0

    def ev(t):
        k = t[0]
        if k == 'var': return R[t[1]], E[t[1]]
        if k == 'cst': return mp.mpc(*[mp.mpf(int(c)) / EB.SC for c in t[1:]]), mp.mpf(0)
        if k == 'neg': a, e = ev(t[1]); return -a, e
        (a, e), (b, f) = ev(t[1]), ev(t[2])
        return (a + b, e + f) if k == 'add' else (a - b, e + f) if k == 'sub' else (a * b, abs(a) * f + abs(b) * e)
    for s in steps:
        if s['kind'] == 'rcp': x = R[s['x']]; R[s['slot']] = 1 / x; E[s['slot']] = E[s['x']] / abs(x) ** 2
        else: R[s['slot']], E[s['slot']] = ev(s['x'])
    return R, E


if __name__ == '__main__':
    RECS = dict(ha1='hall/RECS.jsonl', ha2='hal2/RECS.jsonl', ha3='hal3/RECS.jsonl'); D = []
    for f in AV[1:]: D += [json.loads(l) for l in open(f)]
    want = {(d['run'], d['id']) for d in D}; Q = {}
    for r in {d['run'] for d in D}:
        for fn in ([A + 'p31/creg/phi/c11/' + RECS[r]] if r in RECS else sorted(glob.glob(A + 'p31/creg/phi/c11/hu1/RECS_*.jsonl'))):
            for l in open(fn):
                q = json.loads(l)
                if (r, q['id']) in want: Q[(r, q['id'])] = q
    for d in D:
        rec = Q[(d['run'], d['id'])]; par, z = center(rec); z, res = newton(par, z); R, E = run(par + z, 1 if d['lift'] == 'A' else -1, EB.PG[1 if d['lift'] == 'A' else -1]); am = {k: float(E[k] / abs(R[k])) if R[k] != 0 else 0. for k in R}; g = lambda n: R[EB.NM[n]]
        x, y, zz, d2, d3, Lam, y2, y3, i2, i3, A_, B_ = [g(n) for n in ('x', 'y', 'z', 'd2', 'd3f', 'Lam', 'y2', 'y3', 'i2', 'i3', 'A', 'B')]; det = g('det')
        t1 = Lam * (d3 * (x + A_ * i2 * (1 + x + y)) + A_ * i2 * y - zz) / (det * y2); t2 = Lam * (d2 * (y + B_ * i3 * (1 + x + y)) + B_ * i3 * x - zz) / (det * y3)
        print(d['run'], d['id'][9:44], d['lift'], 'res %.0e' % res, 'com %.0e' % abs(1 + A_ * i2 + B_ * i3), 'id2-1 %.1e id3-1 %.1e' % (abs(t1 - 1), abs(t2 - 1)), 'e %.3g f %.3g' % (abs(g('e')), abs(g('f'))), {n: '%.2g' % am[EB.NM[n]] for n in ('a3', 'i3', 'E3', 'f12', 'f13', 'f23', 'L1', 'n', 'm', 'Dn', 'nu', 'Lam', 'N', 'eta', 'det', 'T1', 'VL', 'Fs', 'gp', 'gag', 'Q9', 'Om', 'U', 'Kx', 'Zs', 'Zc', 'a0', 'a1', 'a2p', 'a2m', 'b1', 'b2', 'b3')}, flush=True)
