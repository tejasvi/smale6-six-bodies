import sys, os, json, types, itertools
sys.dont_write_bytecode = True; HERE = os.path.dirname(os.path.abspath(__file__))
import numpy as np, ck_hcore_v1 as HC
K = types.ModuleType('k'); K.__file__ = HERE + '/kill_point_v2.py'; exec(compile(open(K.__file__).read(), 'k', 'exec'), K.__dict__)
M6 = [(a, b, g - a - b) for g in range(7) for a in range(g + 1) for b in range(g - a + 1)]; PA = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]; F = 2.0 ** 64; HRMIN = float(os.environ.get('HRMIN', '0.03')); BMIN = float(os.environ.get('BMIN', '0.0'))
TS = np.array(list(itertools.product(np.linspace(-1, 1, 9), repeat=3))); MO = np.stack([TS[:, 0] ** m[0] * TS[:, 1] ** m[1] * TS[:, 2] ** m[2] for m in M6], 1)
def dec(n):
    o = []
    for m in M6: w = 96 if sum(m) <= 1 else 80; f = n & ((1 << w) - 1); n >>= w; v = (f >> 1) / F; o.append(-v if f & 1 else v)
    return np.array(o)
def values(c):

    G = np.array(c['G']).reshape(3, 3); E = np.array(c['E']).reshape(10, 3); rc = np.array([int(x) / F for x in c['rhoC']]); uc = np.array([int(a) / F + 1j * (int(b) / F) for a, b in zip(c['ucR'], c['ucI'])]); xa = np.array([int(x) / F for x in c['xA']]); xb = np.array([int(x) / F for x in c['xB']]); cen = np.array([dec(int(x)) for x in c['uPolys']])
    X = xa + xb * TS; rho = rc * np.prod(X[:, None, :] ** G[None], 2); V = MO @ cen.T; u = uc * np.prod(X[:, None, :] ** E[None], 2) * (V[:, 0::2] + 1j * V[:, 1::2]); b = []
    for r, w in zip(rho, u): T, h, s, e = K.kills(r, w); b.append(max(T, min(h), min(s)))
    R = u[:, 4:]; g = np.stack([1 + u[:, p] * u[:, q] for p, q in PA], 1); an = HC.analyse(R, R * g, np.concatenate([np.ones((len(rho), 1)), rho], 1)); hr = np.maximum(np.asarray(an['hr'], float), np.asarray(an['cos'], float)).reshape(len(rho), -1).min(1); return np.array(b), hr, rho
def sep(c, extraA=None):
    b, hr, rho = values(c); A = b <= BMIN; B = ~(hr > HRMIN); r = dict(n=len(b), nA=int(A.sum()), nB=int(B.sum()), bmin=float(b.min()), hrmin=float(np.nanmin(hr)), axis=None)
    if extraA is not None and not A.any(): A = np.zeros(len(b), bool); A[int(np.argmin(((TS - np.array(extraA)) ** 2).sum(1)))] = True
    if A.any() and B.any():
        s = []
        for t in range(3):
            lo, hi = TS[:, t] <= 0, TS[:, t] >= 0; both = sum(int((A & h).any() and (B & h).any()) for h in (lo, hi)); mix = sum(min((A & h).sum() / A.sum(), (B & h).sum() / B.sum()) for h in (lo, hi)); s.append((both, round(float(mix), 6), -abs(TS[A, t].mean() - TS[B, t].mean())))
        r['axis'] = s.index(min(s)); r['score'] = s
    return r
if __name__ == '__main__':
    for i, l in enumerate(open(sys.argv[1])):
        if l.strip(): r = sep(json.loads(l)); print(i, {k: (round(v, 4) if isinstance(v, float) else v) for k, v in r.items()})
