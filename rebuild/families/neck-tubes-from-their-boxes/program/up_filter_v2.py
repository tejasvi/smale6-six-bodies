"""up_filter_v2.py: quick floating point test of the exclusion routes of family E at 27 points of a box (the zero followed by the Newton kernel): which routes can hold at all.  It only decides the ORDER and which
exact tests are worth running; the exact test decides.
values(K, ch, p0, H, x) -> list of zeros at the points or None;   order(ch list, ..) -> list of (chart index, variant) worth an exact test"""
import cmath, itertools, math
import numpy as np


def ev(prog, fins, pins):
    r = []
    for nd in prog:
        t = nd[0]; n = len(r)
        r.append(fins[nd[1]] if t == 'fv' else pins[nd[1]] if t == 'pv' else complex(nd[1], nd[2]) / 2.0 ** 96 if t == 'cst' else r[n - nd[1]] + r[n - nd[2]] if t == 'add' else r[n - nd[1]] - r[n - nd[2]] if t == 'sub' else r[n - nd[1]] * r[n - nd[2]] if t == 'mul'
                 else -r[n - nd[1]] if t == 'neg' else r[n - nd[2]] * nd[1] if t == 'smul' else 1 / r[n - nd[1]] if t == 'rcp' else r[n - nd[1]])
    return r


def follow(K, p0, x0, p1):
    """the zero at p1 that continues the zero x0 at p0: predictor steps (linear extrapolation, first step tiny so that it gives the tangent), a step counts only when Newton moves the prediction by less than a fifth of the step
   .  Returns (zero, residual) or (None, inf)"""
    p0, d = np.array(p0, float), np.array(p1, float) - np.array(p0, float); x0 = np.asarray(x0); s, ds, prev, x = 0.0, 1 / 256.0, None, x0
    for _ in range(400):
        if s >= 1: return x, 0.0
        t = min(1.0, s + ds); g = x if prev is None else x + (x - prev[1]) * (t - s) / (s - prev[0]); z, rr = K.zero(p0 + t * d, g); mv = np.max(np.abs(z - x) / np.maximum(1e-3, np.abs(x))) if rr < 1e-9 else 9.0; er = np.max(np.abs(z - g) / np.maximum(1e-3, np.abs(x))) if rr < 1e-9 else 9.0
        if rr < 1e-9 and (er <= .2 * mv + 1e-6 if prev is not None else mv < .02): prev, x, s, ds = (s, x), z, t, min(2 * ds, .25)
        else: ds /= 4
        if ds < 1e-7: break
    return None, float('inf')


def zeros(K, p0, H, x):
    p0, H = np.array(p0, float), np.array(H, float); done = {(0, 0, 0): x}
    for s in sorted(itertools.product((-1, 0, 1), repeat=3), key=lambda s: sum(map(abs, s))):
        if s in done: continue
        k = next(i for i in (2, 1, 0) if s[i]); q = list(s); q[k] = 0; z = done[tuple(q)]
        for f in (.25, .5, .75, 1.0):
            z, rr = K.zero(p0 + H * (np.array(q) + f * (np.array(s) - np.array(q))), z)
            if not rr < 1e-8: return None
        done[s] = z
    return done


TH = np.deg2rad(np.arange(-89.0, 89.5, 1.0))


def score(e, V, S):
    """score of the exclusion e (0 or less: cannot hold) on the points S (subset of the 27); V = values of its outputs per point; the sharp conditions with the sup norm instead of the sum of the coefficients"""
    if any(V[s] is None for s in S): return -9.0
    c = tuple(sum(s[i] for s in S) / len(S) for i in range(3)); v0 = V[tuple(int(round(x)) for x in c)] if all(abs(x - round(x)) < 1e-9 for x in c) else None; best = -9.0; md = lambda k: sum(V[s][k] for s in S) / len(S) if v0 is None else v0[k]
    for rn, idx, nz, sp in e['routes']:
        if e['var'] == 'KN':          # normalised outputs K rcp(K): all values of K (outputs 0, 1) in one half plane
            m = .9
            for k in (0, 1): b = np.array([V[s][k] for s in S]); m = min(m, float((np.exp(-1j * np.deg2rad(np.arange(0.0, 360.0, 2.0)))[:, None] * b[None, :]).real.min(axis=1).max() / np.abs(b).max()))
            best = max(best, m if m > .02 else -1.0); continue
        m = min([1 - max(abs(V[s][k] - md(k)) for s in S) / max(abs(md(k)), 1e-300) for k in idx + nz])
        if sp is not None and sp[0] == 'reNegS': m = min(m, max(min(-V[s][i].real for s in S) / max(abs(V[s][i]) for s in S) for i in sp[1:]))
        elif sp is not None and sp[0] == 'imNe':
            q = [(V[s][sp[1]] * V[s][sp[2]].conjugate()).imag for s in S]; m = min(m, min(q) / max(q) if min(q) > 0 else max(q) / min(q) if max(q) < 0 else -1.0)
        elif sp is not None and sp[0] == 'KRC':
            E = np.exp(-1j * np.deg2rad(np.arange(0.0, 360.0, 1.0)))
            for oa, ob in (sp[1:3], sp[3:5]): A = np.array([V[s][oa] for s in S]); b = np.array([V[s][ob] for s in S]); m = min(m, float(np.minimum((-(E[:, None] * b[None, :]).real).min(axis=1) / np.abs(b).max(), (-(E[:, None] * A[None, :]).real).min(axis=1) / np.abs(A).max() + .02).max()))
        elif sp is not None:
            for i in sp[1:3]: b = np.array([-V[s][i] for s in S]); r = (np.exp(-1j * TH)[:, None] * b[None, :]).real; m = min(m, float((r.min(axis=1) / np.maximum(r.max(axis=1), 1e-300)).max()) if (r.min(axis=1) > 0).any() else -1.0)
        best = max(best, m)
    return best


def table(exs, K, p0, H, x):
    """values of the outputs of all exclusions at the 27 points or None when the zero is lost"""
    Z = zeros(K, p0, H, x)
    if Z is None: return None
    out = []
    for e in exs:
        V = {}
        for s, z in Z.items():
            try: r = ev(e['KP'], [complex(a) for a in z], [complex(a) for a in np.array(p0) + np.array(H) * np.array(s)]); V[s] = [r[k] for k in e['KO']]
            except (ZeroDivisionError, OverflowError): V[s] = None          # a reciprocal of 0 at a corner (K rcp(K) on d = 0): the route cannot hold there
        out.append(V)
    return out


def plan(exs, T, need=.03):
    """(list of (score, exclusion number) that can hold on the box, best axis for a cut: most halves that can hold, then the better worst half)"""
    A = list(T[0]); R = sorted(((score(e, V, A), i) for i, (e, V) in enumerate(zip(exs, T))), reverse=True); ax = []
    for k in range(3):
        h = [max(score(e, V, [s for s in A if s[k] in (0, side)]) for e, V in zip(exs, T)) for side in (-1, 1)]; ax.append((sum(x > need for x in h), round(max(min(h), -.9), 2), k == 2, k))
    return [r for r in R if r[0] > need], max(ax)[3]
