#!/usr/bin/env python3
"""values of the solutions at the corner and between"""
import glob, json, math, multiprocessing as mp, os, sys, time
import numpy as np
DATA = os.environ.get('NECK_DATA') or os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'data')

import gen_ln_lnp_v10oe as GN


def corner_set():
    """named corner solutions, names pinned to corner2_corner.json: the part of GN.main() before the box is used"""
    run = json.load(open(DATA + '/solutions_near_the_corner.json')); seeds, eb = GN.census_seeds(run, -1, 1.5, None); cs = []
    for sd in seeds:
        try: Z, cond, svmin, dQ, res, r0 = GN.polish_to_corner(sd, eb)
        except (RuntimeError, np.linalg.LinAlgError): continue
        ch = sd['chart']; Zcen = GN.census_polish(sd, eb)
        if GN.xc12(ch, Z).real > 0: Z = GN.flip(ch, Z); Zcen = GN.flip(ch, Zcen) if Zcen is not None else None
        cs.append(dict(i=sd['i'], chart=ch, Z=Z, Zcen=Zcen))
    ref = json.load(open(DATA + '/solutions_at_the_corner.json'))['classes']; R = [(n, r['chart'], np.array([complex(a, b) for a, b in r['Z']])) for n, r in ref.items()]; named = {}
    for c in cs:
        d = sorted((float(np.max(np.abs(c['Z'] - z)) / max(1., float(np.max(np.abs(z))))), n) for n, ch, z in R if ch == c['chart'] and len(z) == len(c['Z']))
        if d and d[0][0] < 1e-6: named.setdefault(d[0][1], c)
    return named, eb


NAMED, EB = {}, None
ROUTES = [(0., 0.), (.05, 0.), (-.05, 0.), (0., .03), (0., -.03), (.10, 0.), (-.10, 0.), ('census', 0.)]


def carry(nm, p, route):
    """zero nm at p = (e, s, v) along one route of the generator; None after a jump"""
    c = NAMED[nm]; ch = c['chart']; e0, _, v0 = EB; ec, sc, vc = p; dv, de = route; P = GN.checked_path
    try:
        if dv == 'census': return None if c['Zcen'] is None else P(ch, c['Zcen'], tuple(EB), p, nsub0=16, maxhalf=7)
        if ch == 'HR' and v0 * vc < 0 and ec < .36:
            Z = P(ch, c['Z'], (e0, 0., v0), (.42, 0., v0)); Z = P(ch, Z, (.42, 0., v0), (.42, 0., vc)); Z = P(ch, Z, (.42, 0., vc), (ec, 0., vc)); return P(ch, Z, (ec, 0., vc), p)
        ea, va = ec + de, vc + dv; Z = P(ch, c['Z'], (e0, 0., v0), (ea, 0., va)); Z = P(ch, Z, (ea, 0., va), (ea, sc, va))
        return P(ch, Z, (ea, sc, va), p) if dv or de else Z
    except (RuntimeError, np.linalg.LinAlgError, OverflowError, ZeroDivisionError, FloatingPointError): return None


def plain(ch, Z, p):
    e, s, v = p; g = GN.base_np(*p)['G']; u2 = e * Z[0]
    if ch == 'HR': return np.array([u2, Z[1] / g, Z[1] / g + Z[2], Z[3], Z[4], Z[5] / g])
    k = {'O': 1., 'Oa': u2 ** 2, 'S': e * s}[ch]; return np.array([u2] + [k * z for z in Z[2:7]])


SG = np.array([1, 1, 1, -1, -1, -1]); dist = lambda a, b: min(float(np.max(np.abs(a - q) / (np.abs(a) + 1e-300))) for q in (b, b * SG))


def job(a):
    p, rows = a; best = None; t0 = time.time()
    for ri, r in enumerate(ROUTES):
        V = {}
        for nm in NAMED:
            Z = carry(nm, p, r)
            if Z is not None: V[nm] = plain(NAMED[nm]['chart'], Z, p)
        n = sum(x[:2] != 'HR' for x in V)
        if best is None or n > best[0]: best = (n, ri, V)
        if n == 116: break
    n, ri, V = best; out = []; grp = sorted({x['zero'] for x in rows}); own = {}
    for r in ROUTES:
        own = {nm: carry(nm, p, r) for nm in grp}
        if all(z is not None for z in own.values()): break
    for x in rows:
        Z = own.get(x['zero']); val = plain(NAMED[x['zero']]['chart'], Z, p) if Z is not None else V.get(x['zero'])
        if val is None: out.append((x, ri, len(V), '-', '-', [], '-')); continue
        d = sorted((dist(val, w), nm) for nm, w in V.items()); same = d[0] if d and d[0][0] < 1e-6 else (None, '-'); oth = [y for y in d if y[1] != same[1]][:2]
        sm = '-'
        if Z is not None:
            try: J = GN.rows_of(NAMED[x['zero']]['chart']).jac(Z, GN.base_np(*p)); J = J[2:, 2:] if NAMED[x['zero']]['chart'] != 'HR' else J[1:, 1:]; J = J * np.abs(Z[-J.shape[1]:])[None, :]; J = J / np.max(np.abs(J), axis=1)[:, None]; sm = '%.1e' % np.linalg.svd(J, compute_uv=False)[-1]
            except Exception: pass
        out.append((x, ri, len(V), same[1], '%.0e' % same[0] if same[0] is not None else '-', oth, sm))
    return out, time.time() - t0


def box_of(spec):
    e1, e2, k, q1, q2, qk, vc, vh, vk = [int(t) for t in spec.split(',')]; s1, s2, sk = (q1, q2, -qk) if qk < 0 else (q1 ** 4, q2 ** 4, 4 * qk); return (e1, e2, k), (s1, s2, sk), (vc - vh, vc + vh, vk)


if __name__ == '__main__':
    B = {}
    for d in sys.argv[3:]:
        for fn, kind in (('open.tsv', 'tube'), ('nokill.tsv', 'kill')):
            if os.path.exists(d + '/' + fn):
                for l in open(d + '/' + fn):
                    t = l.rstrip('\n').split('\t'); b = box_of(t[2]); p = tuple((x[0] + x[1]) / 2 ** (x[2] + 1) for x in b); B.setdefault((p, t[1]), []).append(dict(col=os.path.basename(d.rstrip('/')), box=t[1], b=b, zero=t[0], kind=kind, why=t[3][:70]))
    NAMED, EB = corner_set(); print('names', len(NAMED), 'boxes', len(B), 'rows', sum(map(len, B.values())), flush=True)
    with mp.get_context('fork').Pool(int(sys.argv[2])) as P: res = P.map(job, [(k[0], r) for k, r in sorted(B.items(), key=lambda y: y[0][1])], chunksize=1)
    with open(sys.argv[1] + '.tmp', 'w') as f:
        f.write('COL\tbox\te_lo\te_hi\te_k\ts_lo\ts_hi\ts_k\tv_lo\tv_hi\tv_k\tzero\tkind\treason\troute\tn_carried\tsame_as\tdist_same\tnear1\tdist1\tnear2\tdist2\tsmin\n')
        for o, _ in res:
            for x, ri, n, sa, ds, oth, sm in o: f.write('\t'.join([x['col'], x['box']] + [str(q) for y in x['b'] for q in y] + [x['zero'], x['kind'], x['why'], str(ROUTES[ri][0]) + '/' + str(ROUTES[ri][1]), str(n), sa, ds] + [z for y in (oth + [(9., '-')] * 2)[:2] for z in (y[1], '%.2e' % y[0])] + [sm]) + '\n')
    os.replace(sys.argv[1] + '.tmp', sys.argv[1]); print('done, seconds per box', '%.0f' % (sum(t for _, t in res) / max(1, len(res))))
