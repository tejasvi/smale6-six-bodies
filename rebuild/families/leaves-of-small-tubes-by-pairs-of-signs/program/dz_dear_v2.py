#!/usr/bin/env python3
"""dz_dear_v2.py IN.jsonl OUT LANES MAXNODES: cover of tube certificates by the pack 'T1 pair by pair without matrix, else H / T3', pieces cut along the axis of the largest change; per tube: leaves T, leaves M, open"""
import sys, os, json, math, cmath, time, multiprocessing as mp, collections
os.environ['T1'] = '0'; sys.dont_write_bytecode = True; HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); sys.set_int_max_str_digits(0)
import dz_dear_v1 as D1, pc_emit_v7 as PC
C, T0, Dz, S = D1.C, D1.T0, D1.Dz, D1.S
def axis(Dm, W):
    """variation of masses and unknowns along the three axes from the models: difference of the values at the ends (floating point)"""
    return None
def ends(c, a, b):
    """least-cost axis: evaluate rho, u at the six face centres"""
    M6 = [(i, j, g - i - j) for g in range(7) for i in range(g + 1) for j in range(g - i + 1)]
    def dec(n):
        o = []
        for m in M6: w = 96 if sum(m) <= 1 else 80; f = n & ((1 << w) - 1); n >>= w; v = (f >> 1) / S; o.append(-v if f & 1 else v)
        return o
    if '_cen' not in c: c['_cen'] = [dec(int(x)) for x in c['uPolys']]
    F = 2.0 ** 64; ctr = [(x + y) / 2 for x, y in zip(a, b)]; hw = [(y - x) / 2 for x, y in zip(a, b)]
    def at(X):
        x = [v / F for v in X]; t = [(X[k] - c['xA'][k]) / c['xB'][k] for k in range(3)]; mo = [t[0] ** m[0] * t[1] ** m[1] * t[2] ** m[2] for m in M6]; V = [sum(p * q for p, q in zip(mo, e)) for e in c['_cen']]
        rho = [c['rhoC'][k] / F * math.prod(x[j] ** c['G'][3 * k + j] for j in range(3)) if all(v > 0 for v in x) else 0 for k in range(3)]
        u = [complex(c['ucR'][j], c['ucI'][j]) / F * math.prod((x[q] if x[q] > 0 else 1e-9) ** c['E'][3 * j + q] for q in range(3)) * complex(V[2 * j], V[2 * j + 1]) for j in range(10)]; return rho, u
    r = []
    for k in range(3):
        X1 = list(ctr); X1[k] += hw[k] * .999; X2 = list(ctr); X2[k] -= hw[k] * .999; (r1, u1), (r2, u2) = at(X1), at(X2)
        d = max([abs(math.log(abs(p) + 1e-300) - math.log(abs(q) + 1e-300)) for p, q in zip(r1, r2)] + [abs(p - q) / (abs(p) + abs(q) + 1e-300) * 2 for p, q in zip(u1[4:], u2[4:])] + [min(abs(p - q), abs(p - q) / (abs(p) + abs(q) + 1e-300) * 2) for p, q in zip(u1[:4], u2[:4])]); r.append(d)
    return max(range(3), key=lambda k: r[k])
def run(job):
    l, maxn = job; d = json.loads(l); c = D1.fix(d['cert']); t0 = time.time(); r = dict(zero=d['zero'], node=d['node'], leaf=d['leaf'], cells=d['cells'], T=0, M=0, open=0, why=collections.Counter()); a = tuple(x - y for x, y in zip(c['xA'], c['xB'])); b = tuple(x + y for x, y in zip(c['xA'], c['xB'])); a = tuple(max(0, x) for x in a); todo = [(a, b, 0)]; n = 0; rot0 = 0; dm = 0; first = True
    while todo and n < maxn:
        a, b, dep = todo.pop(); n += 1; best = None
        try:
            Dm = T0.tubeM(c if first and dep == 0 else PC.piece(c, a, b)); first = False
            for rot in ([rot0] + [q for q in (0, 1, 2) if q != rot0]):
                st, why, info = C.pack2(Dm, rot)
                if st == 'ok': best = (st, why); rot0 = rot; break
                if best is None or ('rot' not in why and 'rot' in best[1]): best = (st, why)
                if 'rot' not in why: rot0 = rot; break
        except Exception as ex: best = ('fail', 'EXC ' + type(ex).__name__ + str(ex)[:40])
        if best[0] == 'ok': r['T' if set(best[1]) == {'T'} else 'M'] += 1; dm = max(dm, dep); continue
        r['why'][best[1].split(' ')[0]] += 1; k = ends(c, a, b); m = (a[k] + b[k]) // 2; b1 = list(b); b1[k] = m; a2 = list(a); a2[k] = m; todo += [(a, tuple(b1), dep + 1), (tuple(a2), b, dep + 1)]
    r['open'] = len(todo); r['why'] = dict(r['why']); r['depth'] = dm; r['nodes'] = n; r['sec'] = round(time.time() - t0, 1); return r
if __name__ == '__main__':
    L = [l for l in open(sys.argv[1]) if l.strip()]; out = open(sys.argv[2], 'w'); z = collections.defaultdict(collections.Counter)
    with mp.Pool(int(sys.argv[3])) as P:
        for r in P.imap_unordered(run, [(l, int(sys.argv[4])) for l in L]):
            out.write(json.dumps(r) + '\n'); out.flush(); q = z[r['zero']]; q['tubes'] += 1; q['cells'] += r['cells']; q['done'] += r['open'] == 0
            if r['open'] == 0: q['cells_done'] += r['cells']; q['T'] += r['T']; q['M'] += r['M']
    for k in sorted(z): print(k, dict(z[k]))
