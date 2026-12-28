import sys; A_ = sys.argv[:]; sys.argv = ['x', 'a', 'b', '24', '60', '1', '012']; sys.path.insert(0, '@ROOT@/p02/py'); import json, dz_tree_v22 as V, numpy as np
o = [json.loads(l) for l in open(A_[1])]; o = [x for x in o if x['lean'][1] + '.' + x['lean'][2] == A_[2] and x['mylift'] == A_[3]][0]; sgn = 1 if A_[3] == 'A' else -1; V.setw(int(o['kit']['W']))
rec = {c: o[c] for c in ('id', 'chart', 'box', 'seed', 'radii', 'orders', 'kit') if c in o}; rec['cls'] = 'mix1'; d = A_[4] if len(A_) > 4 else ''; p = [[int(d[i]), int(d[i + 1])] for i in range(0, len(d), 2)]
b = V.Box(rec, p, sgn); print('kind', b.kind, 'why', b.why, 'fm', getattr(b, 'fm', None), 'md', b.md, 'up', b.up, 'bx', [[round(z, 6) for z in q] for q in b.bx], 'stop', o.get('stop'))
if b.kind != 'm' and getattr(b, 'pg', None) is not None:
    import mpmath as mp
    v = {i: V.SZ.cen(V.K, z) for i, z in enumerate(b.e14)}; V.EL.run_pt(b.pg.st, v); print({n: mp.nstr(v[b.pg.ix[n]], 5) for n in ('L', 'mu', 'T', 'kap', 'ell', 'iT', 'th', 'LY', 'H', 'Th', 'QK0', 'N3', 'Cc', 'm5h', 'M5', 'YB', 'PP', 'PU', 'FY5', 'Nk') if n in b.pg.ix}); print({i: mp.nstr(v[i], 6) for i in range(14)})
if b.kind != 'm' and hasattr(b, 'vv'):
    np.set_printoptions(precision=4, linewidth=220)
    for k, v in b.vv.items(): print(k, {n: ('%.3e%+.3ei' % (z[62].real, z[62].imag), 'var %.2g' % (np.abs(z / z[62] - 1).max() if z[62] != 0 else -1)) for n, z in v.items() if n in ('X1', 'X2', 'K2', 'K1', 'H0', 'H1', 'a3', 'm5', 'op')})
    n = b.pg.NM
    for k in range(35, 226):
        c, e = b.pol(k)
        if abs(c[0]) == 0 or not np.isfinite(abs(c[0])) or e > 1e3 * abs(c[0]): print('slot', k, n.get(k), 'centre', c[0], 'err', e, 'ex', b.exl[k]); 
print({k: str(v)[:300] for k, v in b.__dict__.items() if k in ('open', 'share', 'wd', 'sc')})
