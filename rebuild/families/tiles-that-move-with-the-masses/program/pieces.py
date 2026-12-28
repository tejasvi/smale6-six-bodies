"""pieces.py: the text of one file of certificates over slanted pieces out of its row of numbers. The polynomials are computed (Newton's method in floating point round a torus, Fourier transform, rounding); radii, lower bounds and discs stand in the table as the search found them."""
import os, sys, math
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, 'lib'))
LEVEL = {0: (24, 2, 12), 1: (24, 3, 14), 2: (22, 4, 16), 3: (18, 6, 20), 4: (24, 4, 14), 5: (20, 6, 18), 6: (14, 6, 28), 7: (8, 6, 34)}          # rounding: bits left out of the centres, degree and bits of the inverse


def load(i, j):          # the makers' library reads the box from the command line
    global L, S, R, G, PA, np
    keep, sys.argv = sys.argv, ['x', 'x', 'b1', str(i), str(j), '0.0001', '-', '--deg', '6', '--procs', '1', '--tri', '0', '--sre', '100000000']
    import numpy as np
    import mmw_lib_v4 as L
    import ptm_adisc_v1 as PA
    S, R, G = L.S, L.R, L.G; sys.argv = keep


def polynomials(cell, g, z):
    """five unknowns and the inverse of the linear part as polynomials with floating point coefficients, on the piece `cell`, from the values z near its middle"""
    Q = 1 << 30; L.setcell(cell); L.START.clear(); L.START.update(z=z, P=(cell[0] / Q, cell[1] / Q, complex(cell[6], cell[7]) / Q)); T, N, sysm = G['T'], G['N'], G['SYS'][g]
    v, why = S.track(sysm, z)
    if v is None: sys.exit('no way: ' + why)
    cos = [PA.taylor3(x, N, G['d'])[0] for x in v]; J = sysm.Jnum([PA.peval3(c, *T) for c in cos], S.basev(1, 1, T))
    Jm = np.stack([np.stack([np.broadcast_to(np.asarray(J[i][j], dtype=complex), T[0].shape) for j in range(5)], -1) for i in range(5)], -2); Yv = np.linalg.inv(Jm)
    return cos, [[PA.taylor3(Yv[..., i, j], N, G['dY'])[0] for j in range(5)] for i in range(5)]


NEAR = 1e-4          # a number whose place between two steps lies nearer than this to the middle is rounded by the table (data/<box>.xz, `sides`), so the last digits of the processor do not matter


def side(x, near, key, table, seen, first=round):
    """the integer next to x; near the middle of two integers the table says which: 0 down, 1 up (`first`: how the search rounded, only for names without a table)"""
    x = float(x); f = math.floor(x); r = x - f
    if abs(r - .5) >= near: return f + int(r > .5)
    u = table.get(key); u = first(x) - f if u is None else u; seen.append((key, u))
    return f + u


def centre(p, bits, e, k, table, seen):          # both parts of one unknown, in steps of 2^bits over 2^60
    f = 2.0 ** (60 - bits)
    return [{a: side(getattr(v, part) * f, NEAR, (e, k, m, n), table, seen) << bits for n, (a, v) in enumerate(p.items())} for m, part in enumerate(('real', 'imag'))]


def inverse(Yc, T, K, e, table, seen, code):
    """the 25 entries of the inverse, both parts of each: degree <= T, K leading bits of the largest coefficient. A part that is nothing but rounding noise stands in the table as a whole."""
    V = [{a: float(getattr(q, part)) * 2.0 ** 60 for a, q in p.items() if sum(a) <= T} for row in Yc for p in row for part in ('real', 'imag')]
    noise = 2.0 ** -49 * max(abs(x) for v in V for x in v.values()); out = []
    for q, v in enumerate(V):
        k, m = 5 + q // 2, q % 2; top = max(abs(x) for x in v.values()); lo, hi = (int(round(max(0.0, y))).bit_length() for y in (top - noise, top + noise)); s = max(0, int(round(top)).bit_length() - K)
        if lo != hi or not s or noise > 2.0 ** s / 8:
            r = table.get((e, k, m))
            if r is None:
                g = {a: int(round(x)) for a, x in v.items()}; r = code({a: ((x + (1 << (s - 1))) >> s) << s for a, x in g.items()} if s else g)
            seen.append(((e, k, m), r)); out.append(r)
        else: near = max(NEAR, noise / 2.0 ** s); two = lambda x: (int(round(x * 2.0 ** s)) + (1 << (s - 1))) >> s; out.append(code({a: side(x / 2.0 ** s, near, (e, k, m, n), table, seen, two) << s for n, (a, x) in enumerate(v.items())}))
    return out


def text(tag, i, j, rows, table={}, seen=None):
    """rows: number, sharp, kind of test, chart, cell, radii of the five discs, sixth disc or None, radii, lower bounds (2), bounds of the test, level, start values; `table`: what does not follow from the numbers, {(row, polynomial, part, monomial): side} and {(row, polynomial, part): record}; `seen`: takes what was met"""
    seen = [] if seen is None else seen
    from geo_v1 import nrm
    il, nl = S.ilit, S.nlit; GR = S.GR; OFF = 1 << 80; ns = 'MmwD_' + tag; head = ['set_option autoImplicit false', 'set_option maxHeartbeats 0', '']; opn = ['namespace %s' % ns, '', 'open PTM PTMF3Leaf MmSpec MmF3W', '', 'noncomputable section', '']
    pk = lambda recs: '[' + ',\n  '.join(recs) + ']'; ds = lambda q: '(%s, %s, %s)' % (il(q[0]), il(q[1]), nl(q[2])); ls = lambda v: '[%s]' % ', '.join(nl(x) for x in v); nd = lambda q: '⟨%s, %s, %s⟩' % (nl(q[0] + OFF), nl(q[1] + OFF), nl(q[2])); up1 = lambda q: abs(q[0]) + abs(q[1]) + q[2]
    T_ = ['import MmF3W.EsepV1', 'import PTMF3Leaf_Pack6_v2', ''] + head + ['/-! Place %s (box %+d%+d, u3^2 = 1): certificates over slanted pieces of the masses (mmF3a1 wt/mmw_place_v3.py, wtext_v3.py) -/' % (tag, i, j), ''] + opn; ax = []
    for e, (c, sharp, kd, g, cell, dr, dx, rad, lo, l, level, z) in enumerate(rows):
        cos, Yc = polynomials(cell, g, z); ms, cum = G['mono']; cE, yT, yK = LEVEL[level]; code = lambda d: S.enc_dict(ms, cum, d); cc = [centre(p, cE, e, k, table, seen) for k, p in enumerate(cos)]; yy = inverse(Yc, yT, yK, e, table, seen, code)
        d = [tuple(((p[m].get((0, 0, 0), 0) + (1 << 29)) >> 30) << 30 for m in (0, 1)) + (r,) for p, r in zip(cc, dr)]; dx = dx or d[0]; sh = 'true' if sharp else 'false'
        T_ += ['def t_%d : GTz := ⟨%s⟩' % (c, ', '.join(il(v) for v in cell)), 'def R_%d : ClsR := ⟨.%s, [%s], %s⟩' % (c, GR[g], ', '.join(ds(q) for q in d), ds(dx)),
               'def h_%d : ClsX := ⟨%s, %s,\n  %s, %s, %s, %s⟩' % (c, pk([S.lean_nat(code(q)) for pq in cc for q in pq]), ls(rad), pk([S.lean_nat(q) for q in yy]), nl(lo[0]), nl(lo[1]), ls(l)), '', 'theorem c_%d : chkG %s %d .b1 t_%d R_%d h_%d = true := by decide +kernel' % (c, sh, kd, c, c, c), '',
               'def X_%d : NX := ⟨⟨%s⟩, %s⟩' % (c, ', '.join([nl(g)] + [nd(q) for q in d] + [nd(dx)] + [nl(up1(dx))] + [nl(up1(d[k])) for k in (2, 3, 4)]), ', '.join(nl(v) for k in (3, 4) for v in nrm(d[k]))), '',
               'theorem u_%d (κ : MMExt.Kind) (Kl Kh : ℝ) : UCertG κ .b1 t_%d Kl Kh R_%d 1 := by' % (c, c, c), '  have h : UCertG κ .b1 t_%d Kl Kh R_%d 1 := @ucertG_of _ _ _ _ _ _ c_%d κ Kl Kh' % (c, c, c), '  exact @h', '']; ax.append('u_%d' % c)
    return '\n'.join(T_ + ['end', '', 'end %s' % ns, ''] + ['#print axioms %s.%s' % (ns, a) for a in ax] + [''])
