import sys
exec(open(__import__('near_home').TWIN + 'ns_refine_v2.py').read().split("\nif __name__ == '__main__':")[0])

def bfN(pc, F, sd):
    T.M.E = pc.E; mono = lambda *e: M(KT.mono(*e)); one = W(1); td = (pc.td() if hasattr(pc, 'td') else mono(0, 0, 3)) if pc.cub else mono(0, 0, 1); it = M(KT.IQ) * td; Pl, Mi = one + it, one - it; cl = pc.tb['cls']
    w0, w1, c = {0: (Pl, Mi, Mi), 1: (Mi, Pl, Mi), 2: (Mi, Mi, Pl)}[cl]; al, ph, ep, ya, yb, yd = (F[k] for k in ('al', 'ph', 'ep', 'ya', 'yb', 'yd')); v, C, v2 = mono(1, 1, 0), mono(0, 1, 0), mono(2, 2, 0)
    Q = mono(3, 3, 0) * w0 + w1 * al; ial, iQ = inv(al), inv(Q); sg = (lambda x: -x) if sd else (lambda x: x); sq = lambda x: x * x; cb = lambda x: (x * x) * x
    phe = ph * ep; w = C * phe; d25 = al * w; q = Q * inv(c); d35 = -(q * (mono(0, -1, 0) * ph)); d12 = sg((v * w) * ya); d13 = sg((v * ph) * yb); d23 = sg(d25 * yd)
    x2 = v2 * sq(ial); x3 = mono(2, 4, 0) * sq(c * iQ); y2 = mono(-2, -4, 0) * sq(inv(phe)); y3 = mono(-2, -2, 0) * sq(inv(ph)); c12, c13, c23, c25, c35 = map(cb, (d12, d13, d23, d25, d35))
    o2, o3, x23 = one - x2, one - x3, x2 - x3; Dd = c25 - c35; dt = ((x3 * c12) * c35) * o2 - ((c25 * x2) * c13) * o3 + c23 * x23; n5 = (x3 * c12) * o2 - (x2 * c13) * o3 + c23 * x23; iD = inv((x2 * x3) * Dd)
    j0 = dt * iD; r50 = n5 * iD; r2 = inv(v2); r3 = C * r2; Y10 = inv(j0) * ((r2 * c12) * (x2 - y2) + (r3 * c13) * (x3 - y3))
    return dict(r2=r2, r3=r3, r50=r50, j0=j0, c12=c12, c13=c13, c23=c23, c25=c25, c35=c35, d12=d12, d13=d13, d23=d23, d25=d25, d35=d35, x2=x2, x3=x3, y2=y2, y3=y3, o2=o2, o3=o3, x23=x23, A2=one - y2, A3=one - y3, Dy=y2 - y3, Y10=Y10, z2=-(C * x3), a2=al * mono(-1, -1, 0), a3=q * mono(-1, -2, 0), dc1=c13 - c12, dc5=-Dd)

def bfS(pc, F, sd):

    T.M.E = pc.E; mono = lambda *e: M(KT.mono(*e)); one = W(1); td = (pc.td() if hasattr(pc, 'td') else mono(0, 0, 3)) if pc.cub else mono(0, 0, 1); it = M(KT.IQ) * td; Pl, Mi = one + it, one - it; cl = pc.tb['cls']
    w0, w1, c = {0: (Pl, Mi, Mi), 1: (Mi, Pl, Mi), 2: (Mi, Mi, Pl)}[cl]; al, ph, ep, ya, yb, yd = (F[k] for k in ('al', 'ph', 'ep', 'ya', 'yb', 'yd')); v, C, v2 = mono(1, 1, 0), mono(0, 1, 0), mono(2, 2, 0)
    Q = mono(3, 3, 0) * w0 + w1 * al; ial, iQ = inv(al), inv(Q); sg = (lambda x: -x) if sd else (lambda x: x); sq = lambda x: x * x; cb = lambda x: (x * x) * x
    phe = ph * ep; w = C * phe; d25 = al * w; q = Q * inv(c); d35 = -(q * (mono(0, -1, 0) * ph)); d12 = sg((v * w) * ya); d13 = sg((v * ph) * yb); d23 = sg(d25 * yd)
    x2 = v2 * sq(ial); x3 = mono(2, 4, 0) * sq(c * iQ); y2 = mono(-2, -4, 0) * sq(inv(phe)); y3 = mono(-2, -2, 0) * sq(inv(ph)); c12, c13, c23, c25, c35 = map(cb, (d12, d13, d23, d25, d35))
    o2, o3, x23 = one - x2, one - x3, x2 - x3; Dd = c25 - c35; dt = ((x3 * c12) * c35) * o2 - ((c25 * x2) * c13) * o3 + c23 * x23; n5 = (x3 * c12) * o2 - (x2 * c13) * o3 + c23 * x23; iD = inv((x2 * x3) * Dd)
    j0 = dt * iD; r50 = n5 * iD; return r50, j0

if __name__ == '__main__':
    tube, side = sys.argv[1:3]; P0 = [Fr(x) for x in sys.argv[3:6]]; tb = load(tube); rr = lambda g: g.r / max(1, math.hypot(g.a[0], g.b[0])); sp = lambda g: sum(math.hypot(g.a[i], g.b[i]) for i in range(1, 10)) / max(1, math.hypot(g.a[0], g.b[0])); nr = int(sys.argv[7]) if len(sys.argv) > 7 else 3
    order = ['al', 'ph', 'ya', 'yb'] + ['yd', 'ep'] * nr + ['ph', 'ya', 'yb', 'yd', 'ep']
    for w in sys.argv[6].split(','):
        w = [Fr(x) for x in w.split(':')]; w = w * 3 if len(w) == 1 else w; pc = Piece(tb, P0 + w, 'cub' in sys.argv[7:])
        for m in (False, True):
            F, st = refine(pc, m, order)
            if F is None: print(str(w[0]), m, 'refine fails at', st); continue
            print('half widths', [str(x) for x in w], 'member', m, 'ep %.1e|%.1e' % (rr(F['ep'].x.g), sp(F['ep'].x.g)), 'yd %.1e' % rr(F['yd'].x.g), 'ph %.1e' % rr(F['ph'].x.g))
            try: BB = bfN(pc, F, side == 'B'); print('  ' + '  '.join('%s %.1e|%.1e' % (k, rr(v.x.g), sp(v.x.g)) for k, v in BB.items())); g = BB['r50'].x; print('   r50 = m5/m1 centre', complex(g.g.a[0], g.g.b[0]) / D, g.e, 'j0', complex(BB['j0'].x.g.a[0], BB['j0'].x.g.b[0]) / D, BB['j0'].x.e)
            except EN.Fail as e: print('   FAIL', e)
