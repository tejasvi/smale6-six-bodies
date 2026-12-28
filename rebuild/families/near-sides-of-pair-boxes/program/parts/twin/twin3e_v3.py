0
import sys; sys.path.insert(0, "ROOT/forms/py"); import os; INV = os.environ.get("ELIM_INV") == "1"
import sys; import twin_forms_v1 as T; from twin_forms_v1 import *; import defs2_v1 as D2
def score(m): g = m.x.g; c = abs(g.a[0])+abs(g.b[0]); return Fr(g.r, c) if c else Fr(10**30)
def bst(x, y): return x if score(W(x)) <= score(W(y)) else y
def bsi(x, D_, n): return bst(x, W(n)*M(minv(W(D_).x))) if mok(W(D_).x) else x
def ev(defs, env, stop=()):
    for l in defs.split('\n'): l = l.split('#')[0]; k, e = l.split('=', 1); env[k.strip()] = eval(e.strip(), {'inv': lambda z: inv(W(z)), 'bst': bst, 'bsi': bsi}, env)
    return env
def block2(X, rho2, rho3, R5, J):
    env = {k: X[k] for k in D2.FB if k in X}; env.update(r2=rho2, r3=rho3, r50=R5, j0=J, Y10=X['Y1']); return ev(D2.DB, env)
def ref(env, s): z = W(int(s.lstrip('-'))) if s.lstrip('-') in ('0', '1') else env[s.lstrip('-')]; return -z if s[0] == '-' else z
def netw(env, f, b):
    d, P = D2.net(f, b); n = {k: ref(env, v) for k, v in d.items()}; dn = D2.DN.split('\n')
    try: n = ev(D2.DN, n)
    except EN.Fail:
        sk = {'det', 'rb', 'cab', 'cbc', 'ccf', 'dab', 'dbc', 'rb2', 's1', 's2', 's3', 'nab', 'nbc', 'eud', 'eudd', 'euud', 'Cc', 'Qc', 'ga', 'gb', 'Ec', 'eu', 'euuu', 'al2', 'Nb', 'Nf', 'kb', 'kf'}; rp = {'Pab': 'qab', 'Pbc': 'qbc', 'Pcf': 'qcf', 'Paf': 'qaf', 'Pbf': 'qbf', 'C0': 'Cd + ((taf + tbf) + tcf)', 'Q': 'Qd + ((eaf*(uaf*uaf - vaf*vaf) + ebf*(ubf*ubf - vbf*vbf)) + ecf*(ucf*ucf - vcf*vcf))'}; L = []
        for l in dn:
            k = l.split('=')[0].strip()
            if k not in sk: L.append('%s = %s' % (k, rp[k]) if k in rp else l)
        n = {k: ref(env, v) for k, v in d.items()}; n = ev('\n'.join(L), n); n['direct'] = True
    return n, {k: ref(n, v) for k, v in P.items()}
def setup(cell, side, fac=1.0):
    row = next(l.split() for l in open(K+'tub/list_v1.txt') if l.startswith(cell+' ')); sec = open(K+'tub/%s.lean' % cell).read(); chart = row[2] if row[2] != '?' else re.search(r'open PK2\.(ChartSNC\w+)', sec).group(1); polys, rin, box = XG.parse(sec); return chart, polys, [int(z*fac) for z in rin], box, side == 'B', row[6]
def piece(P, box, dl):
    p = []; hs = []
    for x, (c, h) in zip(P, box): m = (x*2.0**64-float(c))/float(h); w = dl*x*2.0**64/float(h); k = max(0, math.ceil(-math.log2(max(w, 1e-30)))); q = Fr(1, 2**k); mm = Fr(round(m*2**k), 2**k); p.append(min(max(mm, -1+q), 1-q)); hs.append(q)
    return tuple(p+hs)
def evalp(st, pc, fbs, out=None, tag='', verbose=False, labels=None):
    chart, polys, rin, box, sd, cls = st; T.CS = [Fr(c+h*m, 2**64) for m, (c, h) in zip(pc[:3], [(Fr(a), Fr(b)) for a, b in box])]; X, td, E = bf(box, polys, rin, chart, sd, cls, pc); r = KT.CHARTS[chart](E, [KT.PF.pieceB(XG, 0, 0, 0, polys[j][0], polys[j][1], rin[j], rin[6+j], pc) for j in range(6)]); U, Cd = M(r[1]), M(r[2]); rho2 = inv(U); rho3 = Cd*rho2; sq = lambda z: z*z; cb = lambda z: (z*z)*z; one = W(1); d12, d13, d23, d25, d35 = (X[k] for k in ('d12', 'd13', 'd23', 'd25', 'd35'))
    FA_, FB_, FAB = one-X['x2']*sq(d25), one-X['x3']*sq(d35), X['x2']*sq(d25)-X['x3']*sq(d35); iD = inv(cb(d25)-cb(d35)); T1A, T1B, TAB = -((d12*sq(d25))*inv(FA_)), -((d13*sq(d35))*inv(FB_)), -((d23*(sq(d25)*sq(d35)))*inv(FAB)); R5 = ((T1A-T1B)+TAB)*iD; J = ((cb(d35)*T1A-cb(d25)*T1B)+TAB)*iD; env = block2(X, rho2, rho3, R5, J); best = None
    for f, b in fbs:
        try: n, P = netw(env, f, b)
        except EN.Fail: continue
        s = max(rad(n['Q'])[0], rad(n['C0'])[0])
        if verbose: print('    f%sb%s' % (f, b), 'direct only' if 'direct' in n else '', ' '.join('%s %.1e' % (k, rad(n[k])[0]) for k in ('T', 'al', 'Pab', 'Pac', 'Pbc', 'Paf', 'Pbf', 'Pcf', 'Cd', 'C0', 'Qd', 'Q')))
        if best is None or s < best[0]: best = (s, f, b, n, P)
    if best is None: raise EN.Fail("no network")
    _, f, b, n, P = best; A = dict({k: env[k] for k in D2.FA if k in env}, C0=n['C0'], Q=n['Q'], **P); v = {k: cen(env[k]) for k in ('r2', 'r3', 'a2', 'a3')}; tc, th = float(T.CS[2]), float(Fr(box[2][1])*pc[5]/2**64); sT = -1 if chart.startswith(('ChartSNCmx2', 'ChartSNCmx3')) else 1; bs = None
    for sb in (1, -1):
        for sc in (1, -1):
            for ep, ep3 in ((-1, -1), (-1, 1), (1, -1)):
                u2, u3 = sb*v['r2']*v['a2'], sc*v['r3']*v['a3']; q = (1+u2+u3)/(1+ep*u2+ep3*u3)
                for s in (1, -1):
                    d = abs(q-1j*s*sT*tc)/tc
                    if bs is None or d < bs[0]: bs = (d, sb, sc, ep, ep3, s)
    d, sb, sc, ep, ep3, s = bs; sb, sc = (-sb if INV and ep < 0 else sb), (-sc if INV and ep3 < 0 else sc); res = dict(f=f, b=b, r5=rad(env['r5'])[0], j=rad(env['j'])[0], signs=bs[1:], law=d); rows = []
    for zi, ze in enumerate((1, cmath.exp(2j*math.pi/3), cmath.exp(-2j*math.pi/3))):
        for sa in (1, -1):
            rk = (lambda t: t**(-2/3)) if INV else (lambda t: t**(2/3)); alf = lambda t: sa*cmath.sqrt((1+rk(t))*(1+rk(t)*ze)/rk(t)); R3_ = (M(KT.IQ)*td)*W(s); L = dict(R3=(inv(R3_) if INV else R3_), ep=W(ep), ep3=W(ep3), sb=W(sb), sc=W(sc), al=quad(alf, tc, th), ze=(W(1) if zi == 0 else M(MQ((0, 0, 0), XG.GQ(0, [round(ze.real*Dn)]+[0]*9, [round(ze.imag*Dn)]+[0]*9, 2)))), rK=quad(lambda t: complex(rk(t)), tc, th)); Z = ev(D2.DA, dict(A, **L)); Z["R"] = -(Z["m1"]*((Z["r5"]*Z["cc"])*((Z["om"]*(Z["GA"]-Z["GB"]))*(Z["Wt2"]*inv(W(1)+Z["rK"]))))); rows.append({k: rad(Z[k])[0] for k in ("b", "V3", "V4", "T0", "T1", "T2", "T3", "R")})
            if out is not None: out.write(json.dumps(dict(id='%s_z%d%s' % (tag, zi, 'p' if sa > 0 else 'm'), colt=True, E=dict(l1=E.l[0], h1=E.h[0], l2=E.l[1], h2=E.h[1], l3=E.l[2], h3=E.h[2]), forms=dict(bF=js(Z['b']), V3F=js(Z['V3']), V4F=js(Z['V4']), T0F=js(Z['T0']), T1F=js(Z['T1']), T2F=js(Z['T2']), T3F=js(Z["T3"]), RF=js(Z["R"]))))+'\n')
    res['rad'] = {k: max(r_[k] for r_ in rows) for k in rows[0]}; return res
if __name__ == '__main__':
    cell, side = sys.argv[1:3]; st = setup(cell, side, float(sys.argv[4])); P = point(cell, side); fbs = [(z[0], z[1]) for z in sys.argv[5].split(',')]; out = open(sys.argv[sys.argv.index('-j')+1], 'a') if '-j' in sys.argv else None
    for dl in [float(z) for z in sys.argv[3].split(",")]:
        t0 = time.time()
        try: r = evalp(st, piece(P, st[3], dl), fbs, out, "%s%s_%s" % (cell, side, dl), False)
        except EN.Fail as ex: print(cell, side, "delta", dl, "FAIL", ex, flush=True); continue
        print(cell, side, "delta", dl, "f%sb%s" % (r["f"], r["b"]), " ".join("%s %.1e" % kv for kv in r["rad"].items()), "sec %.1f" % (time.time()-t0), flush=True)
