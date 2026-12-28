import sys, os, re, ast, json, math, cmath, importlib.util, time
from fractions import Fraction as Fr
sys.dont_write_bytecode = True; sys.set_int_max_str_digits(0); _H = os.path.dirname(os.path.abspath(__file__)); LC = _H + '/lc/'; K = _H + '/twk/'
sys.path.insert(0, LC); sp = importlib.util.spec_from_file_location('en5', LC+'corner_en_v5.py'); EN = importlib.util.module_from_spec(sp); sp.loader.exec_module(EN); PH, KT, XG = EN.PH, EN.KT, EN.XG; MQ, madd, msub, mmul, minv, mneg, mint, mok = EN.MQ, EN.madd, EN.msub, EN.mmul, EN.minv, EN.mneg, EN.mint, EN.mok; Dn = 1 << 60
class M:
    E = None
    def __init__(s, x): s.x = x
    def __add__(a, b): return M(madd(M.E, a.x, W(b).x))
    def __radd__(a, b): return W(b)+a
    def __sub__(a, b): return M(msub(M.E, a.x, W(b).x))
    def __rsub__(a, b): return W(b)-a
    def __mul__(a, b): return M(mmul(a.x, W(b).x))
    def __rmul__(a, b): return W(b)*a
    def __neg__(a): return M(mneg(a.x))
W = lambda b: b if isinstance(b, M) else M(mint(b)); bad = []
def inv(x):
    if not mok(W(x).x): bad.append('inv'); raise EN.Fail('ok')
    return M(minv(W(x).x))
rd = lambda f, k: re.search(k+r" = '''(.*?)'''", open(K+'py/'+f).read(), re.S).group(1).split('\n')
BD, BR = rd('gen_bf_v1.py', 'DEF'), rd('gen_bf_v1.py', 'REL'); ND = rd('gen_net_v2.py', 'DEF'); AD = rd('gen_asm_v1.py', 'DEF'); src = open(K+'py/gen_bf_v1.py').read(); i = src.index('nets = {'); j = src.index('\nRL = '); _g = {}; exec(src[i:j], _g); NETS = _g['nets']
def run(defs, env):
    for l in defs:
        l = l.split('#')[0].split('|')[0]; k, e = l.split('=', 1); env[k.strip()] = eval(e.strip(), {'inv': inv}, env)
    return env
def bf(box, polys, rin, chart, sd, cls, p):

    E = PH.evPh(box, p); M.E = E; X = [KT.PF.pieceB(XG, 0, 0, 0, polys[j][0], polys[j][1], rin[j], rin[6+j], tuple(p)) for j in range(6)]; r = KT.CHARTS[chart](E, X)
    if r is None: raise EN.Fail('ownOK')
    O, U, Cd = [M(z) for z in r[0]], M(r[1]), M(r[2]); one = W(1); td = MQ((0, 0, 0), KT.tdP(box[2][0], box[2][1], p)); neg = chart.startswith(('ChartSNCmx2', 'ChartSNCmx3')); td = M(mneg(td) if neg else td); it = M(KT.IQ)*td; sg = (lambda z: -z) if sd else (lambda z: z); Pl, Mi = one+it, one-it
    if cls == 'mix2': P2 = Pl*(U*O[0])+Mi; Cq = Cd*Mi
    elif cls == 'mix1': P2 = Mi*(U*O[0])+Pl; Cq = Cd*Mi
    else: P2 = (U*O[0]+one)*Mi; Cq = Cd*Pl
    R = P2*inv(Cq); x2 = O[0]*O[0]; x3 = x2*inv(R*R); iy1 = inv(O[1]); d25 = iy1; d35 = O[2]*iy1; d12, d13, d23 = sg(O[3]*iy1), sg(O[5]*iy1), sg(O[4]*iy1); sq = lambda z: z*z; cb = lambda z: (z*z)*z; rho2 = inv(U); rho3 = Cd*rho2
    X2D, X3D = x2*sq(d25), x3*sq(d35); FA, FB, FAB = one-X2D, one-X3D, X2D-X3D; Dd = cb(d25)-cb(d35); T1A, T1B, TAB = -((d12*sq(d25))*inv(FA)), -((d13*sq(d35))*inv(FB)), -((d23*(sq(d25)*sq(d35)))*inv(FAB)); iD = inv(Dd); R5 = ((T1A-T1B)+TAB)*iD; Im1 = ((cb(d35)*T1A-cb(d25)*T1B)+TAB)*iD
    m1 = inv(Im1); m5 = R5*m1; m2 = rho2*m1; m3 = rho3*m1; c12, c13, c23, c25, c35 = map(cb, (d12, d13, d23, d25, d35)); y2, y3 = inv(X2D), inv(X3D); S4 = (((one+rho2)+rho3)+R5)*m1; Y1 = (m2*c12)*(x2-y2)+(m3*c13)*(x3-y3); Yc = ((Y1*S4+m1)+m2*y2)+m3*y3
    return dict(m1=m1, m2=m2, m3=m3, m5=m5, c12=c12, c13=c13, c23=c23, c25=c25, c35=c35, d12=d12, d13=d13, d23=d23, d25=d25, d35=d35, x2=x2, x3=x3, y2=y2, y3=y3, o2=one-x2, o3=one-x3, x23=x2-x3, A2=one-y2, A3=one-y3, Dy=y2-y3, Y1=Y1, Yc=Yc, z2=-(Cd*x3), a2=inv(O[0]), a3=R*inv(O[0]), dc1=c13-c12, dc5=-Dd), td, E
def net(X, f):
    env = run([l for l in BD]+BR, dict(X)); d = NETS[f]; n = {}
    for a, v in d.items(): s = v.lstrip('-'); z = W(int(s)) if s in ('0', '1') else env[s]; n[a] = -z if v[0] == '-' else z
    n = run(ND, n); P12, P13, P15 = {3: lambda: (n['Pab'], n['Paf'], n['Pac']), 2: lambda: (n['Paf'], n['Pab'], n['Pac']), 1: lambda: (-n['Pbf'], -n['Paf'], -n['Pcf'])}[f]()
    return dict({k: env[k] for k in 'm1 m2 m3 m5 Ms Wt z2 x3 c12 c13 h12 h13 Y1 Yc y3 A3 Dy a2 a3 o3 x23'.split()}, P12=P12, P13=P13, P15=P15, C0=n['C0'], Q=n['Q']), n
def cen(m):
    E = M.E; g = m.x.g; s = [Fr(E.F1.a[0], Dn), Fr(E.F2.a[0], Dn), Fr(1)] if hasattr(E, 'F1') else CS; v = complex(g.a[0], g.b[0])/Dn; e = m.x.e; return v*float(CS[0])**e[0]*float(CS[1])**e[1]*float(CS[2])**e[2]
def rad(m): g = m.x.g; c = math.hypot(g.a[0], g.b[0]); return (g.r/c if c else 9e9), (sum(math.hypot(g.a[i], g.b[i]) for i in range(1, 10))/c if c else 9e9)
def quad(f, c, h):
    f0, fp, fm = f(c), f(c+h), f(c-h); a1, a2 = (fp-fm)/2, (fp+fm)/2-f0; r = max(abs(f(c+h*x)-(f0+a1*x+a2*x*x)) for x in [k/20-1 for k in range(41)])*1.3+1e-15; A, Bq = [0]*10, [0]*10
    for i, z in ((0, f0), (3, a1), (9, a2)): A[i], Bq[i] = round(z.real*Dn), round(z.imag*Dn)
    return M(MQ((0, 0, 0), XG.GQ(0, A, Bq, int(r*Dn)+3)))
def js(m): g = m.x.g; e = m.x.e; return dict(i=e[0], j=e[1], k=e[2], g=dict(o=g.o, a=list(g.a), b=list(g.b), r=g.r))
