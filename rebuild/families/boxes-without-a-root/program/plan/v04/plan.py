import sys, os, math
sys.path.insert(0, os.environ['XF_DIR']); sys.path.insert(0, os.environ['S0E_NUM'])
from fractions import Fraction as Fr
from hpt1 import roots
P40 = 1 << 40
def u3of(s,A,T,u2): e=s*s; tp=1-e*T+1j; tm=1-e*T-1j; m2=(1-e)*(1+e*A); m3=(1-e)*(1-e*A); return -(2*e*tp+m2*tp*u2)/(m3*tm)
def rootdisc(bx,near,fac=2.0):
    P=[]
    for i in (0,.5,1):
        for j in (0,.5,1):
            for k in (0,.5,1): s,A,T=[(bx[2*q]*(1-f)+bx[2*q+1]*f)/P40 for q,f in enumerate((i,j,k))]; P.append(min(roots(max(s,1e-9),A,T),key=lambda v:abs(v-near)))
    c=complex((max(p.real for p in P)+min(p.real for p in P))/2,(max(p.imag for p in P)+min(p.imag for p in P))/2); r=max(abs(p-c) for p in P); return c,r
class ring1: u3of = staticmethod(u3of); rootdisc = staticmethod(rootdisc)
import outer_v4 as OV
import light_ys8; light_ys8.install(OV)
import midc; light_ys8.midH = midc.midC
import frgen_v1 as G
import joint_v2 as J2
J2.LIGHT3[0] = True
fi, I, out, pre = sys.argv[1], int(sys.argv[2]), sys.argv[3], sys.argv[4]; fac = float(sys.argv[5]) if len(sys.argv) > 5 else 2.5; lim = int(sys.argv[6]) if len(sys.argv) > 6 else 60000
BUDGET = float(os.environ.get('BUDGET', '700000'))
rows = [l.rstrip('\n').split('\t') for l in open(fi) if l.strip()]; rows = [r for r in rows if r[0] != 'field']; p = rows[I]; name = p[0]
v = [Fr(x) for x in p[5:17]]
bx = (math.floor(v[0] * P40), math.ceil(v[1] * P40), math.floor(v[2] * P40), math.ceil(v[3] * P40), math.floor(v[4] * P40), math.ceil(v[5] * P40))
s, A, T = [(bx[2 * q] + bx[2 * q + 1]) / 2 / P40 for q in range(3)]
c2 = complex(float(v[6]), float(v[7])); r2 = float(v[8]); c3 = complex(float(v[9]), float(v[10])); r3 = float(v[11])
rr = [z for z in roots(s, A, T) if abs(z) > 1e-3]; rs = [z for z in rr if abs(z - c2) <= r2 and abs(u3of(s, A, T, z) - c3) <= r3]
if len(rs) != 1: print('ROOTS\t%s\t%d' % (name, len(rs))); sys.exit(0)
u0 = rs[0]
if os.environ.get("NOGATE") == "1": est = -1.0
else:
 fv = 1.0
 for k in range(3): fv *= (bx[2 * k + 1] - bx[2 * k]) / 2 / P40
 d = (.0049, .0083, .022); b = []
 for k in range(3): m = (bx[2 * k] + bx[2 * k + 1]) / 2; b += [int(m - d[k] * P40), int(m + d[k] * P40)]
 b = tuple(b); cb, radb = rootdisc(b, u0); Ub = (round(cb.real * P40), round(cb.imag * P40), int(2.5 * radb * P40))
 try:
     tt = OV.AF.atab(b, Ub); nu = max(abs(OV.cen(tt.B.nu)), abs(OV.cen(tt.B2.nu))); e0 = (2.5 * nu) ** (1 / 3); X0 = max(1.5, round(2.0 * abs(OV.cen(tt.B.a)) ** .5 * 8) / 8)
     light_ys8.MAXCOST[0] = 10 ** 7; o, w = OV.cell4(b, Ub, e0, X0, .3, .5, 30000); light_ys8.MAXCOST[0] = int(os.environ.get("MAXN", "100000"))
 except Exception as e: print('DEAR\t%s\tprice cell failed: %s' % (name, str(e)[:100].replace('\t', ' '))); sys.exit(0)
 if o is None: print('DEAR\t%s\tprice cell open: %s' % (name, str(w)[:100].replace('\t', ' '))); sys.exit(0)
 est = o['nodes'] * fv / (d[0] * d[1] * d[2])
 if est > BUDGET: print('DEAR\t%s\test %.3f M nodes (nu %.3f)' % (name, est / 1e6, nu)); sys.exit(0)
MAXN = int(os.environ.get('MAXN', '100000'))
c, rad = rootdisc(bx, u0); U = (round(c.real * P40), round(c.imag * P40), int(fac * rad * P40))
BES = tuple(float(x) for x in os.environ.get("BES", ".5").split(",")); FES = tuple(float(x) for x in os.environ.get("FES", "1.0").split(",")); DMAX = int(os.environ.get("DMAX", "12"))
def slot(s_, A_, T_, near):
    rr_ = [z_ for z_ in roots(s_, A_, T_) if abs(z_) > 1e-3]; r_ = [z_ for z_ in rr_ if abs(z_ - c2) <= r2 and abs(u3of(s_, A_, T_, z_) - c3) <= r3]
    return r_[0] if len(r_) == 1 else min(rr_, key=lambda v_: abs(v_ - near))
def celldisc(b_, near):
    P_ = [slot(max((b_[0] * (1 - i_) + b_[1] * i_) / P40, 1e-9), (b_[2] * (1 - j_) + b_[3] * j_) / P40, (b_[4] * (1 - k_) + b_[5] * k_) / P40, near) for i_ in (0, .5, 1) for j_ in (0, .5, 1) for k_ in (0, .5, 1)]
    c_ = complex((max(p_.real for p_ in P_) + min(p_.real for p_ in P_)) / 2, (max(p_.imag for p_ in P_) + min(p_.imag for p_ in P_)) / 2); r_ = max(abs(p_ - c_) for p_ in P_)
    return (round(c_.real * P40), round(c_.imag * P40), max(1 << 12, int(fac * r_ * P40))), P_[13]
def txb(b_): return " ".join("%.7f" % (v_ / P40) for v_ in b_)
def planU(b_, near, dep):
    U_, z_ = celldisc(b_, near) if CELLU else (U, near); why = ""
    try:
        q_, w_ = OV.cheapest(b_, U_, lim, BES, FES); why = str(w_)[:160] if not q_ else "nodes %d" % q_[1]["nodes"]
        if q_ and q_[1]["nodes"] <= MAXN: return ("cell", b_, q_[0], q_[1])
    except OV.NoTab as e_: why = "no table %s" % e_
    if dep >= DMAX: raise OV.Stop("outer depth at %s : %s" % (txb(b_), why))
    n_ = OV.Node4(b_, U_, (1, 0, 1, 1)); w_ = OV.dirs(n_) if n_.pre else [(b_[1] - b_[0]) * 4, b_[3] - b_[2], (b_[5] - b_[4]) * .45]
    i_ = max(range(3), key=lambda k_: w_[k_]); m_, a_, d_ = OV.halves(b_, i_); return ("cut", b_, "sat"[i_], m_, [planU(a_, z_, dep + 1), planU(d_, z_, dep + 1)])
CELLU = os.environ.get("CELLU") == "1"
import multiprocessing as MP, time
PAR = int(os.environ.get("PAR", "16")); PRE = int(os.environ.get("PRE", "3")); POL = os.environ.get("POLISH") == "1"; CX = MP.get_context("fork"); CNT = CX.Value("i", 0)
os.makedirs(out + "/S0EAB", exist_ok=True); os.makedirs(out + "/CSFRB", exist_ok=True)
if POL: import adapt_v2 as AD; PSET = eval(os.environ.get("PSETS", "(dict(al=.15),)")); PCAP = int(os.environ.get("PCAP", "1500")); PDPM = int(os.environ.get("PDPM", "0")); TL1 = float(os.environ.get("TL1", "12")); TL2 = float(os.environ.get("TL2", "25"))
def polish_cell(o):
    OV.Node4.n = 1000000
    for rg in "LN":
        if rg not in o: continue
        light_ys8.SRV[0].p.stdin.close(); light_ys8.SRV[0] = light_ys8.Server()
        c_, t_, k_ = AD.polish_region(o[rg], rg, PSET, PCAP, PDPM, TL1, TL2); o[rg] = t_; o[rg + "c"] = AD.cost(t_)
    o["nodes"] = sum(o[k + "c"] for k in "LNMF" if k in o)
def work(job):
    b_, near, dep = job
    try:
        U_, z_ = celldisc(b_, near) if CELLU else (U, near); why = ""
        if dep >= PRE:
            for fe_ in FES:
                try:
                    q_, w_ = OV.cheapest(b_, U_, lim, BES, (fe_,)); why = str(w_)[:160] if not q_ else "nodes %d" % q_[1]["nodes"]
                except OV.NoTab as e_: q_ = None; why = "no table %s" % e_
                if q_ or "depth" not in why: break
            if q_ and q_[1]["nodes"] <= MAXN:
                o = q_[1]; n0_ = o["nodes"]
                if POL: polish_cell(o)
                with CNT.get_lock(): CNT.value += 1; k = CNT.value
                mod = "S0EAB.%s%dc%d" % (pre, I, k); tx, cn = OV.emit4(mod, o); Uk = tuple(o["root"].u)
                if tuple(o["root"].bx) != tuple(b_): return ("fail", "CELLMISMATCH %d" % k)
                open("%s/S0EAB/%s%dc%d.lean" % (out, pre, I, k), "w").write(tx)
                return ("cell", dict(mod=mod, thm=mod + ".ex", bx=tuple(b_), u=Uk, conv="ex_of_joint", row=name), o["nodes"], n0_, [o.get(c, 0) for c in ("Lc", "Nc", "Mc", "Fc")])
            if dep >= DMAX: return ("fail", "outer depth at %s : %s" % (txb(b_), why))
        n_ = OV.Node4(b_, U_, (1, 0, 1, 1)); w_ = OV.dirs(n_) if n_.pre else [(b_[1] - b_[0]) * 4, b_[3] - b_[2], (b_[5] - b_[4]) * .45]
        i_ = max(range(3), key=lambda k_: w_[k_]); m_, a_, d_ = OV.halves(b_, i_); return ("cut", [(a_, z_, dep + 1), (d_, z_, dep + 1)])
    except Exception as e: return ("fail", "%s %s" % (type(e).__name__, str(e)[:200]))
boxes = []; tot = n0 = mx = tries = 0; reg = [0] * 4; bad = None
with CX.Pool(PAR) as P:
    pend = [P.apply_async(work, ((bx, u0, 0),))]
    while pend and not bad:
        rest = []
        for r in pend:
            if not r.ready(): rest.append(r); continue
            v_ = r.get(); tries += 1
            if v_[0] == "fail": bad = v_[1]; break
            if v_[0] == "cut": rest += [P.apply_async(work, (j_,)) for j_ in v_[1]]; continue
            boxes.append(v_[1]); tot += v_[2]; n0 += v_[3]; mx = max(mx, v_[2]); reg = [x + y for x, y in zip(reg, v_[4])]
        pend = rest; time.sleep(.05)
    P.terminate()
if bad: print("PLAN_FAIL\t%s\test %.3f M\t%s" % (name, est / 1e6, bad[:300].replace("\t", " "))); sys.exit(0)
boxes.sort(key=lambda b: int(b["mod"].rsplit("c", 1)[1]))
f = dict(name=name, root=p[3], pins=tuple(v[0:6]), d2=tuple(v[6:9]), d3=tuple(v[9:12]))
try: t = G.build(f, boxes)
except G.Stuck as x: print('STUCK\t%s\t%s' % (name, str(x.args[0][0])[:100])); sys.exit(0)
sL = G.emit(f, t); j = sL.index('set_option maxHeartbeats 0'); sL = sL[:j] + 'set_option Elab.async false\n' + sL[j:]
open('%s/CSFRB/%s.lean' % (out, name), 'w').write(sL)
print("OK\t%s\test %.3f M\tcells %d\tnodes %d\tmax_cell %d\tU %.3g\trange %.3g\tL %d N %d M %d F %d\tn0 %d\ttries %d" % (name, est / 1e6, len(boxes), tot, mx, U[2] / P40, rad, *reg, n0, tries))
