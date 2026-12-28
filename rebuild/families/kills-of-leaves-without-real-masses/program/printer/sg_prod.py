#!/usr/bin/env python3
# sg_prod.py: floats for the sign-test production of the rows without real masses (section 6 of ROWLIST_v1): whole leaf, else a tree of sub-boxes with refined affine enclosures (C143L1.RefineV2, variant b)
import sys, gzip, re, os, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from sg_sq import *
ROWL = os.environ.get('SGROWS', ''); SRC = os.environ.get('SGSRC', ''); DUMP = {}
ISC = 1 << 80; MISS = set(); PERM = {}
def roots(fam, sub=''):   # list of (chart, rmod, nm, [(lmod, idx)...] by leaf number, box)
    out = []; T = {}
    for l in gzip.open(ROWL, 'rt'):
        c = l.rstrip('\n').split('\t')
        if c[0] != '6' or c[3] != fam or sub not in c[15]: continue
        rm, nm = c[15], c[16]
        if not os.path.exists(SRC + rm.replace('.', '/') + '.lean'): MISS.add((rm, c[17])); continue
        if rm not in T: T[rm] = open(SRC + rm.replace('.', '/') + '.lean').read()
        out.append(segm(T[rm], rm, nm) + (c[17], int(c[5])))
    if os.environ.get('SGEXTRA') and os.path.exists(os.environ['SGEXTRA']):   # further root modules (lines: family, module): all their roots
        for l in open(os.environ['SGEXTRA']):
            f_, rm = l.split()[:2]; only = l.split()[2].split(',') if len(l.split()) > 2 else None
            if f_ != fam or sub not in rm or any(x[1] == rm for x in out): continue
            tx = open(SRC + rm.replace('.', '/') + '.lean').read()
            for nm in only or re.findall(r'^noncomputable def t_(\w+) : STree', tx, re.M): out.append(segm(tx, rm, nm) + ('extra', 0))
    return out
def segm(T_, rm, nm):   # (chart, rmod, nm, leaves); newer root modules number the leaves through a permutation pm_<nm> of cfc_<nm>
    g = lambda n_: re.search(r'^noncomputable def %s_%s \(k : Nat\) : KDataT := (.*)$' % (n_, nm), T_, re.M).group(1); m = g('cf'); pm = None
    if 'cfc_%s' % nm in m: m = g('cfc'); pm = [int(x) for x in re.findall(r'\d+', re.search(r'^noncomputable def pm_%s : List Nat := (.*)$' % nm, T_, re.M).group(1))]; assert pm, (rm, nm, 'empty permutation')
    seg = re.findall(r'(?:if k < (\d+) then )?DofP 3 6 (C143L1\.E4\.L\.[\w.]+)\.W C143L1\.E3\.Ch\.(\w+)\.F \(\2\.Ps\.getD (?:k|\(k - (\d+)\)) 0\)', m)
    t = re.search(r'^noncomputable def t_%s : STree := (.*)$' % nm, T_, re.M).group(1); n = 1 + max(int(x) for x in re.findall(r'\.cert (\d+)', t)); nc = max(pm) + 1 if pm else n; L = [None] * nc
    for i, (hi, lm, ch, lo) in enumerate(seg):
        for k in range(int(lo or 0), int(hi) if hi else nc):
            if k < nc: L[k] = (lm, k - int(lo or 0))
    assert all(L) and len(set(s[2] for s in seg)) == 1, (rm, nm)
    if pm: assert len(pm) >= n, (rm, nm, 'permutation'); L = [L[pm[k]] for k in range(n)]; PERM[(rm, nm)] = pm
    return (seg[0][2], rm, nm, L)
def lmod(m):   # all leaves of an L module, integers: list of dict pc h cR cI rR rI V Y Y1
    fn = SRC + m.replace('.', '/') + '.lean'
    if os.path.exists(fn): t = open(fn).read(); W = int(re.search(r'def W : Nat := (\d+)', t).group(1)); P = [x.replace('nat_lit', '').strip() for x in re.search(r'def Ps : List Nat := \[(.*?)\]', t, re.S).group(1).split(',')]
    else:   # read from the compiled module (sg/tools/DumpL.lean)
        if os.path.isdir(os.environ['SGDUMP']): sys.set_int_max_str_digits(0); x = open(os.environ['SGDUMP'] + '/' + m).read().rstrip('\n').split('\t'); DUMP[m] = (int(x[1]), x[2].split(',') if x[2][0] != 'L' else [sum(int(b) << (60 * i) for i, b in enumerate(z.split())) for z in x[2][1:].split(',')])
        elif not DUMP:
            sys.set_int_max_str_digits(0)
            for l in open(os.environ['SGDUMP']): x = l.rstrip('\n').split('\t'); DUMP[x[0]] = (int(x[1]), x[2].split(','))
        W, P = DUMP.pop(m) if os.path.isdir(os.environ['SGDUMP']) else DUMP[m]
    r = []
    for p in P:
        p = p if isinstance(p, int) else int(p, 0); a = [((p >> (W * k)) & ((1 << W) - 1)) - (1 << (W - 1)) for k in range(642)]
        r.append(dict(W=W, pc=a[0:3], h=a[3:6], cR=a[6:12], cI=a[12:18], rR=a[18:24], rI=a[24:30], V=[a[30 + 3 * i:33 + 3 * i] for i in range(12)], Y=[a[66 + 12 * i:78 + 12 * i] for i in range(12)], Y1=[[a[210 + 144 * t + 12 * i:222 + 144 * t + 12 * i] for i in range(12)] for t in range(3)]))
    return r
fl = lambda x: np.array(x, dtype=float) / SC if not isinstance(x, list) else np.array([[float(z) for z in np.ravel(np.array(y, dtype=object))] for y in x]) / SC
class Par:   # parents as float arrays
    def __init__(s, L):
        s.L = L; n = len(L); g = lambda k, *sh: fl([r[k] for r in L]).reshape((n,) + sh)
        s.pc, s.h, s.cR, s.cI, s.rR, s.rI = [g(k, 3 if k in ('pc', 'h') else 6) for k in ('pc', 'h', 'cR', 'cI', 'rR', 'rI')]; s.V = g('V', 12, 3); s.Y = g('Y', 12, 12); s.Y1 = g('Y1', 3, 12, 12)
def jacall(c, pt, memo):   # value and the 9 derivatives at complex points
    i = id(c)
    if i in memo: return memo[i]
    t = c[0]; f = lambda x: jacall(x, pt, memo); n = len(pt[0])
    if t == 'c': r = (np.full(n, complex(c[1], c[2])), None)
    elif t == 'v': d = np.zeros((n, 9), complex); d[:, c[1]] = 1; r = (pt[c[1]], d)
    else:
        a = f(c[1]); b = f(c[2]) if len(c) > 2 else None; ad = lambda x, y, s=1: y if x is None and s == 1 else (x if y is None else (-y if x is None else (x + y if s == 1 else x - y)))
        if t == 'add': r = (a[0] + b[0], ad(a[1], b[1]))
        elif t == 'sub': r = (a[0] - b[0], ad(a[1], b[1], -1))
        elif t == 'mul': r = (a[0] * b[0], ad(None if a[1] is None else a[1] * b[0][:, None], None if b[1] is None else b[1] * a[0][:, None]))
        else: r = (-a[0], None if a[1] is None else -a[1])
    memo[i] = r; return r
def FJ(F, pt):
    m = {}; R = [jacall(f, pt, m) for f in F]; return np.stack([r[0] for r in R], 1), np.stack([r[1] for r in R], 1)
def sclT(x, a): return TM(x.c * a, x.l * a[:, None], x.q * a[:, None], x.e * abs(a))
def slope_bounds(P, F, sel):   # Ml of the selected parents (floats)
    n = len(sel); E = Eng(P.h[sel]); z = np.zeros(n); zq = np.zeros((n, 6)); env = []
    for t in range(3): l = np.zeros((n, 3)); l[:, t] = 1; env.append((TM(P.pc[sel, t], l, zq, z), E.cst(0)))
    for j in range(6): env.append((TM(P.cR[sel, j], P.V[sel, j], zq, P.rR[sel, j]), TM(P.cI[sel, j], P.V[sel, 6 + j], zq, P.rI[sel, j])))
    vm = {}; S = [[None] * 6 for _ in range(6)]
    def dv(c, j, m):
        i = id(c)
        if i in m: return m[i]
        t = c[0]
        if t == 'c': r = None
        elif t == 'v': r = (E.cst(1), E.cst(0)) if c[1] == 3 + j else None
        elif t in ('add', 'sub'):
            a, b = dv(c[1], j, m), dv(c[2], j, m)
            if b is not None and t == 'sub': b = (E.neg(b[0]), E.neg(b[1]))
            r = b if a is None else (a if b is None else (E.add(a[0], b[0]), E.add(a[1], b[1])))
        elif t == 'mul':
            a, b = dv(c[1], j, m), dv(c[2], j, m); x = None if a is None else cmul(E, a, ev(E, c[2], env, vm)); y = None if b is None else cmul(E, ev(E, c[1], env, vm), b); r = y if x is None else (x if y is None else (E.add(x[0], y[0]), E.add(x[1], y[1])))
        else: a = dv(c[1], j, m); r = None if a is None else (E.neg(a[0]), E.neg(a[1]))
        m[i] = r; return r
    for j in range(6):
        m = {}
        for i in range(6): S[i][j] = dv(F[i], j, m)
    c = np.zeros((n, 12, 12)); l = np.zeros((n, 12, 12, 3)); q = np.zeros((n, 12, 12, 6)); e = np.zeros((n, 12, 12))
    def put(a, b, T, s): c[:, a, b] = s * T.c; l[:, a, b] = s * T.l; q[:, a, b] = s * T.q; e[:, a, b] = T.e
    for i in range(6):
        for j in range(6):
            if S[i][j] is None: continue
            R, I = S[i][j]; put(i, j, R, 1); put(i, 6 + j, I, -1); put(6 + i, j, I, 1); put(6 + i, 6 + j, R, 1)
    Y, Y1 = P.Y[sel], P.Y1[sel]; h = P.h[sel]; Mc = np.eye(12)[None] - np.einsum('nac,ncb->nab', Y, c); Ml_ = np.einsum('nac,ncbt->nabt', Y, l) + np.einsum('ntac,ncb->nabt', Y1, c); Mq = np.einsum('nac,ncbk->nabk', Y, q)
    for k, (s, t) in enumerate(IDX): Mq[..., k] += np.einsum('nac,ncb->nab', Y1[:, s], l[..., t]) + (np.einsum('nac,ncb->nab', Y1[:, t], l[..., s]) if s != t else 0)
    Ya = abs(Y); Y1h = np.einsum('ntac,nt->nac', abs(Y1), h); Me = np.einsum('nac,ncb->nab', Ya, e) + np.einsum('nac,ncb->nab', Y1h, (abs(q) * E.hh[:, None, None, :]).sum(-1) + e)
    St = abs(c) + (abs(l) * h[:, None, None, :]).sum(-1) + (abs(q) * E.hh[:, None, None, :]).sum(-1) + e; Me = Me + 2.0 ** -48 * (np.eye(12)[None] + np.einsum('nac,ncb->nab', Ya + Y1h, St))   # rounding of the floats
    return abs(Mc) + (abs(Ml_) * h[:, None, None, :]).sum(-1) + (abs(Mq) * E.hh[:, None, None, :]).sum(-1) + Me
def boxmodel(P, F, par, c, h, Ml):   # refined affine model on boxes: centres, V, radii, flag of the centre test
    n = len(par); d = c - P.pc[par]; z = (P.cR[par] + np.einsum('njt,nt->nj', P.V[par, :6], d)) + 1j * (P.cI[par] + np.einsum('njt,nt->nj', P.V[par, 6:], d)); pr = [c[:, t].astype(complex) for t in range(3)]
    for it in range(4):
        f, J = FJ(F, pr + [z[:, j] for j in range(6)]); z = z - np.linalg.solve(J[:, :, 3:], f[:, :, None])[:, :, 0]
    f, J = FJ(F, pr + [z[:, j] for j in range(6)]); V = -np.linalg.solve(J[:, :, 3:], J[:, :, :3]); E = Eng(h); zq = np.zeros((n, 6)); z0 = np.zeros(n); env = []
    for t in range(3): l = np.zeros((n, 3)); l[:, t] = 1; env.append((TM(c[:, t], l, zq, z0), E.cst(0)))
    for j in range(6): env.append((TM(z[:, j].real, V[:, j].real, zq, z0), TM(z[:, j].imag, V[:, j].imag, zq, z0)))
    m = {}; R = [ev(E, f_, env, m) for f_ in F]; fr = [r[0] for r in R] + [r[1] for r in R]; mg = np.stack([abs(x.c) + E.rad(x) for x in fr], 1); Yc = P.Y[par] + np.einsum('ntac,nt->nac', P.Y1[par], d); Y1h = np.einsum('ntac,nt->nac', abs(P.Y1[par]), h)
    A = {k: np.stack([getattr(x, k) for x in fr], 1) for k in 'clqe'}; fa = abs(np.einsum('nac,nc->na', Yc, A['c'])) + (abs(np.einsum('nac,nct->nat', Yc, A['l'])) * h[:, None, :]).sum(-1) + (abs(np.einsum('nac,nct->nat', Yc, A['q'])) * E.hh[:, None, :]).sum(-1) + np.einsum('nac,nc->na', abs(Yc), A['e']) + np.einsum('nac,nc->na', Y1h, mg)
    M = Ml[par] * 1.02; r = np.linalg.solve(np.eye(12)[None] - M, (1.02 * fa + 2.0 ** -70)[:, :, None])[:, :, 0]; bad = (r <= 0).any(1); r = np.where(r <= 0, 1.0, r)
    zz = np.concatenate([z.real, z.imag], 1); VV = np.concatenate([V.real, V.imag], 1); cc = np.concatenate([P.cR[par], P.cI[par]], 1) + np.einsum('nat,nt->na', P.V[par], d); rp = np.concatenate([P.rR[par], P.rI[par]], 1)
    inn = (abs(zz - cc) + (abs(VV - P.V[par]) * h[:, None, :]).sum(-1) <= rp * 0.999).all(1); return E, zz, VV, r, inn & ~bad
def sign(E, c, zz, VV, r, fo):   # err/value and sign per form
    n = len(c); zq = np.zeros((n, 6)); env = []
    for t in range(3): l = np.zeros((n, 3)); l[:, t] = 1; env.append((TM(c[:, t], l, zq, np.zeros(n)), E.cst(0)))
    for j in range(6): env.append((TM(zz[:, j], VV[:, j], zq, r[:, j]), TM(zz[:, 6 + j], VV[:, 6 + j], zq, r[:, 6 + j])))
    m = {}; out = []
    for N, D in fo:
        a, b = ev(E, N.ce, env, m), ev(E, D.ce, env, m); K = cmul(E, a, (b[0], E.neg(b[1])))[1]; out.append((E.rad(K) / np.maximum(abs(K.c), 1e-300), K.c > 0))
    return out
FN = ('F1', 'FA', 'FB'); CH = {}; PMAX = int(os.environ.get('SGPMAX', '24'))
def chart(ch):
    if ch not in CH:
        if 'dev' in ch: f = forms(ch); CH[ch] = (chartF(ch), [f[k] for k in FN])
        else:
            from sg_gen2 import forms2
            f = forms2(ch); CH[ch] = (chartF(ch), [f[k] for k in FN])   # product forms of the ordinary charts (RT0A.Sg.SgW2)
    return CH[ch]
def whole(P, ch, lim=0.98):   # delivered model on the whole leaves
    F, fo = chart(ch); r = np.concatenate([P.rR, P.rI], 1); zz = np.concatenate([P.cR, P.cI], 1); return sign(Eng(P.h), P.pc, zz, P.V, r, fo)
def trees(P, ch, sel, form, lim=0.97, maxd=9, stat=None, rel=None, pmax=None):   # refinement trees of the selected leaves with one form; tree: ('r', data, sg) | ('n', t, l, r) | None
    F, fo = chart(ch); fo = [fo[form]]; Mls = np.zeros((len(P.L), 12, 12)); Mls[sel] = slope_bounds(P, F, sel) * (1.004 * (1 + 2.0 ** -(int(os.environ.get('SGREL', '5')) if rel is None else rel))) + 2.0 ** (int(os.environ.get('SGSL', '48')) - 80) * (1 + abs(P.Y[sel]).sum(-1))[:, :, None]; res = {}; nb = {int(i): 0 for i in sel}
    def ibox(lo, hi): return [(a + b) // 2 for a, b in zip(lo, hi)], [(b - a + 1) // 2 + 1 for a, b in zip(lo, hi)]
    def evalb(B):   # list of (parent, lo, hi) -> list of (ratio, sign, data)
        out = []
        for k in range(0, len(B), 1000):
            b = B[k:k + 1000]; ih = [ibox(x[1], x[2]) for x in b]; par = np.array([x[0] for x in b]); c = np.array([[float(y) for y in x[0]] for x in ih]) / SC; h = np.array([[float(y) for y in x[1]] for x in ih]) / SC
            E, zz, VV, r, ok = boxmodel(P, F, par, c, h, Mls); q, s = sign(E, c, zz, VV, r, fo)[0]; q = np.where(ok, q, 1e9); out += [(q[i], bool(s[i]), (zz[i], VV[i], r[i])) for i in range(len(b))]
        return out
    cur = [((int(i),), int(i), [P.L[i]['pc'][t] - P.L[i]['h'][t] for t in range(3)], [P.L[i]['pc'][t] + P.L[i]['h'][t] for t in range(3)]) for i in sel]; v = evalb([x[1:] for x in cur]); node = {}; pend = []; gone = set()
    for x, e in zip(cur, v):
        if e[0] < lim: node[x[0]] = ('r', e[2], e[1])
        else: pend.append((x, e[0]))
    for dep in range(maxd):
        if not pend: break
        B = []
        for x, q0 in pend:
            for t in range(3):
                m = (x[2][t] + x[3][t]) // 2; hi = list(x[3]); hi[t] = m; lo = list(x[2]); lo[t] = m; B += [(x[1], x[2], hi), (x[1], lo, x[3])]
        v = evalb(B); new = []
        for i, (x, q0) in enumerate(pend):
            qs = [max(v[6 * i + 2 * t][0], v[6 * i + 2 * t + 1][0]) for t in range(3)]; sc = [sum(np.log(max(v[6 * i + 2 * t + s][0], lim)) for s in range(2)) for t in range(3)]; t = int(np.lexsort((qs, sc))[0]); node[x[0]] = ('n', t)
            for s in range(2):
                e = v[6 * i + 2 * t + s]; y = (x[0] + (s,), x[1], B[6 * i + 2 * t + s][1], B[6 * i + 2 * t + s][2])
                if e[0] < lim: node[y[0]] = ('r', e[2], e[1])
                else: new.append((y, e[0]))
        pend = new; cp = {}
        for x, _ in pend: cp[x[1]] = cp.get(x[1], 0) + 1
        big = set(i for i, c in cp.items() if c > (pmax or PMAX)); gone |= big; pend = [y for y in pend if y[0][1] not in big]   # too many open sub-boxes: give the leaf up
        if stat is not None: stat.append(len(pend))
    openp = set(x[1] for x, _ in pend) | gone
    def build(k):
        x = node[k]; return x if x[0] == 'r' else ('n', x[1], build(k + (0,)), build(k + (1,)))
    cnt = lambda t: 1 if t[0] == 'r' else cnt(t[2]) + cnt(t[3])
    out = {}
    for i in sel:
        i = int(i); out[i] = None if i in openp else build((i,))
    return out, {i: (cnt(t) if t else None) for i, t in out.items()}, Mls
if __name__ == '__main__':
    fam = sys.argv[1]; every = int(sys.argv[2]) if len(sys.argv) > 2 else 1; outp = sys.argv[3] if len(sys.argv) > 3 else None; t0 = time.time(); R = roots(fam)[::every]; print(fam, len(R), 'roots', sum(len(r[3]) for r in R), 'leaves', round(time.time() - t0, 1), 's; root modules not on this machine', len(MISS), flush=True); ML = {}; fo_ = open(outp, 'w') if outp else None
    for ch in sorted(set(r[0] for r in R)):
        lv = [(r, k) for r in R if r[0] == ch for k in range(len(r[3]))]; tot = {0: 0, 1: 0, 2: 0}; nany = 0; hist = {}; op = 0; nt = 0; t1 = time.time()
        for s in range(0, len(lv), 600):
            part = lv[s:s + 600]; L = []
            for r, k in part:
                m, i = r[3][k]
                if m not in ML: ML[m] = lmod(m)
                L.append(ML[m][i])
            P = Par(L); w = whole(P, ch); q = np.stack([x[0] for x in w], 1); best = q.argmin(1)
            for f in range(3): tot[f] += int((q[:, f] < .98).sum())
            ok = q.min(1) < .98; nany += int(ok.sum()); sel = np.where(~ok)[0]; nt += len(sel); cb = {}
            if len(sel):
                for f in range(3):
                    tr, cn, _ = trees(P, ch, sel, f)
                    for i, c in cn.items():
                        if c is not None and (i not in cb or c < cb[i][0]): cb[i] = (c, f)
            for i in sel:
                i = int(i)
                if i in cb: hist[cb[i][0]] = hist.get(cb[i][0], 0) + 1
                else: op += 1
            if fo_:
                for i, (r, k) in enumerate(part): i in cb; fo_.write('\t'.join(map(str, (ch, r[1], r[2], k, r[3][k][0], r[3][k][1], '%.3g' % q[i].min(), FN[best[i]], (cb.get(i, ('open', -1)) if not ok[i] else (0, int(best[i])))))) + '\n')
            ML.clear()
        print(ch, len(lv), 'leaves; whole leaf F1 %d FA %d FB %d, any %d;' % (tot[0], tot[1], tot[2], nany), 'trees for %d:' % nt, 'boxes -> leaves', dict(sorted(hist.items())), 'open', op, '| sum of boxes', sum(a * b for a, b in hist.items()), '|', round(time.time() - t1, 1), 's', flush=True)
