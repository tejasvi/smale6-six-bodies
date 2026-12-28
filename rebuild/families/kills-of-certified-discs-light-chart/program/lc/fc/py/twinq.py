"""twinq.py (maker02, 2026-12-23): float twin of R0SC.BoxQ1.boxQ for one whole-cell certificate: numbers q^e * (Taylor model over the cell), powers of q symbolic, conversions recorded, labels of the leaf with the power of m5 / m1.
run(d) -> dict(ok, stage, ann, ic, kb, kp, ...) for the emitter."""
import os, sys, json, math
os.environ.setdefault('TMDEG', '5'); F_ = __import__('os').environ['H84'] + '/fc/'; sys.path[:0] = [F_ + 'py', F_ + 'ext/pk2fast', F_ + 'ext']
from tm_v2 import TM, Bad, l1, one, lin, DEG, MON, IX, N, np
from short_twin import root, tmlog, notpos, notreal, sector, Lmu, Lw1, Lw2, Lb, Lp, W3
from gch_polys import digs
S64 = 1 << 64
KIND = {('A', 1): 'AB', ('B', 1): 'AB', ('C', 1): 'C', ('C', -1): 'C', ('D2', 1): 'D2', ('D2', -1): 'D2', ('D1', 1): 'Dp', ('D1', -1): 'Dm'}
FR = {'A': (3, 0, 3, 0, 2), 'B': (0, 3, 0, 3, 2), 'C': (0, 0, -1, 0, -1), 'D2': (0, 0, 0, -1, -1), 'D1': (0, 0, 0, 0, -2)}
PR = {k: json.load(open(F_ + 'prog/q%s.json' % k)) for k in ('AB', 'C', 'D2', 'Dp', 'Dm')}
class Rq:
    def __init__(s, QE, g): s.PW = {0: one(1.), 1: TM(np.zeros(N, complex), QE), 2: g}; s.mono = set()
    def pw(s, n):
        if n not in s.PW: s.PW[n] = s.pw(n - 2) * s.PW[2]
        s.mono.add(n); return s.PW[n]
    def conv(s, x, d): return x if d == 0 else (x[0] - d, x[1] * s.pw(d))
def steps(R, ST, regs, ann):
    for op in ST:
        k = op[0]; a = (0, 0, 0)
        if k in ('add', 'sub', 'cadd'):
            if k == 'cadd': x = regs[op[4]]; y = (0, one(complex(op[1], op[2]) / op[3]))
            else: x, y = regs[op[1]], regs[op[2]]
            e = min(x[0], y[0]); dx, dy = x[0] - e, y[0] - e; u, v = R.conv(x, dx), R.conv(y, dy); z = (e, u[1] + v[1] if k != 'sub' else u[1] - v[1]); a = (dx, dy, 0)
        elif k == 'mul': x, y = regs[op[1]], regs[op[2]]; z = (x[0] + y[0], x[1] * y[1])
        elif k == 'neg': x = regs[op[1]]; z = (x[0], -x[1])
        elif k == 'smul': x = regs[op[4]]; z = (x[0], x[1].scale(complex(op[1], op[2]) / op[3]))
        elif k == 'inv': x = regs[op[1]]; z = (-x[0], x[1].inv())
        regs.append(z); ann.append(a)
class FacQ:
    def __init__(s, F, QS): s.L = [tmlog(x[1]) for x in F]; s.c = [x[1].c[0] for x in F]; s.ex = [x[0] for x in F]; s.n = len(F); s.QS = QS
    def prod(s, L):
        """(log of the size bound, phase, radius of the phase), exponent of q"""
        w = [0] * s.n
        for i, m in L: w[i] += m
        c = np.zeros(N, complex); r = lg = ar = 0.; er = sum(a * b for a, b in zip(w, s.ex))
        for i in range(s.n):
            if w[i]:
                if s.L[i] is None: return None, er
                c += w[i] * s.L[i].c; r += abs(w[i]) * s.L[i].r; lg += w[i] * math.log(abs(s.c[i])); ar += w[i] * math.atan2(s.c[i].imag, s.c[i].real)
        up = lg + float(np.abs(c.real).sum()) + r + (er * math.log(s.QS) if er > 0 else 0. if er == 0 else 1e9); return (up, ar, float(np.abs(c.imag).sum()) + r if er == 0 else 99.), er
def labels(F):
    """open labels, the two powers of m5 / m1"""
    lt = lambda p, x: p is not None and p[0] < math.log(x) - .15; o = [W for W, g, h in ((15, 19, 21), (16, 19, 21), (17, 20, 22), (18, 20, 22)) if not (lt(F.prod(Lw1(W, g, h))[0], 1 / 384.) and lt(F.prod(Lw2(W, g, h))[0], 1 / 216.))]; em = F.prod(Lmu)[1]; ks = {}; info = {}
    for W in (13, 14):
        ok = False
        for nm, L in (('b', Lb(W)), ('p', Lp(W))):
            e = F.prod(L)[1]; k = 0
            if e:
                if em == 0 or e % em: continue
                k = -e // em
            p = F.prod(L + [(i, k * m) for i, m in Lmu])[0]; ks[nm] = k; info[W, nm] = (k, p)
            if p and notreal(p) and (nm == 'b' or sector(p)): ok = True; break
        if not ok: o.append(W)
    return o, ks, info
def run(d, D=None, lift=1):
    """lift = -1: the copy with d12, d13, d23 negated"""
    D = D or digs(d); kd = KIND[d['kind'], d['sg']]; P = PR[kd]; pc, h = [x / S64 for x in d['pc']], [x / S64 for x in d['h']]; Y = []
    for i, (a, b) in enumerate(D):
        c = np.zeros(N, complex); r = 0.
        for m, v in a.items():
            z = complex(v / S64, b[m] / S64)
            if m in IX: c[IX[m]] = z
            else: r += abs(z.real) + abs(z.imag)
        Y.append(TM(c, r + max(d['rR'][i], d['rI'][i]) / S64 * 1.42))
    QS = math.sqrt(float(np.abs(Y[1].c.real).sum() + np.abs(Y[1].c.imag).sum()) + 2 * Y[1].r) * (1 + 1e-9)          # |q|^2 = |g| <= l1 of the polynomial of g
    R = Rq(QS * 1.42, Y[1]); s = lin(pc[2], h[2], 2); s2 = s * s; is2 = TM(s2.c, s2.r).inv(); A2 = []
    for z in (W3, W3.conjugate()): x = (one(1.) + s2) * (one(1.) + s2.scale(z)) * is2; q, dq = root(x, 2, np.sqrt(x.c[0])); q.r = 2 * dq; A2.append(q)
    fr = FR[d['kind']]; regs = [(0, lin(pc[0], h[0], 0)), (0, lin(pc[1], h[1], 1)), (0, s), (0, Y[0]), (1, one(1.))] + [(fr[i], Y[i + 2] if i < 2 or lift == 1 else -Y[i + 2]) for i in range(5)] + [(0, A2[0]), (0, A2[1]), (0, one(W3)), (0, one(W3.conjugate())), (0, one(float(d['sg'])))]
    n0, n1, O = P['n0'], P['n1'], P['outs']; ann = []; steps(R, P['steps'][n0:n0 + n1], regs, ann); F1 = FacQ([regs[O[0]], regs[O[2]]], QS); m, em = F1.prod([(1, 1), (0, -1)]); B = dict(QS=QS, kd=kd, fr=fr, ann=ann, aw=A2[0], R=R, D=D, mu=(m, em))
    if em == 0 and notpos(m): return dict(B, ok=True, stage=1, open=[], ks={}, info={})
    steps(R, P['steps'][n0 + n1:], regs, ann); F = FacQ([regs[j] for j in O], QS); o, ks, info = labels(F); return dict(B, ok=not o, stage=2, open=o, ks=ks, info=info, ex=F.ex, regs=regs)
if __name__ == '__main__':
    import time, glob
    for t in sys.argv[1:]:
        d = json.load(open(F_ + 'gch/%s.json' % t)); t0 = time.time(); o = run(d); print(t, d['kind'], d['sg'], 'closed' if o['ok'] else 'OPEN', 'stage', o['stage'], 'open', o['open'], 'ks', o['ks'], 'mu %.3f pi +- %.3f' % (o['mu'][0][1] / np.pi, o['mu'][0][2] / np.pi) if o['mu'][0] else None, 'q^%d' % o['mu'][1], 'powers', sorted(o['R'].mono), {k: '%.3f pi +- %.3f' % (p[1] / np.pi % 2, p[2] / np.pi) for k, (kk, p) in o['info'].items() if p}, 'secs %.1f' % (time.time() - t0))
