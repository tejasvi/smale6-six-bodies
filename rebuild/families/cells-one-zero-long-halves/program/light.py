"""light.py: the light half of a file of cells with one zero: for every cell its certificate as integers, and the theorem ok : rowRinF .. = true, one test in integer arithmetic that Lean's kernel evaluates (decide +kernel).
A cell: name, orders [DC, DY, LR, LM], box, start, fine.  box = [middle, half widths] (fractions as text) or [p0, A]: the parameters are p0 + A t with t in the cube [-1, 1]^3, A a 3 x 3 matrix (a slanted cell along a fold).
start = the unknowns at the middle; fine = true: the value is the zero as the first Newton steps left it, so these steps are not taken again."""
import os, sys
from fractions import Fraction
import numpy as np
np.seterr(all='ignore'); sys.set_int_max_str_digits(0); HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [HERE + '/kit', HERE + '/rows']
import digits, pk2fast_v2 as F
G, XT, KERNELS = F.G, F.XT, {}; ROWS = {'E3F': 'rows_e3f_v1.py'}


class Cell(F.Kernel):
    fine = False

    def zero(s, p, x, its=30): return (np.asarray(x, complex), 0.0) if s.fine else F.Kernel.zero(s, p, x, its)

    def nodes_slanted(s, p0, A, x0):
        p0, A = np.array(p0, float), np.array(A, float); Z = np.tile(x0, (27, 1))
        for t in (.5, 1.): Z, r, _ = s.newton(Z, p0 + (t * s.U27) @ A.T, 12, 1e-12)
        if not np.all(np.isfinite(Z)) or np.max(r) > 1e-6: return None
        return s.newton(s.Q @ (s.P27 @ Z), p0 + s.U @ A.T, 8, 1e-14)

    def slanted(s, p0, A, x0, facs=(1.3, 1.7), its=5):
        """as Kernel.cell for the box p0 + A t"""
        N = s.N; x0, r0 = s.zero(p0, x0); nd = s.nodes_slanted(p0, A, x0)
        if not r0 < 1e-9 or nd is None or not np.all(np.isfinite(nd[0])) or np.max(nd[1]) > 1e-6 * max(1., np.max(np.abs(nd[0]))): return None
        Z, _, J = nd; Ys = np.linalg.inv(J); sc = digits.product(s.PC, Z); sy = digits.product(s.PY, Ys.reshape(len(Z), N * N))
        cen = [G.dy_poly({m: sc[i, l] for i, m in enumerate(s.msC)}) for l in range(N)]; Yd = [[G.dy_poly({m: sy[i, a * N + j] for i, m in enumerate(s.msY)}) for j in range(N)] for a in range(N)]
        pdy = [G.dy_poly(dict([((0, 0, 0), complex(p0[b]))] + [(tuple(1 if i == k else 0 for i in range(3)), complex(A[b][k])) for k in range(3) if A[b][k] != 0])) for b in range(3)]; d = s.pack(cen, Yd, pdy); Aa = s.normA(d)
        if Aa is None: return None
        Af = np.array([a / 2.0 ** F.SD for a in Aa] * 2); best = None
        for f in facs:
            rad = 1.2 * f * Af + 1e-18
            for it in range(its):
                radN = [max(1, int(np.ceil(r * 2.0 ** F.SD)) + 1) for r in rad]; B = s.normB(d, radN)
                if B is None: break
                ok, w, rin = s.test(Aa, B, radN); Bf = np.array([b / 2.0 ** F.SD for b in B]).reshape(N, N); Bf = np.block([[Bf, Bf], [Bf, Bf]]); rho = float(np.max(np.abs(np.linalg.eigvals(Bf))))
                if best is None or w < best[0]: best = (w, ok, radN, rin)
                if ok or not rho < 1: break
                rad = f * np.linalg.solve(np.eye(2 * N) - Bf, Af)
            if best and best[1]: break
        if best is None or not best[1]: return None
        w, ok, radN, rin = best; st = lambda dp, ts: [XT.enc_stream(96, ts, dp[0]), XT.enc_stream(96, ts, dp[1])]
        return dict(N=N, DC=s.DC, DY=s.DY, LR=s.LR, LM=s.LM, radN=radN, rinN=rin, pcs=[[[list(t), int(c)] for t, c in sorted(pdy[b][0].items())] for b in range(3)], par_st=[[] for _ in range(N)], lam_st=[], cen_st=[[st(cen[l], s.ts6)] for l in range(N)], Y_st=[[[st(Yd[a][j], s.tsY)] for j in range(N)] for a in range(N)], wd=96)


def kernel(chart, orders):
    k = (chart, *orders); return KERNELS.get(k) or KERNELS.setdefault(k, Cell(HERE + '/rows/' + ROWS[chart], *orders))


def carry(chart, x, p0, p1):
    """the solution x at the parameters p0 followed along the straight way to p1 (Newton; the steps are halved when it fails or an unknown moves by more than a tenth)"""
    t, dt = 0., .25; KP = [kernel(chart, o) for o in ((6, 3, 8, 6), (6, 3, 10, 6))]
    if p0 == p1: return x
    while t < 1 - 1e-13:
        tn = min(1., t + dt); p = [p0[i] + tn * (p1[i] - p0[i]) for i in range(3)]; ok = False
        for K in KP:
            K.fine = False
            try: z, r = K.zero(p, x, 30); ok = bool(np.all(np.isfinite(z))) and r < 1e-10 and np.max(np.abs(z - x) / np.maximum(np.abs(x), 1e-3)) < .1
            except Exception: ok = False
            if ok: break
        if ok: x, t = z, tn; dt = min(dt * 1.5, .25)
        else:
            dt /= 2
            if dt < 1e-4: return None
    return x


def certificate(chart, orders, box, start, fine, way=None):
    """way: the start value belongs to these parameters and is followed to the middle of the box first"""
    X = np.array([complex(*a) for a in start], complex); u, v = box
    if way is not None: X = carry(chart, X, way, u)
    if X is None: return None
    K = kernel(chart, orders); K.fine = fine
    if isinstance(v[0], list): return K.slanted(u, v, X)
    q = K.cell([float(Fraction(a)) for a in u], [float(Fraction(a)) for a in v], X, certout=True); return q.get('cert') if q['rc'] == 0 else None


big = lambda v: 'nat_lit 0x%x' % v if v >= 10 ** 18 else '%d' % v      # numbers of 19 and more decimal digits stand in base 16
monos = lambda D: '[' + ', '.join('(%d, %d, %d)' % (d - i, i - j, j) for d in range(D + 1) for i in range(d + 1) for j in range(i + 1)) + ']'
pairs = lambda st: '[' + ', '.join('(%s, %s)' % (big(int(a)), big(int(b))) for a, b in st) + ']'; nats = lambda L: '[' + ', '.join(big(int(v)) for v in L) + ']'


def cell_text(P, name, chart, C, lib):
    """the text of one cell: P = first part of the module name, lib = folder of the equations (BA2RL or MWRL)"""
    N, T3, TP = C['N'], 'List (Nat × Nat × Nat)', 'List (List (Nat × Nat))'
    f = [('ts6', T3, monos(C['DC'])), ('tsY', T3, monos(C['DY'])), ('radN', 'List Nat', nats(C['radN'])), ('rinN', 'List Nat', nats(C['rinN'])),
         ('pcs', 'List (List ((Nat × Nat × Nat) × Int))', '[' + ',\n  '.join('[' + ', '.join('((%d, %d, %d), (%d))' % (*t, c) for t, c in b) + ']' for b in C['pcs']) + ']'),
         ('parSt', TP, '[' + ', '.join('[]' for _ in range(N)) + ']'), ('lamSt', TP, '[]'), ('cenSt', TP, '[' + ',\n  '.join(pairs(s) for s in C['cen_st']) + ']'),
         ('ySt', 'List (List (List (Nat × Nat)))', '[' + ',\n  '.join('[' + ', '.join(pairs(e) for e in r) + ']' for r in C['Y_st']) + ']')]
    return ('namespace %s.%s\n' % (P, name) + ''.join('\nnoncomputable def %s : %s := %s\n' % t for t in f) + '\ntheorem ok : rowRinF K%d K%d 10 6 %d ts6 tsY pcs parSt lamSt cenSt ySt radN rinN %d %s.Cse%s.prog2 %s.Cse%s.out2 = true := by decide +kernel\nend %s.%s\n' % (C['LR'], C['LM'], C.get('wd', 96), N, lib, chart, lib, chart, P, name))


def head_text(module, heavy, chart, lib, names):
    return 'import PKLF.FastV3\nimport %s.Cse%s\n\nset_option autoImplicit false\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n\n/-! # %s: light certificates (PKL.Fast.rowRinF) of the row P cells %s .. %s of %s (light_rowp_v1.py) -/\n\nopen MixTM5 MixTMKitsW192 PKL PKL.Fast\n\n' % (lib, chart, module, names[0], names[-1], heavy)


def file_text(module, heavy, chart, lib, names, certs):
    return head_text(module, heavy, chart, lib, names) + '\n'.join(cell_text(module.split('.')[0], n, chart, C, lib) for n, C in zip(names, certs))
