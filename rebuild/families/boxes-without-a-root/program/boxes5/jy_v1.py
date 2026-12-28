import sys, os, subprocess, math
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import joint_v2 as J
from joint_v2 import *
B0_ = J.Bits
class Bits(B0_):
    __slots__ = ('k',)
    def __init__(s, v=0, n=0): B0_.__init__(s, v, n); s.k = 0
J.Bits = Bits; tw_ = sys.modules.get('twin_v2'); tw_.Bits = Bits
class Srv:
    def __init__(s, a=('0.03', '0.15', '0.12', '9')): s.p = subprocess.Popen([HERE + '/' + os.environ.get('YSBIN', 'ys'), *a, os.environ.get('YSWS', '0')], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, bufsize=1 << 16); s.k = {}; s.lk = {}; s.calls = 0
    def light(s, n, which, cx, cy, h, hm, bud):
        k = 2000000 + 2 * n.id + which
        if k not in s.lk: s.lk[k] = 1 + 2 * len(s.lk) + 1; b = n.b; B = b.B if which == 0 else b.B2; s.p.stdin.write('T %d %s\n' % (s.lk[k], ' '.join(str(v) for f in BFL for v in getattr(B, f)) + ' %d %d %d %d' % (b.e0, b.l0, b.X0, b.Z0)))
        s.p.stdin.write('L %d %d %d %d %d %d\n' % (s.lk[k], cx, cy, h, hm, bud)); s.p.stdin.flush(); s.calls += 1; q = s.p.stdout.readline().split()
        return (Bits(int(q[3], 16), int(q[2])), int(q[1])) if q[0] == '1' else None
    def close(s, n, kd, m, cx, cy, h, hm, cap):
        if n.id not in s.k: b = n.b; s.k[n.id] = 1 + 2 * len(s.k); s.p.stdin.write('B %d %s\n' % (s.k[n.id], ' '.join(str(v) for v in list(b.bx) + list(b.u) + [t for q in b.w for t in q] + [b.e0, b.l0, b.X0, b.Z0])))
        s.p.stdin.write('S %d %d %d %d %d %d %d %d\n' % (s.k[n.id], kd, m, cx, cy, h, hm, cap)); s.p.stdin.flush(); s.calls += 1; q = s.p.stdout.readline().split()
        return (Bits(int(q[3], 16), int(q[2])), int(q[1])) if q[0] == '1' else None
BFL = ('a', 'a1', 'a2', 'f', 'f1', 'nu', 'kap', 'ik', 'K', 'b', 'b2', 'qa', 'qb', 'qa3', 'qb3', 'am', 'bm', 'ab', 'nk')
LCS = os.environ.get('YSBIN', 'ys') == 'ys8' and os.environ.get('LCS', '1') == '1'
def lightY(which, al, bud):
    def close(node, cx, cy, h):
        if eout(0, P40, cx, cy, h): return Bits(1, 3), 1
        return SRV.light(node, which, cx, cy, h, max(int(al * node.ra * P40), 1 << 14), bud)
    return close
ALL_, BUDL, BEL = float(os.environ.get('ALL', '.3')), int(os.environ.get('BUDL', '6000')), float(os.environ.get('BEL', '1.5'))
SRV = None
SKP = os.environ.get('YSWS', '0') == '3'
WS5 = os.environ.get('YSWS', '0') == '5'
if WS5 and hasattr(J, 'LIGHT3'): J.LIGHT3[0] = True
WS2 = os.environ.get('YSWS', '0') in ('1', '3')
PFB = os.environ.get('PFB', '0') == '1'
import cmath
def nosep(b, m, cx, cy):
    v = complex(cx, cy) / P40
    if v == 0: return False
    q = 1 + cen(b.B.nu) * (1 - (1 / v ** 3 if m else v ** 3));
    if q == 0: return True
    r = q ** (1 / 3); w = cmath.exp(2j * math.pi / 3); return abs(r - 1) > .72 or abs(w * r - 1) < .88 or abs(w * w * r - 1) < .88
import pole_gen_v1 as PG
PLF = os.environ.get('PLF', '1') == '1'
def poleSq(node, cx, cy, h):
    if not PLF or h > .13 * P40: return None
    T = getattr(node, 'pt', 0)
    if T == 0:
        T = None
        if abs(cen(node.b.B.b) - 1) < .16:
            try: T = PG.ptab(node.bx, node.u, cen(node.u))
            except Exception: T = None
        node.pt = T; node.sp = PG.spots(T) if T else ()
    if not T: return None
    v = complex(cx, cy) / P40; d = min(abs(v - q) for q in node.sp)
    if d > .15 + 1.5 * h / P40: return None
    return PG.squareP(T, node.b.l0, node.b.X0, cx, cy, h)
def closersY(al, cap):
    PM, PF, _, _ = closers(max(al, .15))
    def reg(kd, m):
        def close(node, cx, cy, h):
            b = node.b; l, H = (b.l0, b.X0) if m else (0, b.Z0)
            if eout(l, H, cx, cy, h): return Bits(1, 3), 1
            ax = max(math.hypot(cx, cy), .2 * P40) if m else max(math.hypot(cx, cy), .1 * H); o = SRV.close(node, kd, 1 if m else 0, cx, cy, h, max(int(al * node.ra * ax), 1 << 15), cap)
            if o is None and m:
                o = poleSq(node, cx, cy, h)
                if o: q = Bits(o[0].v, o[0].n); q.k = 2; o = (q, o[1])
            if o is None and PFB and h <= .13 * ax and nosep(b, m, cx, cy):
                o = (PM if m else PF)(node, cx, cy, h)
                if o: o[0].k = 1; o = (o[0], 15 * o[1])
            return o
        return close
    return reg(0, True), reg(1, True), reg(0, False), reg(1, False)
def cellY(bx, u, e0, X0, al=.12, be=1.0, lim=3000000, ramax=.35, cap=300, al1=.3, be1=2.0, wl=15):
    global SRV
    if SRV is None: SRV = Srv()
    rad = radii(bx, u, e0, X0)
    if rad is None: return None, 'radii'
    n0 = Node.n; LIM[0] = 0; LIM[1] = lim; root = Node(bx, u, rad); _, _, L, L2 = closers(al1); M0, M1, F0, F1 = closersY(al, cap); out = {}
    if not root.pre or root.ra > ramax: return None, 'pre'
    cxm = lambda n, cx, cy, h: h > max(be * n.ra * max(math.hypot(cx, cy), .2 * P40), 1 << 18); cxl = lambda n, cx, cy, h: h > max(be1 * n.ra * P40, 1 << 18); cxf = lambda n, cx, cy, h: h > max(be * n.ra * n.b.Z0, 1 << 16)
    wg = lambda f: (lambda n, cx, cy, h: (lambda o: o and (o[0], o[1] * wl))(f(n, cx, cy, h)))
    if LCS: L, L2 = lightY(0, ALL_, BUDL), lightY(1, ALL_, BUDL); wg = lambda f: f; cxl = lambda n, cx, cy, h: h > max(BEL * n.ra * P40, 1 << 18)
    try:
        for nm, cl, cx, H in (('L', wg(L), cxl, P40), ('N', wg(L2), cxl, P40), ('M1', M1, cxm, root.b.X0), ('F1', F1, cxf, root.b.Z0), ('F0', F0, cxf, root.b.Z0), ('M0', M0, cxm, root.b.X0)):
            c0 = LIM[0]; out[nm] = solve(root, cl, cx, 0, 0, H, []); out[nm + 'c'] = LIM[0] - c0
    except Stop as e: return None, '%s %s after %s' % (nm, e, {k: v for k, v in out.items() if k.endswith('c')})
    out['nodes'] = LIM[0]; out['bases'] = Node.n - n0; out['root'] = root; return out, ''
def merge(t, cap):
    if t[0] == 'leaf': return t
    if t[0] == 'quad':
        k = [merge(q, cap) for q in t[3]]
        if all(q[0] == 'leaf' and q[1] is t[1] for q in k) and len({(getattr(q[3], 'k', 0) if q[3].v != 1 or q[3].n != 3 else -1) for q in k} - {-1}) < 2 and sum(q[4] for q in k) < cap:
            o = Bits(7, 3); o.k = max(getattr(q[3], 'k', 0) for q in k)
            for q in k: o.app(q[3])
            return ('leaf', t[1], t[2], o, 1 + sum(q[4] for q in k))
        return ('quad', t[1], t[2], k)
    return ('cut', t[1], t[2], t[3], [merge(q, cap) for q in t[4]])
HEAD = '''import S0EY.JointV1
''' + ('import S0EY.WRunV2\n' if WS2 else '') + ('import S0EY.NodeGV1\nimport S0EL.LightV3\nimport S0EY.PoleKV1\nimport S0EY.PoleEV2\n' if WS5 else '') + ('import S0EY.HalfV1\n' if os.environ.get('PFB', '0') == '1' else '') + '''
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
set_option linter.all false

/-! joint tree of the exclusion without classes, third form (S0EY), generated by jy_v1.py (s0ePlace2) -/

noncomputable section

'''
PAR = {'L': ('RL e0 1099511627776', 'leafL', 'LEx.run', 'quadL'), 'N': ("RL' e0 1099511627776", "leafL'", 'LEx.run', "quadL'"), 'M0': ('S0EY.RY false l0 X0 X0', 'S0EY.leafY', 'S0EY.YEx.run', 'S0EY.quadY'), 'M1': ('S0EY.RY true l0 X0 X0', 'S0EY.leafY', 'S0EY.YEx.run', 'S0EY.quadY'),
       'F0': ('S0EY.RZ false Z0 Z0', 'S0EY.leafZ', 'S0EY.YEx.run', 'S0EY.quadZ'), 'F1': ('S0EY.RZ true Z0 Z0', 'S0EY.leafZ', 'S0EY.YEx.run', 'S0EY.quadZ')}
if WS5:
    for k_ in ('M0', 'M1', 'F0', 'F1'): PAR[k_] = (PAR[k_][0], PAR[k_][1], 'S0EY.YEx.grun', PAR[k_][3])
    for k_ in ('L', 'N'): PAR[k_] = (PAR[k_][0], PAR[k_][1], 'LEx.run3', PAR[k_][3])
if WS2:
    for k_ in ('M1', 'F1'): PAR[k_] = (PAR[k_][0], PAR[k_][1], 'S0EY.YEx.wrun', PAR[k_][3])
def emitY(ns, o, cap=1500, head=True):
    root = o['root']; ls = []; w = ls.append; done = set(); cuts = set(); cnt = [0, 0, 0]
    if head: w(HEAD)
    w('namespace %s\n\nopen S0EX CSFR S0EJ S0EY\n' % ns); b = root.b; w('def e0 : Nat := %d\ndef l0 : Nat := %d\ndef X0 : Nat := %d\ndef Z0 : Nat := %d' % (b.e0, b.l0, b.X0, b.Z0))
    def base(n, run):
        if ('B', n.id) not in done: done.add(('B', n.id)); w('def B%d : BX := ⟨%s⟩\ndef U%d : D := ⟨%s⟩' % (n.id, ', '.join(z(q) for q in n.bx), n.id, ', '.join(z(q) for q in n.u)))
        if run and ('P', n.id) not in done:
            done.add(('P', n.id)); wb = lambda v: '⟨' + ', '.join(z(q) for s in v for q in s) + '⟩'
            w('def P%d : PB := ⟨B%d, U%d, %s, %s, e0, l0, X0, Z0⟩\ntheorem pre%d : P%d.pre = true := by decide +kernel' % (n.id, n.id, n.id, wb(n.b.w), wb(n.b.w2), n.id, n.id)); cnt[1] += 1
    def go(rg, t):
        n, path = t[1], t[2]; nm = '%s_%d_%s' % (rg, n.id, ''.join(map(str, path))); pl = '[' + ', '.join(map(str, reversed(path))) + ']'; R, lf, run, qd = PAR[rg]; base(n, t[0] == 'leaf'); ty = 'Ex (PtR (%s %s)) B%d U%d' % (R, pl, n.id, n.id)
        if t[0] == 'leaf' and getattr(t[3], 'k', 0) == 2:
            if ('T', n.id) not in done: done.add(('T', n.id)); w('def pt%d : PTS := %s\ntheorem ptab%d : PTab B%d U%d pt%d := ptab_of_aff %s pt%d (by decide +kernel)' % (n.id, PG.ptsl(n.pt), n.id, n.id, n.id, n.id, PG.ptwl(n.pt), n.id))
            w('theorem %s : %s := S0EY.leafPY ptab%d (PEx.run2 40 0x%x (by decide +kernel))' % (nm, ty, n.id, t[3].v | (1 << t[3].n))); cnt[0] += 1; return nm
        if t[0] == 'leaf' and getattr(t[3], 'k', 0): w('theorem %s : %s := S0EY.half%s %s (leaf%s P%d pre%d (MEx.run 40 0x%x (by decide +kernel)))' % (nm, ty, rg[0], 'true' if rg[1] == '1' else 'false', rg[0], n.id, n.id, t[3].v | (1 << t[3].n))); cnt[0] += 1; return nm
        if t[0] == 'leaf': w('theorem %s : %s := %s P%d pre%d (%s 40 0x%x (by decide +kernel))' % (nm, ty, lf, n.id, n.id, run, t[3].v | (1 << t[3].n))); cnt[0] += 1; return nm
        k = [go(rg, q) for q in t[3 if t[0] == 'quad' else 4]]
        if t[0] == 'quad': w('theorem %s : %s := %s (by decide +kernel) %s' % (nm, ty, qd, ' '.join(k))); return nm
        if n.id not in cuts:
            cuts.add(n.id); [base(q, False) for q in t[3][2]]; w('def T%d : T := %s\ntheorem ck%d : chk T%d B%d false U%d = true := by decide +kernel' % (n.id, t[3][1], n.id, n.id, n.id, n.id)); cnt[2] += 1
        w('theorem %s : %s := cutB T%d ck%d ⟨%s⟩' % (nm, ty, n.id, n.id, ', '.join('trivial' if q is None else k[q] for q in t[3][3]))); return nm
    base(root, True); nm = {rg: go(rg, merge(o[rg], cap)) for rg in ('L', 'N', 'M0', 'M1', 'F0', 'F1')}
    w('theorem rad : radOK P%d = true := by decide +kernel\n/-- no lead point over the base box has its root `u2` in the disc -/\ntheorem ex : Ex (PtR fun _ => True) B%d U%d := ex_pt P%d pre%d rad %s %s (S0EY.joinM %s %s) (S0EY.joinF %s %s)\n\nend %s\n' % (root.id, root.id, root.id, root.id, root.id, nm['L'], nm['N'], nm['M0'], nm['M1'], nm['F0'], nm['F1'], ns))
    if head: w('end\n\n#print axioms %s.ex\n' % ns)
    return '\n'.join(ls), dict(runs=cnt[0], bases=cnt[1], cuts=cnt[2])
