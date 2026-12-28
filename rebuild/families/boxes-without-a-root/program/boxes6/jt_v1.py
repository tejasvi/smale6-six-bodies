import sys, os, subprocess, math, time
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import joint_v2 as J2, joint_v3 as J3, joint_v4 as J4, aff_v1 as AF
from joint_v4 import *
from emit_joint_v4 import HEAD4, bdl, mhl, wal, dl, BF
class SrvT:
    def __init__(s, a=('0.03', '0.15', '0.12', '9', '5', '1', '200000')): s.p = subprocess.Popen([HERE + '/' + os.environ.get('YT', 'ys8'), *a], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, bufsize=1 << 16); s.k = {}; s.n = 0; s.calls = 0
    def close(s, n, kd, m, cx, cy, h, hm, cap):
        k = id(n)
        if k not in s.k: s.n += 1; s.k[k] = (s.n, n); t = n.b; s.p.stdin.write('T %d %s\n' % (s.n, ' '.join(str(v) for f in BF for v in getattr(t.B, f)) + ' %d %d %d %d' % (t.e0, t.l0, t.X0, t.Z0)))
        s.p.stdin.write('S %d %d %d %d %d %d %d %d\n' % (s.k[k][0], kd, m, cx, cy, h, hm, cap)); s.p.stdin.flush(); s.calls += 1; q = s.p.stdout.readline().split()
        return (Bits(int(q[3], 16), int(q[2])), int(q[1])) if q[0] == '1' else None
def _light(s, n, which, cx, cy, h, hm, bud):
    k = (id(n), which)
    if k not in s.k: s.n += 1; s.k[k] = (s.n, n); t = n.b; B = t.B if which == 0 else t.B2; s.p.stdin.write('T %d %s\n' % (s.n, ' '.join(str(v) for f in BF for v in getattr(B, f)) + ' %d %d %d %d' % (t.e0, t.l0, t.X0, t.Z0)))
    s.p.stdin.write('L %d %d %d %d %d %d\n' % (s.k[k][0], cx, cy, h, hm, bud)); s.p.stdin.flush(); s.calls += 1; q = s.p.stdout.readline().split()
    return (Bits(int(q[3], 16), int(q[2])), int(q[1])) if q[0] == '1' else None
SrvT.light = _light
LCS = os.environ.get('LCS', '1') == '1'
def lightC(which, al, bud):
    def close(node, cx, cy, h):
        if eout(0, P40, cx, cy, h): return Bits(1, 3), 1
        return SRV[0].light(node, which, cx, cy, h, max(int(al * node.ra * P40), 1 << 14), bud)
    return close
SRV = [None]
import pole_gen_v1 as PG
PLF = os.environ.get('PLF', '1') == '1'
def poleSqT(node, cx, cy, h):
    if not PLF or h > .13 * P40: return None
    T = getattr(node, 'pt', 0)
    if T == 0:
        T = None
        if abs(cen(node.b.B.b) - 1) < .16:
            try: T = PG.ptab(node.bx, node.u, cen(node.t.u))
            except Exception: T = None
        node.pt = T; node.sp = PG.spots(T) if T else ()
    if not T: return None
    v = complex(cx, cy) / P40
    if min(abs(v - q) for q in node.sp) > .15 + 1.5 * h / P40: return None
    return PG.squareP(T, node.b.l0, node.b.X0, cx, cy, h)
LRUN = 'run3' if 'run3' in open(HERE + '/emit_joint_v4.py').read() else 'run'
def nosep(b, cx, cy):
    v = complex(cx, cy) / P40
    if v == 0: return False
    q = 1 + cen(b.B.nu) * (1 - 1 / v ** 3)
    if q == 0: return True
    r = q ** (1 / 3); w = cmath.exp(2j * math.pi / 3); return abs(r - 1) > .7 or abs(w * r - 1) < .9 or abs(w * w * r - 1) < .9
def closersT(al, cap, wl, hh, hra):
    mid = midH(.3, hh, hra); mid0 = midH(.3, 0, 0, probe=False)
    def reg(kd, m):
        def close(node, cx, cy, h):
            b = node.b; l, H = (b.l0, b.X0) if m else (0, b.Z0)
            if eout(l, H, cx, cy, h): return Bits(1, 3), 1, 'Y'
            if m:
                w = rsquare(b, cx, cy, h)
                if w is not None: return w, 8, 'R'
            ax = max(math.hypot(cx, cy), .2 * P40) if m else max(math.hypot(cx, cy), .1 * H); o = SRV[0].close(node, kd, 1 if m else 0, cx, cy, h, max(int(al * node.ra * ax), 1 << 12), cap)
            if o: return o[0], o[1], 'Y'
            if m:
                o = poleSqT(node, cx, cy, h)
                if o: return o[0], o[1], 'P'
            if m and h <= .2 * ax and nosep(b, cx, cy):
                o = mid0(node, cx, cy, h)
                if o: return o[0], wl * o[1], o[2]
            if m and hh and h <= hh * P40 and node.ra <= hra:
                o = mid(node, cx, cy, h)
                if o: return o[0], wl * o[1], o[2]
            return None
        return close
    return reg(0, True), reg(1, True), reg(0, False), reg(1, False)
def cellT(bx, U, e0, X0, al=.12, be=1.0, cap=300, al1=.6, be1=1.5, lim=60000, ramax=.5, hh=0, hra=.05, near=None, wl=15, maxcost=None, all_=.3, budl=6000):
    if SRV[0] is None or SRV[0].n > 20000: SRV[0] = SrvT()
    Node4.n = 0; J4.MC.clear(); J3.HINT.clear(); J3.WT.clear(); J2.LIM[0] = 0; J2.LIM[1] = lim
    try: t = AF.atab(bx, U, near)
    except NoTab as e: return None, 'no table ' + str(e)
    tradii(t, int(e0 * P40), (int(X0 * 65536) << 24))
    if not t.ok: return None, 'radii'
    root = Node4(bx, U, (t.e0, t.l0, t.X0, t.Z0), near); _, _, L, L2 = closers(al1); M0, M1, F0, F1 = closersT(al, cap, wl, hh, hra); out = {}
    if root.ra > ramax: return None, 'pre'
    wg = lambda f: (lambda n, cx, cy, h: (lambda o: o and (o[0], o[1] * wl))(f(n, cx, cy, h)))
    if LCS: L, L2 = lightC(0, all_, budl), lightC(1, all_, budl); wg = lambda f: f
    cxm = lambda n, cx, cy, h: h > max(be * n.ra * max(math.hypot(cx, cy), .2 * P40), 1 << 18); cxl = lambda n, cx, cy, h: h > max(be1 * n.ra * P40, 1 << 18); cxf = lambda n, cx, cy, h: h > max(be * n.ra * n.b.Z0, 1 << 16); tot = 0
    try:
        for nm, cl, cx, H in (('F1', F1, cxf, root.b.Z0), ('F0', F0, cxf, root.b.Z0), ('M1', M1, cxm, root.b.X0), ('L', wg(L), cxl, P40), ('N', wg(L2), cxl, P40), ('M0', M0, cxm, root.b.X0)):
            out[nm] = solve5(root, cl, cx, 0, 0, H, [], nm); out[nm + 'c'] = cost(out[nm]); tot += out[nm + 'c']
            if maxcost and tot > maxcost: return None, 'cost above %d at %s: %s' % (maxcost, nm, {k: v for k, v in out.items() if k.endswith('c')})
    except Stop as e: return None, '%s %s after %s' % (nm, e, {k: v for k, v in out.items() if k.endswith('c')})
    S = set(); [nodesof(out[k], S) for k in ('L', 'N', 'M0', 'M1', 'F0', 'F1')]; out['nodes'] = tot; out['tries'] = J2.LIM[0]; out['bases'] = len(S); out['root'] = root; return out, ''
def mergeT(t, cap):
    if t[0] == 'leaf': return t
    if t[0] == 'quad':
        k = [mergeT(q, cap) for q in t[3]]; kd = lambda q: q[5] if len(q) > 5 else ''
        if all(q[0] == 'leaf' and q[1] is t[1] and kd(q) not in ('R', 'H') for q in k) and len({kd(q) for q in k if not (q[3].v == 1 and q[3].n == 3)}) < 2 and sum(q[4] for q in k) < cap:
            o = Bits(7, 3)
            for q in k: o.app(q[3])
            c = [kd(q) for q in k if not (q[3].v == 1 and q[3].n == 3)] or [kd(k[0])]; return ('leaf', t[1], t[2], o, 1 + sum(q[4] for q in k)) + ((c[0],) if c[0] else ())
        return ('quad', t[1], t[2], k)
    return ('cut', t[1], t[2], t[3], [mergeT(q, cap) for q in t[4]])
def emitT(ns, o, cap=1500, head=True):
    root = o['root']; ls = []; w = ls.append; done = set(); cuts = {}; cnt = dict(runs=0, bases=0, cuts=0, other=0)
    if head: w(HEAD4.replace('import S0EA.LeafV1\n', 'import S0EY.TabV1\nimport S0EY.KapV1\nimport S0EY.NodeGV1\nimport S0EY.PoleKV1\nimport S0EY.PoleEV2\n').replace('emit_joint_v4.py (s0ePlace1)', 'jt_v1.py (s0ePlace2), middle and far region in the third form (S0EY)'))
    b = root.b; w('namespace %s\n\nopen S0EX CSFR S0EJ S0EH S0EA S0EY\n' % ns); w('def e0 : Nat := %d\ndef l0 : Nat := %d\ndef X0 : Nat := %d\ndef Z0 : Nat := %d\ndef U0 : D := %s' % (b.e0, b.l0, b.X0, b.Z0, dl(root.u)))
    def base(n, run):
        if ('B', n.id) not in done: done.add(('B', n.id)); w('def B%d : BX := ⟨%s⟩' % (n.id, ', '.join(z(q) for q in n.bx)))
        if run and ('P', n.id) not in done:
            done.add(('P', n.id)); w("def t%d : TB := ⟨%s, %s, %s⟩\ntheorem tab%d : Tab B%d U0 t%d.B t%d.B' t%d.W := %s %s t%d (by decide +kernel)" % (n.id, bdl(n.t.B), bdl(n.t.B2), mhl(n.t.W), n.id, n.id, n.id, n.id, n.id, 'S0EY.tab_of_affw' if getattr(n.t, 'wk', None) else 'tab_of_aff', wal(n.t.wit) + (' \u27e8%s\u27e9' % ', '.join(map(str, n.t.wk)) if getattr(n.t, 'wk', None) else ''), n.id)); cnt['bases'] += 1
    REG = {'L': 'RL e0 1099511627776 %s', 'N': "RL' e0 1099511627776 %s", 'M0': 'S0EY.HR false (RN l0 e0 X0 X0 %s)', 'M1': 'S0EY.HR true (RN l0 e0 X0 X0 %s)', 'F0': 'S0EY.HR false (RF Z0 Z0 %s)', 'F1': 'S0EY.HR true (RF Z0 Z0 %s)'}; QD = {'L': 'quadL', 'N': "quadL'", 'M0': 'S0EY.quadT', 'M1': 'S0EY.quadT', 'F0': 'S0EY.quadTF', 'F1': 'S0EY.quadTF'}
    def leaf(rg, t):
        n = t[1]; kd = t[5] if len(t) > 5 else ''; hx = '' if kd == 'R' else '0x%x' % (t[3].v | (1 << t[3].n)); d = '(by decide +kernel)'; b_ = 'true' if rg[1:] == '1' else 'false'
        if rg == 'L': return 'S0EA.leafL tab%d (LEx.%s 40 %s %s)' % (n.id, LRUN, hx, d)
        if rg == 'N': return "S0EA.leafL' tab%d (LEx.%s 40 %s %s)" % (n.id, LRUN, hx, d)
        if kd == 'R': cnt['other'] += 1; return 'S0EY.halfT %s (S0EA.leafR tab%d 0x%x %s)' % (b_, n.id, t[3], d)
        if kd == 'H': cnt['other'] += 1; return 'S0EY.halfT %s (S0EA.leafH tab%d (HEx.run 40 %s %s))' % (b_, n.id, hx, d)
        if kd == 'P':
            if ('T', n.id) not in done: done.add(('T', n.id)); w('def pt%d : PTS := %s\ntheorem ptab%d : PTab B%d U0 pt%d := ptab_of_aff %s pt%d (by decide +kernel)' % (n.id, PG.ptsl(n.pt), n.id, n.id, n.id, PG.ptwl(n.pt), n.id))
            return 'S0EY.leafPT ptab%d (PEx.run2 40 %s %s)' % (n.id, hx, d)
        if kd == 'M': cnt['other'] += 1; return 'S0EY.halfT %s (S0EA.leafM tab%d (MEx.run 40 %s %s))' % (b_, n.id, hx, d)
        return '%s tab%d (S0EY.YEx.grun 40 %s %s)' % ('S0EY.leafT' if rg[0] == 'M' else 'S0EY.leafTF', n.id, hx, d)
    def go(rg, t):
        n, path = t[1], t[2]; nm = '%s_%d_%s' % (rg, n.id, ''.join(map(str, path))); pl = '[' + ', '.join(map(str, reversed(path))) + ']'; base(n, t[0] == 'leaf'); ty = 'Ex (PtR (%s)) B%d U0' % (REG[rg] % pl, n.id)
        if t[0] == 'leaf': w('theorem %s : %s := %s' % (nm, ty, leaf(rg, t))); cnt['runs'] += 1; return nm
        k = [go(rg, q) for q in t[3 if t[0] == 'quad' else 4]]
        if t[0] == 'quad': w('theorem %s : %s := %s (by decide +kernel) %s' % (nm, ty, QD[rg], ' '.join(k))); return nm
        c = t[3]; key = (n.id, c[1])
        if key not in cuts: cuts[key] = '%d_%d' % (n.id, len([x for x in cuts if x[0] == n.id])); [base(q, False) for q in c[2]]; w('def T%s : T := %s\ntheorem ck%s : chk T%s B%d false U0 = true := by decide +kernel' % (cuts[key], c[1], cuts[key], cuts[key], n.id)); cnt['cuts'] += 1
        w('theorem %s : %s := cutB T%s ck%s ⟨%s⟩' % (nm, ty, cuts[key], cuts[key], ', '.join('trivial' if q is None else k[q] for q in c[3]))); return nm
    base(root, True); nm = {rg: go(rg, mergeT(o[rg], cap if rg not in 'LN' else 15 * 60)) for rg in ('L', 'N', 'M0', 'M1', 'F0', 'F1')}
    w('theorem rad : radT t%d.B e0 l0 X0 Z0 = true := by decide +kernel\n/-- no lead point over the base box has its root `u2` in the disc -/\ntheorem ex : Ex (PtR fun _ => True) B%d U0 := ex_tab tab%d rad %s %s (S0EY.joinT %s %s) (S0EY.joinT %s %s)\n\nend %s\n' % (root.id, root.id, root.id, nm['L'], nm['N'], nm['M0'], nm['M1'], nm['F0'], nm['F1'], ns))
    if head: w('end\n\n#print axioms %s.ex\n' % ns)
    return '\n'.join(ls), cnt
