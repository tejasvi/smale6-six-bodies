import subprocess, os, math
import joint_v3 as J3
from joint_v4 import *
import hoel_v1 as HO
BF_ = ('a', 'a1', 'a2', 'f', 'f1', 'nu', 'kap', 'ik', 'K', 'b', 'b2', 'qa', 'qb', 'qa3', 'qb3', 'am', 'bm', 'ab', 'nk')
PROGM = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'msrv')
class MServer:
    def __init__(s): s.p = subprocess.Popen([PROGM], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, bufsize=1 << 16); s.k = {}; s.n = 0
    def run(s, n, cx, cy, h, hm, cap, r5, rm):
        if id(n) not in s.k: s.k[id(n)] = (len(s.k) + 1, n); t = n.b; s.p.stdin.write('T %d %s\n' % (s.k[id(n)][0], ' '.join(str(v) for f in BF_ for v in getattr(t.B, f)) + ' %d %d %d %d' % (t.e0, t.l0, t.X0, t.Z0)))
        s.n += 1; s.p.stdin.write('M %d %d %d %d %d %d %d %d\n' % (s.k[id(n)][0], cx, cy, h, hm, cap, r5, rm)); s.p.stdin.flush(); q = s.p.stdout.readline().split()
        return (Bits(int(q[4], 16), int(q[3])), int(q[2]) + 1, 'M') if q and q[0] == '1' else None
    def close(s): s.p.stdin.close(); s.p.wait()
SRVM = [None]
def fresh():
    if SRVM[0]: SRVM[0].close()
    SRVM[0] = MServer()
def midC(al, hh, hra, probe=True):
    if SRVM[0] is None or len(SRVM[0].k) > 4000: fresh()
    rmh = ((5, .05), (6, .05), (5, .15), (6, .2))
    def close(node, cx, cy, h):
        b = node.b
        if eout(b.l0, b.X0, cx, cy, h): return Bits(1, 3), 1, 'M'
        if h > P40: return None
        if J3.qsm(b, cx, cy, h): return 0, 4, 'Q'
        w = J3.rsquare(b, cx, cy, h)
        if w is not None: return w, 1, 'R'
        ax = max(math.hypot(cx, cy), .2 * P40); hm = min(max(int(al * node.ra * ax), 1 << 16), h); big = h > P40 // 32
        o = SRVM[0].run(node, cx, cy, h, hm, 4000, 15000 if big else 120000, 20000 if big else 150000)
        if o: return o
        if h <= hh * P40 and node.ra <= hra:
            W = J3.mh(node); bad = set(); sm = h <= P40 // 50
            if not W.ok: return None
            for tok, rm in (((6, .05), (5, .05), (6, .2), (5, .15)) if sm else rmh):
                if tok in bad: continue
                try:
                    o = HO.hnode(b, W, cx, cy, h, hm, int(rm * P40), tok, h)
                    if o: return o[0], o[1], 'H'
                except J3.Fail: bad.add(tok)
            if probe and node.id >= 0:
                n = J3.shrunk(node)
                if n.pre and close(n, cx, cy, h) is not None: J3.HINT[(node.id, cx, cy, h)] = 'x%d' % (cx > 0)
        return None
    return close
