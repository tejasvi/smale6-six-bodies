#!/usr/bin/env python3
"""data for the light T1 check FFarGap1.T1Disc.chk (four mass intervals + six discs), by an exact whole-number copy of the check.
Input: JSON lines {"id", "ml": [4], "mh": [4], "cr": [6], "ci": [6], "r": [6]} (whole numbers; body 0 has mass 1; order of the pairs 01 02 03 12 13 23), the same as for disc_emit_v2.py.
Per line, in this order: one dominating body (d = 3 2 1 0) by absolute values; the same with the exact root condition for the bodies that need it; two dominating bodies (heavy d, special a).
Output: one Lean module that imports ONLY FFarGap1.T1DiscDefsV1: data D0 D1 .., the list `all`, and ONE theorem  all_ok : all.all chk = true  (decide +kernel).  T1P then follows from
FFarGap1.T1Disc.t1P_of_all (module FFarGap1.T1DiscV1) and your lemma InDisc for each tube.
Library use: solve(rec) -> dict or None (reasons in rec['why']); check(sol) = the Lean check.
usage: python3 -I -B disc_emit_v3.py IN.jsonl LEANMODULE OUT.lean [PER]        (prints one line per id; PER > 0: several modules LEANMODULE_0000, .. with PER data each, OUT.lean is then a folder)"""
import sys, json, math, os
sys.dont_write_bytecode = True
sys.path[:0] = [os.path.dirname(os.path.abspath(__file__))]
from phi_mirror_v1 import PSI, SIG
T = 1 << 64; K8, K6 = 1 << 128, 1 << 256; isq = math.isqrt


def cen(R, l):
    a = b = e = 0; ml, mh, cr, ci, r = R['ml'], R['mh'], R['cr'], R['ci'], R['r']
    for co, x, y, q in l:
        lo, hi = ml[x] * ml[y], mh[x] * mh[y]; P, p = lo + hi, max(0, hi - lo); a += co * P * cr[q]; b += co * P * ci[q]; e += abs(co) * (P * r[q] + p * (abs(cr[q]) + abs(ci[q]) + r[q]))
    return a, b, e


def low(z): return isq(z[0] ** 2 + z[1] ** 2) - z[2]          # may be <= 0
def ceil_sqrt(n): s = isq(n); return s if s * s == n else s + 1
def upp(z): return ceil_sqrt(z[0] ** 2 + z[1] ** 2) + z[2]


def lin(z, ud):
    """condition by absolute values: (C, mode, lo, up, v) or None"""
    S, A, B = z; L, U = low(A), upp(S)
    if L <= 0: return None
    c2 = (U / L + math.sqrt((U / L) ** 2 + 4 * ud / L)) / 2; C = int(math.sqrt(c2) * 1.0001 * T) + 2
    return (C, 0, L, U, 0) if U * C * C * K8 + ud * K6 < C ** 4 * L else None


def vec(z, C):
    """(square of the norm at the centre, error) of the vector of the exact root condition"""
    (SR, SI, eS), (AR, A_im, eA), (BR, BI, eB) = z; c4 = C ** 4; s, a, b = abs(SR) + abs(SI) + eS, abs(AR) + abs(A_im), abs(BR) + abs(BI)
    return (c4 * (SR * AR + SI * A_im) - K6 * (SR * BR + SI * BI)) ** 2 + (c4 * (SI * AR - SR * A_im) - K6 * (SR * BI - SI * BR)) ** 2, c4 * (s * eA + a * eS) + K6 * (s * eB + b * eS)


def sch(z, ud, C0):
    """exact root condition with the smallest multiplier (bisection), or None"""
    L = low(z[1])
    if L <= 0: return None
    def ok(C): n, e = vec(z, C); V = ceil_sqrt(n) + e; return V if V * C * C * K8 + ud * ud * (K6 * K6) < C ** 8 * L * L else None
    hi = C0 if C0 else T
    for _ in range(24):
        if ok(hi): break
        hi = hi * 5 // 4
    else: return None
    lo = hi // 8
    for _ in range(26):
        m = (lo + hi) // 2
        if ok(m): hi = m
        else: lo = m
    C = hi + hi // 20000 + 1; V = ok(C)
    if not V: C = hi; V = ok(C)
    return (C, 1, L, 0, V)


def solve(R):
    """dict (all fields of Dat, value, how) or None"""
    why = []; zp = [cen(R, PSI[k]) for k in range(4)]; room = lambda d: R['ml'][d] * T
    def make(d, B, ks, a=4, ls=0, ua=0, C1=0, C2=0, value=0):
        g = lambda i: [B[k][i] if k in ks else 0 for k in range(4)]; up = g(3); up[d] = upp(zp[d])
        return dict({x: R[x] for x in ('id', 'ml', 'mh', 'cr', 'ci', 'r') if x in R}, d=d, a=a, c=g(0), md=g(1), lo=g(2), up=up, v=g(4), ls=ls, ua=ua, C1=C1, C2=C2, value=value)
    two = []
    for d in (3, 2, 1, 0):
        if R['ml'][d] <= 0: why.append('d%d mass from 0' % d); continue      
        ud = upp(zp[d]); ks = [k for k in range(4) if k != d]; z = {k: (cen(R, SIG[(k, d)]), zp[k], zp[d]) for k in ks}; B = {k: lin(z[k], ud) for k in ks}; done = set()
        val = lambda S: sum(R['mh'][k] * B[k][0] for k in S)
        def sharpen(k):
            if k not in done:
                done.add(k); s = sch(z[k], ud, B[k][0] if B[k] else None)
                if s and (B[k] is None or s[0] < B[k][0]): B[k] = s
        for k in sorted(ks, key=lambda k: -(R['mh'][k] * B[k][0]) if B[k] else -math.inf):
            if all(B.values()) and val(ks) < room(d): break
            sharpen(k)
        if all(B.values()):
            if val(ks) < room(d): return make(d, B, ks, value=val(ks) / room(d))
            why.append('d%d one body %.3g' % (d, val(ks) / room(d)))
        else: why.append('d%d no bound for body %s' % (d, [k for k in ks if not B[k]]))
        two.append((d, ks, z, B, ud))
    for d, ks, z, B, ud in two:
        for a in ks:
            o = [k for k in ks if k != a]
            if not all(B[k] for k in o): continue
            S = sum(R['mh'][k] * B[k][0] for k in o); ls, ua = low(z[a][0]), upp(zp[a])
            if ls <= 0 or S >= room(d) or R['ml'][a] == 0: continue
            x, y = ls / ua, ud / ua; q = x * x - 4 * y
            if q <= 0: why.append('d%d a%d roots not apart' % (d, a)); continue
            t1, t2 = (x - math.sqrt(q)) / 2 * 1.0001, (x + math.sqrt(q)) / 2 * .9999; c1, c2 = math.sqrt(t1), math.sqrt(t2); C1m = (room(d) - S - 1) // R['mh'][a]; C2m = (R['mh'][d] * T + S) // R['ml'][a] + 1
            C1, C2 = min(C1m, int(c2 * T)), max(C2m, int(c1 * T) + 1); C1 = min(C1, C2); s = make(d, B, o, a=a, ls=ls, ua=ua, C1=C1, C2=C2, value=max(c1 * T / max(C1m, 1), C2m / (c2 * T)))
            if check(s): return s
            why.append('d%d a%d two bodies %.3g' % (d, a, s['value']))
    R['why'] = '; '.join(why); return None


def check(s):
    """exact copy of FFarGap1.T1Disc.chk"""
    d, a = s['d'], s['a']; ud = s['up'][d]; Z = {}
    def z(l):
        if id(l) not in Z: Z[id(l)] = cen(s, l)
        return Z[id(l)]
    def lowOk(l, L): x, y, e = z(l); return (L + e) ** 2 <= x * x + y * y
    def upOk(l, U): x, y, e = z(l); return e <= U and x * x + y * y <= (U - e) ** 2
    def body(k):
        if k in (d, a): return True
        c, L = s['c'][k], s['lo'][k]
        if s['md'][k] == 0: return lowOk(PSI[k], L) and upOk(SIG[(k, d)], s['up'][k]) and s['up'][k] * c * c * K8 + ud * K6 < c ** 4 * L
        n, e = vec((z(SIG[(k, d)]), z(PSI[k]), z(PSI[d])), c); V = s['v'][k]
        return lowOk(PSI[k], L) and e <= V and n <= (V - e) ** 2 and V * c * c * K8 + ud * ud * (K6 * K6) < c ** 8 * L * L
    if not (d < 4 and upOk(PSI[d], ud) and all(body(k) for k in range(4))): return False
    S = sum(s['mh'][k] * s['c'][k] for k in range(4) if k not in (a, d))
    if a >= 4: return S < s['ml'][d] * T
    C1, C2 = s['C1'], s['C2']; side = lambda C: C ** 4 * s['ua'] + ud * K6 < C * C * K8 * s['ls']
    return a != d and C2 > 0 and C1 <= C2 and lowOk(SIG[(a, d)], s['ls']) and upOk(PSI[a], s['ua']) and side(C1) and side(C2) and s['mh'][a] * C1 + S < s['ml'][d] * T and s['mh'][d] * T + S < s['ml'][a] * C2


def dat(s, name):
    L = lambda l: '[' + ', '.join('(%d)' % x if x < 0 else '%d' % x for x in l) + ']'
    return 'noncomputable def %s : Dat where\n' % name + ''.join('  %s := %s\n' % (k, L(s[k]) if isinstance(s[k], list) else s[k]) for k in ('ml', 'mh', 'cr', 'ci', 'r', 'd', 'a', 'c', 'md', 'lo', 'up', 'v', 'ls', 'ua', 'C1', 'C2')) + '\n'


def module(sols, mod):
    o = 'import FFarGap1.T1DiscDefsV1\n\nset_option autoImplicit false\n\nnamespace %s\n\nopen FFarGap1.T1Disc\n\n' % mod
    for i, s in enumerate(sols): o += '/-- %s -/\n' % s.get('id', i) + dat(s, 'D%d' % i)
    return o + 'noncomputable def all : List Dat := [%s]\n\nset_option profiler true in\ntheorem all_ok : all.all chk = true := by decide +kernel\n\nend %s\n\n#print axioms %s.all_ok\n' % (', '.join('D%d' % i for i in range(len(sols))), mod, mod)


how = lambda s: ('one body %d' % s['d'] if s['a'] >= 4 else 'two bodies %d and %d' % (s['d'], s['a'])) + (', exact root for %s' % [k for k in range(4) if s['md'][k]] if any(s['md']) else '')
if __name__ == '__main__':
    fi, mod, fo = sys.argv[1:4]; per = int(sys.argv[4]) if len(sys.argv) > 4 else 0; ok = []; n = 0
    for l in open(fi):
        if not l.strip() or l[0] == '#': continue
        R = json.loads(l); n += 1; s = solve(R)
        if s is None: print('%s: NOT ACCEPTED (%s)' % (R['id'], R.get('why'))); continue
        assert check(s); ok.append(s); print('%s: %s, value %.4g' % (R['id'], how(s), s['value']))
    if per:
        os.makedirs(fo, exist_ok=True)
        for i in range(0, len(ok), per): m = '%s_%04d' % (mod, i // per); open(os.path.join(fo, m.split('.')[-1] + '.lean'), 'w').write(module(ok[i:i + per], m))
    else: open(fo, 'w').write(module(ok, mod))
    print('%d of %d accepted: absolute values only %d, exact root %d, two bodies %d; largest value %.4g' % (len(ok), n, sum(s['a'] >= 4 and not any(s['md']) for s in ok), sum(s['a'] >= 4 and any(s['md']) for s in ok), sum(s['a'] < 4 for s in ok), max([s['value'] for s in ok] or [0])))
