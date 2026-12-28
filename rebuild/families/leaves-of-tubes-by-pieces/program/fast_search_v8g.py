import sys, os, math, re
sys.dont_write_bytecode = True
import numpy as np, hkill_emit_v8g as S
NM = [None] + [(n, rf) for n in S.NAMES for rf in (0, 1) if (n, rf) != ('n123', 0)]; OW = dict(W=1, X=0)


class Box:
    def __init__(o, c):
        o.c = c; o.m = None; o.sub = {}; o.res = {}; o.why = ''; o.runs = 0
        for s_, n0 in S.starts(c):
            try: m = S.CB[n0](c)
            except ValueError as x: o.why += ' %s: %s' % (n0, x); continue
            if m.ok: o.m = m; break
            o.why += ' %s: %s' % (n0, m.why)
        if o.m is not None: o.m.raw = S.Kill1.floats13(o.m, o.m.xs, S.PMA)
    def list(o, s, nm):

        if nm is None: return o.m, s
        if nm not in o.sub:
            try: k = S.SubB(o.m, *nm); o.sub[nm] = k if k.ok else None
            except Exception: o.sub[nm] = None
        return o.sub[nm], 'X' if nm[1] == OW[s] else 'W'
    def exact(o, s, cand):

        if (s, cand) in o.res: return o.res[s, cand]
        kind, nm, b = cand; k, sd = o.list(s, nm); r = (30., None); o.runs += 1
        try:
            if k is not None and S.V3.exact(k):
                if kind == 'T': n, d = k.t1(sd, b); r = (n if d is None else min(n, .9999), d)
                else:
                    if None in [k.rb(sd, 'R', i) for i in range(3)]: r = (20., None)
                    else:
                        q = k.tri(sd, 1) if kind == 'tri' else k.hmod(sd, dict(mod=0, mod1=1, piv=2)[kind]); w = q.get('why', ''); g = re.match(r'(G|rows|number) ([0-9.]+)', w)
                        n = q['num'] if 'num' in q else 1 + float(g.group(2)) if g else 1.5 + min(5., q['need'] / max(q['have'], 1e-30)) if q.get('need') is not None else 12.
                        r = (min(n, .9999), q['dat']) if q['kill'] else (max(n, 1.0001), None)
        except (ValueError, OverflowError, FloatingPointError, ZeroDivisionError): r = (25., None)
        o.res[s, cand] = r; return r
    def order(o, s):

        T, H, Q, R = [], [], [], []
        for nm in NM:
            k, sd = o.list(s, nm)
            if k is None: continue
            try:
                T += [(k.fT(sd, b), ('T', nm, b)) for b in (3, 1)]; h = k.fmod(sd); H.append((h, ('mod', nm, 0)))
            except Exception: continue
        T = sorted((x for x in T if x[0] < .999), key=lambda x: x[0]); H = sorted((x for x in H if x[0] < .97), key=lambda x: x[0]); return T, H
    def more(o, s):
        Q, R = [], []
        for nm in NM:
            k, sd = o.list(s, nm)
            if k is None: continue
            try: Q.append((S.fpiv(k, sd), ('piv', nm, 0))); t = k.ftri(sd); R.append((1 - t, ('tri', nm, 0)))
            except Exception: continue
        return sorted((x for x in Q if x[0] < .9), key=lambda x: x[0])[:2], sorted((x for x in R if x[0] < 1 - S.SEP), key=lambda x: x[0])[:1]
    def side(o, s, hints=(), full=True):

        best = (99., None, None)
        def tr(c):
            nonlocal best
            n, d = o.exact(s, c)
            if n < best[0]: best = (n, c, d)
            return d is not None
        for c in hints:
            if tr(c): return best
        if not full: return best
        T, H = o.order(s)
        for _, c in T[:3]:
            if tr(c): return best
        for _, c in H[:4]:
            if tr(c): return best
            if o.res[s, c][0] < 1.4 and tr(('mod1',) + c[1:]): return best
        if best[0] > 1.0:
            Q, R = o.more(s)
            for _, c in Q + R:
                if tr(c): return best
        return best
    def pack(o, r):

        d = dict(kill=all(r[s][2] is not None for s in 'XW'), why=o.why, X='', W='', k=o.m, n0=o.m.NB, rd=o.m.rd)
        for s in 'XW':
            n, c, x = r[s]
            if x is None: continue
            kind, nm, b = c; u = 'T%d' % b if kind == 'T' else kind; k, _ = o.list(s, nm); d[s] = u if nm is None else '%s%d:%s' % (nm[0], nm[1], u); d['d' + s] = x if nm is None else dict(kind='ren', n=nm[0], rf=nm[1], q=k.q, pre=k.pre, mx=k.mx, st=k.st, bt=k.bt, S=x)
        return d
