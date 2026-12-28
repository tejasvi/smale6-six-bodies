#!/usr/bin/env python3
"""kt43c_order_v6.py: as kt43c_twin_v2.py, with several orders of collecting the terms, and a reader for Lean record files (not used here)."""
import sys
import os
import json

sys.dont_write_bytecode = True
EXT = __import__('os').path.dirname(__import__('os').path.abspath(__file__))
sys.path.insert(0, EXT)
import gk_tm2_v1 as T2  # noqa: E402
GA = T2.GA

SC = 1 << 80
K = 3
PAIRS = [(s, t) for t in range(K) for s in range(t + 1)]
CKEYS = [(u, s, t) for u in range(K) for (s, t) in PAIRS]
DKEYS = [(u, v, s, t) for u in range(K) for v in range(K) for (s, t) in PAIRS]


def cdiv(a, b):
    return -((-a) // b)


class T4:
    __slots__ = ("c", "l", "Q", "C", "D", "e")

    def __init__(self, c, l, Q, C, D, e):
        self.c, self.l, self.Q, self.C, self.D, self.e = c, list(l), dict(Q), dict(C), dict(D), e


def zQ():
    return {p: 0 for p in PAIRS}


def t4const(x):
    return T4(x, [0] * K, zQ(), {k: 0 for k in CKEYS}, {k: 0 for k in DKEYS}, 0)


def t4ofTM2(c, l, Q, e):
    return T4(c, l, Q, {k: 0 for k in CKEYS}, {k: 0 for k in DKEYS}, e)


def t4add(a, b):
    return T4(a.c + b.c, [a.l[t] + b.l[t] for t in range(K)], {p: a.Q[p] + b.Q[p] for p in PAIRS},
              {k: a.C[k] + b.C[k] for k in CKEYS}, {k: a.D[k] + b.D[k] for k in DKEYS}, a.e + b.e)


def t4neg(a):
    return T4(-a.c, [-x for x in a.l], {p: -a.Q[p] for p in PAIRS}, {k: -a.C[k] for k in CKEYS}, {k: -a.D[k] for k in DKEYS}, a.e)


def linmag(l, h):
    return sum(abs(l[t]) * h[t] for t in range(K))


def qmagF(f, h):
    return sum(sum(abs(f(s, t)) * h[s] for s in range(t + 1)) * h[t] for t in range(K))


def cmag(C, h):
    return sum(h[u] * qmagF(lambda s, t, u=u: C[(u, s, t)], h) for u in range(K))


def dmag(D, h):
    return sum(h[u] * sum(h[v] * qmagF(lambda s, t, u=u, v=v: D[(u, v, s, t)], h) for v in range(K)) for u in range(K))


def hsum(h):
    return sum(cdiv(h[t], SC) + 1 for t in range(K))


def qsum(h):
    return sum(sum(cdiv(h[s] * h[t], SC * SC) + 1 for s in range(t + 1)) for t in range(K))


def csum(h):
    return cdiv(sum(h[:K]) * qsum(h), SC)


def dsum(h):
    return cdiv(sum(h[:K]) * sum(h[:K]) * qsum(h), SC * SC)


def t4la(a, h):
    return cdiv(linmag(a.l, h), SC)


def t4qa(a, h):
    return cdiv(qmagF(lambda s, t: a.Q[(s, t)], h), SC * SC)


def t4ca(a, h):
    return cdiv(cmag(a.C, h), SC ** 3)


def t4da(a, h):
    return cdiv(dmag(a.D, h), SC ** 4)


def t4M(a, h):
    return t4la(a, h) + t4qa(a, h) + t4ca(a, h) + t4da(a, h)


def t4mag(a, h):
    return abs(a.c) + t4M(a, h) + a.e


def lprod(la, lb, s, t):
    return la[s] * lb[t] if s == t else la[s] * lb[t] + la[t] * lb[s]


def t4mul(a, b, h):
    c = (a.c * b.c) // SC
    l = [(a.c * b.l[t] + b.c * a.l[t]) // SC for t in range(K)]
    Q = {(s, t): (a.c * b.Q[(s, t)] + b.c * a.Q[(s, t)] + lprod(a.l, b.l, s, t)) // SC for (s, t) in PAIRS}
    C = {(u, s, t): (a.c * b.C[(u, s, t)] + b.c * a.C[(u, s, t)] + a.l[u] * b.Q[(s, t)] + b.l[u] * a.Q[(s, t)]) // SC
         for (u, s, t) in CKEYS}
    D = {(u, v, s, t): (a.c * b.D[(u, v, s, t)] + b.c * a.D[(u, v, s, t)] + a.l[u] * b.C[(v, s, t)] + b.l[u] * a.C[(v, s, t)]
                        + (a.Q[(u, v)] * b.Q[(s, t)] if u <= v else 0)) // SC for (u, v, s, t) in DKEYS}
    la, qa, ca = t4la(a, h), t4qa(a, h), t4ca(a, h)
    lb, qb, cb = t4la(b, h), t4qa(b, h), t4ca(b, h)
    e = (cdiv(abs(a.c) * b.e + abs(b.c) * a.e + (t4M(a, h) + a.e) * (t4M(b, h) + b.e) -
              (la * lb + la * qb + la * cb + qa * lb + qa * qb + ca * lb), SC)
         + 1 + hsum(h) + qsum(h) + csum(h) + dsum(h))
    return T4(c, l, Q, C, D, e)


def t4canon(a):
    C2 = {k: 0 for k in CKEYS}
    for k, v in a.C.items():
        C2[tuple(sorted(k))] += v
    D2 = {k: 0 for k in DKEYS}
    for k, v in a.D.items():
        D2[tuple(sorted(k))] += v
    return T4(a.c, a.l, a.Q, C2, D2, a.e)


def c4mul(z, w, h, canon):
    re = t4add(t4mul(z[0], w[0], h), t4neg(t4mul(z[1], w[1], h)))
    im = t4add(t4mul(z[0], w[1], h), t4mul(z[1], w[0], h))
    return (t4canon(re), t4canon(im)) if canon else (re, im)


def c4eval(e, env, h, memo, canon):
    key = id(e)
    if key in memo:
        return memo[key][1]
    op = e[0]
    if op == 'cst':
        r = (t4const(int(e[1])), t4const(int(e[2])))
    elif op == 'var':
        r = env(e[1])
    elif op in ('add', 'sub', 'mul'):
        a, b = c4eval(e[1], env, h, memo, canon), c4eval(e[2], env, h, memo, canon)
        if op == 'add':
            r = (t4add(a[0], b[0]), t4add(a[1], b[1]))
        elif op == 'sub':
            r = (t4add(a[0], t4neg(b[0])), t4add(a[1], t4neg(b[1])))
        else:
            r = c4mul(a, b, h, canon)
    elif op == 'neg':
        a = c4eval(e[1], env, h, memo, canon)
        r = (t4neg(a[0]), t4neg(a[1]))
    elif op == 'conj':
        a = c4eval(e[1], env, h, memo, canon)
        r = (a[0], t4neg(a[1]))
    else:
        raise ValueError(op)
    memo[key] = (e, r)
    return r


def tup(t):
    return tuple(tup(x) if isinstance(x, list) else x for x in t)


def sh3q(t, Q):
    if t[0] == 'var':
        return t if t[1] < 3 else ('add', ('var', t[1]), Q[t[1] - 3])
    if t[0] == 'cst':
        return t
    return (t[0],) + tuple(sh3q(x, Q) for x in t[1:])


def d3_of(R):
    D4 = R['D']
    assert D4['k'] == 4 and D4['h'][3] == 0 and D4['pc'][3] == 0
    tp = R['meta']['trees3']
    T = json.load(open(tp))
    kind = T['kinds'][R['meta']['key']]
    Q = [tup(q) for q in R['Q']]
    n = D4['n']
    F = [sh3q(tup(r), Q) for r in kind['rows']]
    D3 = {'k': 3, 'n': n, 'F': F, 'pc': D4['pc'][:3], 'h': D4['h'][:3], 'cR': D4['cR'], 'cI': D4['cI'],
          'V': [row[:3] for row in D4['V']], 'rR': D4['rR'], 'rI': D4['rI'], 'Y': D4['Y'], 'Y1': D4['Y1'][:3]}
    kill = sh3q(tup(kind['kills'][R['kill']]), Q) if R.get('kill') else None
    return D3, kill


def envC4(D, t):
    n = D['n']
    if t < K:
        return (t4ofTM2(D['pc'][t], [SC if s == t else 0 for s in range(K)], zQ(), 0), t4const(0))
    if t < K + n:
        j = t - K
        return (t4ofTM2(D['cR'][j], D['V'][j][:K], zQ(), 0), t4ofTM2(D['cI'][j], D['V'][n + j][:K], zQ(), 0))
    return (t4const(0), t4const(0))


def envX4(D, t):
    n = D['n']
    if t < K:
        return (t4ofTM2(D['pc'][t], [SC if s == t else 0 for s in range(K)], zQ(), 0), t4const(0))
    if t < K + n:
        j = t - K
        return (t4ofTM2(D['cR'][j], D['V'][j][:K], zQ(), D['rR'][j]), t4ofTM2(D['cI'][j], D['V'][n + j][:K], zQ(), D['rI'][j]))
    return (t4const(0), t4const(0))


def rowq(D, Mm, canon, rows_canon=None):
    n, h = D['n'], list(D['h'])
    memo = {}
    rc = canon if rows_canon is None else rows_canon
    R = [c4eval(f, lambda t: envC4(D, t), h, memo, rc) for f in D['F']]
    frv = [R[a][0] if a < n else R[a - n][1] for a in range(2 * n)]
    r = list(D['rR']) + list(D['rI'])
    out = []
    for a in range(2 * n):
        acc = t4const(0)
        for c in range(2 * n):
            y = t4ofTM2(D['Y'][a][c], [D['Y1'][t][a][c] for t in range(K)], zQ(), 0)
            acc = t4add(acc, t4mul(y, frv[c], h))
        if canon:
            acc = t4canon(acc)
        out.append(t4mag(acc, h) * SC + sum(Mm[a][b] * r[b] for b in range(2 * n)))
    return out


def killdev(D, E, canon):
    h = list(D['h'])
    v = c4eval(E, lambda t: envX4(D, t), h, {}, canon)[0]
    T = (v.c, v.l, {p: v.Q[p] for p in PAIRS}, v.e + t4ca(v, h) + t4da(v, h))
    dev = T2.linmag(T, h) + T2.quadmag(T, h) + T[3]
    return dev, v.c




def t3trunc(a, h):
    """order-3 truncation of an order-4 model: quartic part into the remainder"""
    da = t4da(a, h)
    return T4(a.c, a.l, a.Q, a.C, {k: 0 for k in DKEYS}, a.e + da)


def t3mul(a, b, h):
    return t3trunc(t4mul(a, b, h), h)


def c4eval3(e, env, h, memo, canon):
    key = id(e)
    if key in memo:
        return memo[key][1]
    op = e[0]
    if op == 'cst':
        r = (t4const(int(e[1])), t4const(int(e[2])))
    elif op == 'var':
        r = env(e[1])
    elif op in ('add', 'sub', 'mul'):
        a, b = c4eval3(e[1], env, h, memo, canon), c4eval3(e[2], env, h, memo, canon)
        if op == 'add':
            r = (t4add(a[0], b[0]), t4add(a[1], b[1]))
        elif op == 'sub':
            r = (t4add(a[0], t4neg(b[0])), t4add(a[1], t4neg(b[1])))
        else:
            re = t4add(t3mul(a[0], b[0], h), t4neg(t3mul(a[1], b[1], h)))
            im = t4add(t3mul(a[0], b[1], h), t3mul(a[1], b[0], h))
            r = (t4canon(re), t4canon(im)) if canon else (re, im)
    elif op == 'neg':
        a = c4eval3(e[1], env, h, memo, canon)
        r = (t4neg(a[0]), t4neg(a[1]))
    elif op == 'conj':
        a = c4eval3(e[1], env, h, memo, canon)
        r = (a[0], t4neg(a[1]))
    else:
        raise ValueError(op)
    memo[key] = (e, r)
    return r


def rowq3(D, Mm, canon_end):
    n, h = D['n'], list(D['h'])
    memo = {}
    R = [c4eval3(f, lambda t: envC4(D, t), h, memo, False) for f in D['F']]
    frv = [R[a][0] if a < n else R[a - n][1] for a in range(2 * n)]
    r = list(D['rR']) + list(D['rI'])
    out = []
    for a in range(2 * n):
        acc = t4const(0)
        for c in range(2 * n):
            y = t4ofTM2(D['Y'][a][c], [D['Y1'][t][a][c] for t in range(K)], zQ(), 0)
            acc = t4add(acc, t3mul(y, frv[c], h))
        if canon_end:
            acc = t4canon(acc)
        out.append(t4mag(acc, h) * SC + sum(Mm[a][b] * r[b] for b in range(2 * n)))
    return out


# ---------- Lean record-module parser ----------
import re as _re


def _tokens(s):
    return _re.findall(r'\(|\)|CE\.[a-z]+|-?\d+', s)


def _parse_ce(tok, i):
    assert tok[i] == '(', tok[i:i + 5]
    op = tok[i + 1]
    i += 2
    if op == 'CE.cst':
        a, i = _parse_int(tok, i); b, i = _parse_int(tok, i)
        assert tok[i] == ')'
        return ('cst', a, b), i + 1
    if op == 'CE.var':
        v = int(tok[i]); assert tok[i + 1] == ')'
        return ('var', v), i + 2
    if op in ('CE.add', 'CE.sub', 'CE.mul'):
        x, i = _parse_ce(tok, i); y, i = _parse_ce(tok, i)
        assert tok[i] == ')'
        return (op[3:], x, y), i + 1
    if op in ('CE.neg', 'CE.conj'):
        x, i = _parse_ce(tok, i)
        assert tok[i] == ')'
        return (op[3:], x), i + 1
    raise ValueError(op)


def _parse_int(tok, i):
    if tok[i] == '(':
        v = int(tok[i + 1]); assert tok[i + 2] == ')'
        return v, i + 3
    return int(tok[i]), i + 1


def _def_body(block, name):
    m = _re.search(r'noncomputable def ' + name + r' : [^\n]*?:= (.*?)(?=\n(?:noncomputable def |def |theorem |abbrev |end |set_option |#)|\n\s*\n)', block + '\n\n', _re.S)
    return m.group(1) if m else None


def _ints(s):
    return [int(x) for x in _re.findall(r'-?\d+', s)]



def _parse_ce_list(body):
    import ast
    t = body
    for a, b in (('(CE.add ', "('add', "), ('(CE.sub ', "('sub', "), ('(CE.mul ', "('mul', "), ('(CE.neg ', "('neg', "),
                 ('(CE.conj ', "('conj', "), ('(CE.cst ', "('cst', "), ('(CE.var ', "('var', ")):
        t = t.replace(a, b)
    t = _re.sub(r'(?<![A-Za-z0-9_.])Q(\d+)(?![A-Za-z0-9_])', r"('qref', \1)", t)
    t = t.replace(') (', '), (')
    # single-argument nodes: ('neg', X) and ('var', 3) need no comma; two-argument ones got commas above
    L = ast.literal_eval(t)
    def norm(x):
        if isinstance(x, tuple):
            return tuple(norm(y) for y in x)
        return x
    return [norm(x) for x in L]


def records_from_lean(path):
    src = open(path).read()
    out = []
    for m in _re.finditer(r'^namespace (\S+\.R\d+)\n(.*?)^end \1', src, _re.M | _re.S):
        ns, blk = m.group(1), m.group(2)
        g = lambda nm: _def_body(blk, nm)
        k, n = 3, None
        pc, hh = _ints(g('pcL')), _ints(g('hL'))
        cR, cI = _ints(g('cRL')), _ints(g('cIL'))
        n = len(cR)
        V = [_ints(row) for row in _re.findall(r'\[([^\[\]]*)\]', g('VL'))]
        rR, rI = _ints(g('rRL')), _ints(g('rIL'))
        Y = [_ints(row) for row in _re.findall(r'\[([^\[\]]*)\]', g('YL'))]
        y1raw = g('Y1L')
        Y1rows = [_ints(row) for row in _re.findall(r'\[([^\[\]]*)\]', y1raw)]
        Y1 = [Y1rows[t * 2 * n:(t + 1) * 2 * n] for t in range(k)]
        ell = _ints(g('ellL'))
        Qd = {}
        j = 0
        while g('Q%d' % j) is not None:
            Qd[j] = _parse_ce_list('[' + g('Q%d' % j) + ']')[0]
            j += 1
        def subq(x):
            if isinstance(x, tuple):
                if x and x[0] == 'qref':
                    return Qd[x[1]]
                return tuple(subq(y) for y in x)
            return x
        F = [subq(x) for x in _parse_ce_list(g('FL'))]
        assert len(F) == n and len(V) == 2 * n and len(Y) == 2 * n and all(len(r) == 2 * n for r in Y), (ns, len(F), n, len(V), len(Y))
        D = {'k': k, 'n': n, 'F': F, 'pc': pc, 'h': hh, 'cR': cR, 'cI': cI, 'V': V, 'rR': rR, 'rI': rI, 'Y': Y, 'Y1': Y1}
        out.append((ns, D, ell))
    return out


def run_record(name, D, ell_rec):
    n = D['n']
    slopes = [[GA.slope3(D['F'][i], 3 + j, 3 + n) for j in range(n)] for i in range(n)]
    YF2, Mm = T2.parts(D, slopes)
    r = list(D['rR']) + list(D['rI'])
    res = {'rec': name, 'n': n}
    rq = {'o4plain': rowq(D, Mm, False), 'o4once': rowq(D, Mm, True, rows_canon=False),
          'o3plain': rowq3(D, Mm, False), 'o3once': rowq3(D, Mm, True),
          'o2': [YF2[a] * SC + sum(Mm[a][b] * r[b] for b in range(2 * n)) for a in range(2 * n)]}
    for kname, q in rq.items():
        el = [cdiv(x, SC) for x in q]
        res[kname] = {'max_ell_over_rad': max(el[a] / r[a] for a in range(2 * n)), 'pass': all(el[a] < r[a] for a in range(2 * n))}
    if ell_rec:
        res['rec_ell_max_over_rad'] = max(ell_rec[a] / r[a] for a in range(2 * n))
    return res


def main():
    outf = sys.argv[1]
    allres = []
    for f in sys.argv[2:]:
        if f.endswith('.jsonl'):
            items = []
            for line in open(f):
                if not line.strip():
                    continue
                R = json.loads(line)
                D, _ = d3_of(R)
                items.append((R['meta'].get('ktce1_record', str(R['meta'].get('idx'))), D, R.get('ell')))
        elif f.endswith('.json'):
            R = json.load(open(f))
            D, _ = d3_of(R)
            items = [(os.path.basename(f), D, R.get('ell'))]
        else:
            items = records_from_lean(f)
        for name, D, ell in items:
            res = run_record(name, D, ell)
            allres.append(res)
            print(name, ' '.join('%s %.3f%s' % (k, res[k]['max_ell_over_rad'], '' if res[k]['pass'] else '!') for k in ('o4plain', 'o4once', 'o3plain', 'o3once', 'o2')), flush=True)
    summ = {}
    for k in ('o4plain', 'o4once', 'o3plain', 'o3once', 'o2'):
        summ[k] = {'pass': sum(1 for r in allres if r[k]['pass']), 'n': len(allres)}
    print('SUMMARY', json.dumps(summ))
    with open(outf, 'x') as g:
        json.dump({'records': allres, 'summary': summ}, g, indent=1)
    print('wrote', outf)


if __name__ == '__main__':
    main()
