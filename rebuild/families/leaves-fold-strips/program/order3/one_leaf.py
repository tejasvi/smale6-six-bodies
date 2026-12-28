#!/usr/bin/env python3
"""one_leaf.py KIT.json RECORDS.jsonl LINE MOD OUTDIR: the two modules (data, checks) of ONE leaf with models of order 3.
Environment: HEAD_DATE, HEAD_FILE, HEAD_LINE = the three values in the head line of the text."""
import hashlib
import json
import os
import re
import sys
import time
from fractions import Fraction as Fr

sys.dont_write_bytecode = True
sys.setrecursionlimit(100000)
if hasattr(sys, 'set_int_max_str_digits'):
    sys.set_int_max_str_digits(0)
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import pk5_mirror_v1 as M
import rc3pk_mirror_v2 as RC
import tm2_twin_vendor_v1 as T2

BASE = os.path.join(HERE, 'rows', 'CEV2.lean')
ROWSRC = {
    'K35H7HR.HC2L.F': ('hc2', BASE),
    'RCI2H1.C147.LBCQ.F': ('explicitQ', os.path.join(HERE, 'rows', 'RowsV1.lean')),
}
SC = M.SC
KO, W5 = M.KO, M.W5
HDR = ['set_option autoImplicit false', 'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0', 'set_option Elab.async false', '']
OPENS = 'open HA1.GK HA1.GK.TM2 L8B.F1.Iv CU.Fold'
PK = 'KT3P1.PK5.'


def unpack(P, W, m):
    off = 1 << (W - 1)
    mask = (1 << W) - 1
    return [((P >> (W * i)) & mask) - off for i in range(m)]


def pack(fields, W):
    off = 1 << (W - 1)
    P = 0
    for i, v in enumerate(fields):
        u = v + off
        if not (0 <= u < (1 << W)):
            raise ValueError('field %d out of range for W %d' % (i, W))
        P |= u << (W * i)
    return P


def pack_auto(fields, W0):
    W = W0
    while True:
        try:
            return pack(fields, W), W
        except ValueError:
            W += 32


def chain_ok(lo, hi, ps):
    if not ps:
        return False
    c, h = ps[0]
    if not (c - h <= lo):
        return False
    return hi <= c + h or chain_ok(c + h, hi, ps[1:])


TOK = re.compile(r'\(|\)|\.[a-z]+|-?\d+|[A-Za-z_][A-Za-z0-9_.]*')
IDRE = re.compile(r'^[A-Za-z_][A-Za-z0-9_.]*$')
NODES = []
TABLE = {}


def mk(t):
    i = TABLE.get(t)
    if i is None:
        i = len(NODES)
        NODES.append(t)
        TABLE[t] = i
    return i


def parse(text, names=None):
    rest = TOK.sub('', text).strip()
    assert rest == '', ('unparsed characters', rest[:80])
    toks = TOK.findall(text)
    pos = 0

    def read_int():
        nonlocal pos
        t = toks[pos]
        if t == '(':
            v = int(toks[pos + 1])
            assert toks[pos + 2] == ')'
            pos += 3
            return v
        pos += 1
        return int(t)
    stack = []
    while True:
        t = toks[pos]
        if t == '(' and toks[pos + 1].startswith('.'):
            op = toks[pos + 1][1:]
            pos += 2
            if op == 'var':
                v = read_int()
                assert toks[pos] == ')'
                pos += 1
                val = mk(('var', v))
            elif op == 'cst':
                a = read_int()
                b = read_int()
                assert toks[pos] == ')'
                pos += 1
                val = mk(('cst', a, b))
            elif op in ('add', 'sub', 'mul', 'neg', 'conj'):
                stack.append([op, []])
                continue
            else:
                raise ValueError('unknown op ' + op)
        elif names is not None and IDRE.match(t) and not t[0].isdigit():
            if t not in names:
                raise ValueError('unknown name %r' % t)
            val = names[t]
            pos += 1
        else:
            raise ValueError('unexpected token %d: %r' % (pos, t))
        while True:
            if not stack:
                assert pos == len(toks), ('trailing tokens', pos, len(toks))
                return val
            fr = stack[-1]
            fr[1].append(val)
            need = 1 if fr[0] in ('neg', 'conj') else 2
            if len(fr[1]) < need:
                break
            assert toks[pos] == ')'
            pos += 1
            stack.pop()
            val = mk((fr[0],) + tuple(fr[1]))


def base_rows(n):
    src = open(BASE).read().split('\n')
    rows = {}
    i = 0
    while i < len(src):
        m = re.match(r'^def R(\d+) : CE :=\s*$', src[i])
        if m:
            k = int(m.group(1))
            body = []
            i += 1
            while i < len(src) and src[i].strip():
                body.append(src[i])
                i += 1
            rows[k] = parse(' '.join(body))
        i += 1
    assert sorted(rows) == list(range(n)), sorted(rows)
    return rows


def rows_s716c_v3(path, n):
    assert n == 11, n
    names = {}
    for line in open(path):
        m = re.match(r'^noncomputable def (\S+) : CE := (.*)$', line.rstrip('\n'))
        if m:
            assert m.group(1) not in names, ('duplicate def', m.group(1))
            names[m.group(1)] = parse(m.group(2), names)

    def cst(a, b):
        return mk(('cst', a, b))

    def var(i):
        return mk(('var', i))

    def mul(a, b):
        return mk(('mul', a, b))

    def add(a, b):
        return mk(('add', a, b))

    def sub(a, b):
        return mk(('sub', a, b))

    def sq(a):
        return mul(a, a)
    cOne = cst(1 * SC, 0)
    hV, ZcV, DcV, QV, eV, ciV = var(0), var(4), var(6), var(11), var(12), var(13)
    h2V = sq(hV)
    cV = sub(cOne, mul(h2V, eV))
    erowC = add(sub(mul(h2V, sq(eV)), mul(cst(2 * SC, 0), eV)), cOne)
    crowC = sub(mul(cV, ciV), cOne)
    nabC = sub(mul(mul(sq(QV), ZcV), DcV), cOne)
    rows = {i: names['R%dv3' % i] for i in range(8)}
    rows[8], rows[9], rows[10] = nabC, erowC, crowC
    return rows


def rows_dagrows(path, n):
    names, table, dflt = {}, {}, None
    in_tab = False
    for line in open(path):
        line = line.rstrip('\n')
        m = re.match(r'^(?:noncomputable )?def (n\d+) : CE := (.*)$', line)
        if m:
            assert m.group(1) not in names, ('duplicate node', m.group(1))
            expr = m.group(2).strip()
            if expr.startswith('.'):
                expr = '(' + expr + ')'
            names[m.group(1)] = names[expr] if expr in names else parse(expr, names)
            continue
        if re.match(r'^(?:noncomputable )?def (?:FDg|F) : Nat → CE\s*$', line):
            in_tab = True
            continue
        if in_tab:
            m = re.match(r'^\s*\|\s*(\d+)\s*=>\s*(?:Dag\.)?(n\d+)\s*$', line)
            if m:
                table[int(m.group(1))] = names[m.group(2)]
                continue
            m = re.match(r'^\s*\|\s*_\s*=>\s*(?:Dag\.)?(n\d+)\s*$', line)
            if m:
                dflt = names[m.group(1)]
                in_tab = False
                continue
            if line.strip():
                in_tab = False
    assert dflt is not None and sorted(table) == list(range(len(table))), ('dagrows table', sorted(table))
    return {i: table.get(i, dflt) for i in range(n)}


def load_rows(RT, n):
    if RT not in ROWSRC:
        raise SystemExit('no python row source for R = %s (add it to ROWSRC)' % RT)
    kind, path = ROWSRC[RT]
    if kind == 'hc2':
        return base_rows(n)
    if kind == 'explicitQ':
        L = open(path).read().split('\n'); q = {}
        for i, l in enumerate(L):
            m = re.match(r'^def Q(\d+) : CE :=\s*$', l)
            if m:
                j = i + 1; b = []
                while L[j].strip(): b.append(L[j]); j += 1
                q[int(m.group(1))] = parse(' '.join(b))
        assert sorted(q) == list(range(n)), sorted(q)
        return q
    if kind == 'dagrows':
        return rows_dagrows(path, n)
    if kind == 's716c_v3':
        return rows_s716c_v3(path, n)
    raise SystemExit('unknown row-source kind ' + kind)


def subst_map(root, leaf):
    memo = {}
    st = [(root, False)]
    while st:
        j, done = st.pop()
        if j in memo:
            continue
        t = NODES[j]
        if t[0] == 'var':
            memo[j] = leaf(t[1], j)
            continue
        if t[0] == 'cst':
            memo[j] = j
            continue
        kids = t[1:]
        if not done:
            st.append((j, True))
            st.extend((c, False) for c in kids if c not in memo)
            continue
        memo[j] = mk((t[0],) + tuple(memo[c] for c in kids))
    return memo[root]


def split_ce_list(txt):
    body = txt.strip()
    assert body[0] == '[' and body[-1] == ']'
    body = body[1:-1]
    parts, depth, cur = [], 0, []
    for ch in body:
        if ch == '(':
            depth += 1
        elif ch == ')':
            depth -= 1
        if ch == ',' and depth == 0:
            parts.append(''.join(cur))
            cur = []
        else:
            cur.append(ch)
    parts.append(''.join(cur))
    return [p.strip() for p in parts if p.strip()]


def to_tuple(j, memo):
    if j in memo:
        return memo[j]
    st = [(j, False)]
    while st:
        x, done = st.pop()
        if x in memo:
            continue
        t = NODES[x]
        if t[0] in ('var', 'cst'):
            memo[x] = t
            continue
        if not done:
            st.append((x, True))
            st.extend((c, False) for c in t[1:] if c not in memo)
            continue
        memo[x] = (t[0],) + tuple(memo[c] for c in t[1:])
    return memo[j]


QI = [(s, t) for t in range(5) for s in range(t + 1)]


def dec3(y):
    c = y[0] - KO
    l = [M.kdig(y[1], W5[t]) - KO for t in range(5)]
    Q = {(s, t): M.kdig(y[2], W5[s] + W5[t]) - KO for (s, t) in QI}
    C = {(u, s, t): M.kdig(y[3 + u], W5[s] + W5[t]) - KO for u in range(5) for (s, t) in QI}
    return c, l, Q, C, y[8]


def mag_int(tm, h):
    c, l, Q, C, e = tm
    la = sum(abs(l[t]) * h[t] for t in range(5))
    qa = sum(abs(Q[(s, t)]) * h[s] * h[t] for (s, t) in QI)
    ca = sum(h[u] * sum(abs(C[(u, s, t)]) * h[s] * h[t] for (s, t) in QI) for u in range(5))
    return abs(c) + M.ceil_div(la, SC) + M.ceil_div(qa, SC * SC) + M.ceil_div(ca, SC ** 3) + e


def rec_mag(tm, d, hP):
    c, l, Q, C, e = tm
    D = [Fr(x, SC) for x in d]
    cst = Fr(c)
    lin = [Fr(v) for v in l]
    quad = {st: Fr(Q[st]) for st in QI}
    for t in range(5):
        cst += l[t] * D[t]
    for (s, t) in QI:
        a = Q[(s, t)]
        if a == 0:
            continue
        cst += a * D[s] * D[t]
        lin[t] += a * D[s]
        lin[s] += a * D[t]
    for (u, s, t), a in C.items():
        if a == 0:
            continue
        cst += a * D[u] * D[s] * D[t]
        lin[u] += a * D[s] * D[t]
        lin[s] += a * D[u] * D[t]
        lin[t] += a * D[u] * D[s]
        for (i, j, o) in ((u, s, t), (u, t, s), (s, t, u)):
            quad[(min(i, j), max(i, j))] += a * D[o]
    m = abs(cst)
    m += sum(abs(lin[t]) * hP[t] for t in range(5)) / Fr(SC)
    m += sum(abs(quad[(s, t)]) * hP[s] * hP[t] for (s, t) in QI) / Fr(SC * SC)
    m += Fr(sum(hP[u] * sum(abs(C[(u, s, t)]) * hP[s] * hP[t] for (s, t) in QI) for u in range(5)), SC ** 3)
    return -((-m.numerator) // m.denominator) + e


def posT(De, e):
    k, n = De['k'], De['n']
    X = T2.Ctx(k, De['h'])
    Pp = X.P

    def par(t):
        lin = [SC if s == t else 0 for s in range(k)]
        return ((De['pc'][t], lin, {p: 0 for p in Pp}, 0), T2.tconst(0, k))

    def unk(j):
        return ((De['cR'][j], list(De['V'][j][:k]), {p: 0 for p in Pp}, De['rR'][j]),
                (De['cI'][j], list(De['V'][n + j][:k]), {p: 0 for p in Pp}, De['rI'][j]))

    def envX(t):
        if t < k:
            return par(t)
        if t < k + n:
            return unk(t - k)
        return (T2.tconst(0, k), T2.tconst(0, k))
    T = T2.ceval(e, envX, X, {})[0]
    tdev = T2.linmag(T, X.h) + T2.quadmag(T, X.h) + T[3]
    return tdev < T[0], T[0], tdev


def lit3(x):
    return '⟨%d, %d, %d, %d, %d, %d, %d, %d, %d, %d, %d, %d, %s⟩' % (tuple(x[:12]) + ('true' if x[12] else 'false',))


def main():
    args = [a for a in sys.argv[1:] if not a.startswith('--')]
    flags = set(a for a in sys.argv[1:] if a.startswith('--'))
    kitf, recs, line, mod, outdir = args[0], args[1], int(args[2]), args[3], args[4]
    prof, direct_all = '--prof' in flags, '--direct-all' in flags
    classify = '--classify' in flags
    magmode = "slow" if "--slowmag" in flags else ("fast" if "--fastmag" in flags else "auto")
    t_start = time.time()
    kit = json.load(open(kitf))
    KN, kitmod, dmods, RT = kit['kit'], kit['kit_module'], list(kit['data_modules']), kit['R']
    dag = ('--dag' in flags) or (RT == 'K35H7HR.HC2L.F' and '--no-dag' not in flags)
    DD = 'D0d' if dag else 'D0'
    KB = kit.get('kit_binders', '')
    kC, nC, ps, xs = int(kit['kC']), int(kit['nC']), int(kit['ps']), int(kit['xs'])
    CHK, psi1, psi2 = list(kit['checks']), kit['psi1'], kit['psi2']
    K, N = kC + 2, nC
    assert K == 5, 'the packed KT3 engine KT3P1.PK5 is k = 5'
    iu, iv = kC, kC + 1
    Wv = kC + 2 + nC
    assert Wv == K + N
    NF = 2 * K + 4 * N + 2 * K * N + 2 * N * N + 2 * N * N * K
    NPF = 4 + 2 * N
    r = json.loads(open(recs).read().splitlines()[line - 1])
    assert r['status'] == 'ok', r.get('status')
    W = int(r['W'])
    allf = unpack(int(r['P']), W, NF + 2 * N)
    assert allf[NF:] == list(r['ell']), 'ell mismatch'
    Ylo = list(r['Ylo'])
    assert len(Ylo) == 2 * N
    P0, W0 = pack_auto(allf + Ylo, W)
    assert unpack(P0, W0, NF + 4 * N) == allf + Ylo
    pc, h = allf[:K], allf[K:2 * K]
    SLOW = magmode == "slow" or (magmode == "auto" and max(h) >= 2 ** 81)
    ell = allf[NF:NF + 2 * N]
    Vt = [allf[2 * K + 4 * N + K * a: 2 * K + 4 * N + K * a + K] for a in range(2 * N)]
    assert all(v[iu] == 0 and v[iv] == 0 for v in Vt), 'V cols of the fold slots must vanish'
    SL, box = r['S'], r['box']
    X0f = r.get('X0f')
    if X0f is None:
        assert r.get('form') == 'CEV2' and 'X0' in r, 'record needs X0f, or form CEV2 with an integer X0'
        X0f = '(.cst (%d) (0))' % int(r['X0'])
    assert len(SL) == N
    Pf = r.get('Pfold', r.get('Pf'))
    assert Pf is not None, 'fold polynomial missing'
    ck = r['checks']
    assert int(r.get('m', 0)) == 0 and not r.get('ea') and not r.get('eb'), 'parameter cuts (m > 0) not supported'
    assert len(CHK) >= 2, 'need >= 2 checks for the rcases pattern'
    R2 = int(r['R2'] if 'R2' in r else ck['R2'])
    for nm in ('ball', 'root', 'sep2', 'sep3', 'h1', 'kill', 'killW'):
        if nm in ck:
            v = ck[nm]
            assert (v[0] if isinstance(v, list) else v), ('check mirror failed', nm)

    D = M.dofpcs(K, N, W0, P0)
    assert D['pc'] == pc and D['h'] == h
    Rb = load_rows(RT, N)
    RK, REQ = kit.get('R_kit'), kit.get('R_eq')
    assert (RK is None) == (REQ is None), 'R_kit and R_eq go together'
    assert not dag or RT == 'K35H7HR.HC2L.F', '--dag needs the rows K35H7HR.HC2L.F'
    X0n = parse(X0f)
    Sn = [parse(s) for s in SL]
    cst0 = mk(('cst', 0, 0))

    def Sm(j):
        return Sn[j] if j < len(Sn) else cst0

    def uS(t):
        return mk(('add', mk(('var', kC + 2 + t)), Sm(t)))

    def uIdx(j):
        return j + 1 if j < xs else j

    def sigRX(v):
        if v == ps:
            return uS(0)
        if v < kC:
            return mk(('var', v))
        if v == kC + xs:
            return mk(('add', X0n, mk(('var', Wv))))
        if v < kC + nC:
            return uS(uIdx(v - kC))
        return mk(('var', v))
    wT = mk(('add', mk(('var', iu)), mk(('mul', mk(('cst', 0, SC)), mk(('var', iv))))))
    roots = []
    for i in range(N):
        r1 = subst_map(Rb[i], lambda v, j: sigRX(v))
        roots.append(subst_map(r1, lambda v, j: wT if v == Wv else j))
    hN, hs, qs, cs = M.scalars(D)
    vals = M.pc3eval_nodes(NODES, roots, hN, hs, qs, cs, lambda v: M.penvC3(D, v))
    rows = [vals[x] for x in roots]
    rows_ok = all(z[0][12] and z[1][12] for z in rows)
    assert rows_ok, 'a packed row guard flag is false'
    ys = [M.pYF3(D, rows, a) for a in range(2 * N)]
    assert all(y[12] for y in ys), 'a packed YF3 guard flag is false'
    tms = [dec3(y) for y in ys]
    for a in range(2 * N):
        assert mag_int(tms[a], hN) == M.p3mag(hN, ys[a]), ('decode / magnitude mismatch', a)
        assert Ylo[a] <= M.p3mag(hN, ys[a]), ('Ylo above the packed t3mag', a)
        assert rec_mag(tms[a], [0] * 5, h) <= mag_int(tms[a], hN) <= rec_mag(tms[a], [0] * 5, h) + 3, ('twin at d = 0', a)
    t_tab = time.time()

    Hw = mk(('sub', uS(0), mk(('add', parse(Pf), mk(('var', ps))))))
    tmemo = {}
    edges = r['edges']
    pieces, offs, kinds, stats = [], {}, [], []
    for name, s, f in (('L', iu, iv), ('R', iu, iv), ('B', iv, iu), ('T', iv, iu)):
        e = edges[name]
        assert e['s'] == s and e['f'] == f, (name, e['s'], e['f'])
        sgn = -1 if name in ('L', 'B') else 1
        assert e['pin'] == pc[s] + sgn * h[s], (name, 'pin')
        lo, hi = pc[f] - h[f], pc[f] + h[f]
        assert e['lo'] == lo and e['hi'] == hi
        ps_ = e['pieces']
        assert chain_ok(lo, hi, [(p['c'], p['hw']) for p in ps_]), ('chain', name)
        offs[name] = (len(pieces), len(ps_))
        for j, p in enumerate(ps_):
            assert p['t'] is not None and len(p['t']) == 2 * N
            pcE = list(pc)
            pcE[s] = e['pin']
            pcE[f] = p['c']
            hE = list(h)
            hE[s] = 0
            hE[f] = p['hw']
            dl = [pcE[t] - pc[t] for t in range(K)]
            tree = to_tuple(subst_map(mk(('mul', mk(('cst', p['cr'], p['ci'])), Hw)), lambda v, jj: wT if v == Wv else jj), tmemo)
            De = dict(k=K, n=N, h=hE, pc=pcE, cR=D['cR'], cI=D['cI'], V=D['V'])
            De['rR'], De['rI'] = list(p['t'][:N]), list(p['t'][N:])
            ok0, v0, dev0 = posT(De, tree)
            assert ok0, ('posT mirror REJECTS a record piece with its record radii: mirror mismatch', name, j)
            yfr = [rec_mag(tms[a], dl, hE) for a in range(2 * N)]
            rx = [RC.rec_mag(hE, dl, ys[a], fast=not SLOW) for a in range(2 * N)]
            okX = all(o for o, _ in rx)
            if okX:
                ttR = [rx[a][1] + ell[a] - Ylo[a] for a in range(2 * N)]
                DeR = dict(De)
                DeR['rR'], DeR['rI'] = ttR[:N], ttR[N:]
                okR, vR, devR = posT(DeR, tree)
            else:
                ttR = [yfr[a] + ell[a] - Ylo[a] for a in range(2 * N)]
                okR, vR, devR = False, None, None
            kind = 'D' if (direct_all or not okR) else 'R'
            tsel = list(p['t']) if kind == 'D' else ttR
            kinds.append(kind)
            stats.append(dict(edge=name, j=j, kind=kind, okR=bool(okR), okX=bool(okX), rec_over_twin=round(max(rx[a][1] / max(1, yfr[a]) for a in range(2 * N)), 4) if okX else None, t_ratio_max=round(max(ttR[a] / max(1, p['t'][a]) for a in range(2 * N)), 2),
                              marg0=round(1 - dev0 / v0, 4) if v0 else None, margR=round(1 - devR / vR, 4) if vR else None))
            pieces.append([p['c'], p['hw'], p['cr'], p['ci']] + tsel)
    flat = [x for p in pieces for x in p]
    PP, WP = pack_auto(flat, 96)
    assert unpack(PP, WP, len(flat)) == flat
    t_cls = time.time()
    if classify:
        nRc = sum(1 for x in kinds if x == 'R')
        print(json.dumps(dict(classify=True, magmode=("slow" if SLOW else "fast"), hmax_bits=max(h).bit_length(), record=os.path.basename(recs), line=line, pieces={k: v[1] for k, v in offs.items()},
                              kinds=''.join(kinds), recentred=nRc, direct=len(kinds) - nRc, tab_s=round(t_tab - t_start, 1),
                              cls_s=round(t_cls - t_tab, 1), piece_stats=stats)))
        return

    stamp = os.environ['HEAD_DATE']
    bsha = 'f4fdaedc6e4f2164'
    pl = lambda nm: '[%s]' % ', '.join('pieceT %d' % (offs[nm][0] + j) for j in range(offs[nm][1]))
    gen = '(kt3pack1, %s; generated by py/kt3_tile_emit_v9.py (fork of c147swapFD1 py/kt3_swapx_emit_v1.py) from %s line %d, kit %s)' % (
        stamp, os.environ['HEAD_FILE'], int(os.environ['HEAD_LINE']), KN)
    G = 'K35SW.G'
    nR = sum(1 for x in kinds if x == 'R')
    files = {}
    dlines = ['import TM2GK.Pack', 'import C147LB.PosTcV1', 'import C147LB.KrawTEllV1', 'import CUFoldTightV1', 'import CUFoldFastV3',
              'import K35SW.GCEXV1', 'import KT3P1.PK5.RowDefs'] + ['import %s' % x for x in dmods] + (
              ['import DAGRP1.HC2.RowsDagV1'] if dag else []) + [''] + HDR + [
        '/-! # %sD %s: DATA of ONE generic KT3 SWAP leaf (no decides); k %d, n %d, fold slots %d / %d.' % (mod, gen, K, N, iu, iv),
        'box (centre, half-width): %s +- %s. Edge pieces L %d, R %d, B %d, T %d (%d re-centred, %d direct).' % (
            box.get('pc'), box.get('hw'), offs['L'][1], offs['R'][1], offs['B'][1], offs['T'][1], nR, len(kinds) - nR),
        'Packed tables `tab` (centre rows) / `ytab` (YF3 residuals) from the exact mirror py/pk5_mirror_v1.py (base rows CEV2.lean sha16 %s). -/' % bsha,
        '', 'namespace %s' % mod, '', OPENS, '',
        'noncomputable def P0 : Nat := %d' % P0,
        'noncomputable def PP : Nat := %d' % PP,
        'noncomputable def X0f : CE := %s' % X0f,
        'noncomputable def SL : List CE := [%s]' % ', '.join(SL),
        'noncomputable def Sm (j : Nat) : CE := SL.getD j (.cst 0 0)',
        'noncomputable def Pf : CE := %s' % Pf,
        'def R2t : Int := %d' % R2,
        'noncomputable def Fw (i : Nat) : CE := %s.FwX %d %d %d %d %s X0f Sm i' % (G, kC, nC, ps, xs, RT),
        'noncomputable def Hw : CE := %s.Hw %d %d Pf Sm' % (G, kC, ps),
        'noncomputable def D0 : KDataT := DofPcs %d %d %d (%s.FTX %d %d %d %d %s X0f Sm) P0' % (K, N, W0, G, kC, nC, ps, xs, RT)] + ([
        'noncomputable def D0d : KDataT := DofPcs %d %d %d (%s.FTX %d %d %d %d DAGRP1.HC2.FG X0f Sm) P0' % (K, N, W0, G, kC, nC, ps, xs),
        'theorem D0_eqd : D0 = D0d := by',
        '  unfold D0 D0d',
        '  rw [show (K35H7HR.HC2L.F : Nat → CE) = DAGRP1.HC2.FG from funext fun i => (DAGRP1.HC2.F_eq i).symm]'] if dag else []) + [
        'noncomputable def ell0 (a : Nat) : Int := pk %d P0 (%d + a)' % (W0, NF),
        'noncomputable def Ylo0 (a : Nat) : Int := pk %d P0 (%d + a)' % (W0, NF + 2 * N),
        'noncomputable def pieceT (j : Nat) : EPieceT :=',
        '  ⟨⟨pk %d PP (%d * j), pk %d PP (%d * j + 1), pk %d PP (%d * j + 2), pk %d PP (%d * j + 3)⟩,' % (
            WP, NPF, WP, NPF, WP, NPF, WP, NPF),
        '   (List.range %d).map (fun a => pk %d PP (%d * j + 4 + a))⟩' % (2 * N, WP, NPF),
        'noncomputable def PL : List EPieceT := %s' % pl('L'),
        'noncomputable def PR : List EPieceT := %s' % pl('R'),
        'noncomputable def PB : List EPieceT := %s' % pl('B'),
        'noncomputable def PT : List EPieceT := %s' % pl('T'),
        '', '/-- the packed centre rows (literal) -/', 'noncomputable def pkTab : List %sPC3 := [' % PK]
    for i, z in enumerate(rows):
        dlines.append('  (%s,' % lit3(z[0]))
        dlines.append('   %s)%s' % (lit3(z[1]), ',' if i < N - 1 else ']'))
    dlines += ['', '/-- the packed YF3 residuals (literal) -/', 'noncomputable def pkYtab : List %sP3 := [' % PK]
    for a, y in enumerate(ys):
        dlines.append('  %s%s' % (lit3(y), ',' if a < 2 * N - 1 else ']'))
    dlines += ['', 'end %s' % mod, '']
    files[mod + 'D'] = '\n'.join(dlines)

    T = []
    tr = 'by rw [D0_eqd]; exact ' if dag else ''
    T += ['theorem pkHg : %spyfGuardF %s = true := by decide +kernel' % (PK, DD), '']
    for i in range(N):
        T += ['theorem pkRow%d : %sCRel3 (pkTab.getD %d %spz03) (TM3S1.KT3.Rc3 %s %d) :=' % (i, PK, i, PK, DD, i),
              '  %screl_rowF %s pkHg %d _ (by decide +kernel)' % (PK, DD, i)]
    T += ['', 'theorem pkTabOK : %sTabOK %s pkTab := by' % (PK, DD), '  intro i hi', "  have hi' : i < %d := hi" % N, '  interval_cases i']
    T += ['  · exact pkRow%d' % i for i in range(N)]
    T += ['', 'theorem pkYtabOK : %sYTabOK %s pkYtab := %sytabOK_ofF %s pkTab pkYtab pkTabOK pkHg (by decide +kernel)' % (PK, DD, PK, DD), '',
          'theorem D0_ell : TM3S1.KT3.ellOK3 D0 ell0 = true :=',
          '  %s%sellOK3_of_ellOK3PKTF %s pkTab pkTabOK ell0 (by decide +kernel)' % (tr, PK, DD), '',
          'theorem D0_Ylo : ∀ a < 2 * D0.n, Ylo0 a ≤ TM3S1.t3mag D0.k 0 D0.h TM3S1.KT3.g0 (TM3S1.KT3.YF3 D0 a) :=',
          '  %s%sylo_of_ytabF %s pkYtab pkYtabOK Ylo0 (by decide +kernel)' % (tr, PK, DD), '']
    T += ['theorem D0_V : ∀ j < 2 * D0.n, D0.V j %d = 0 ∧ D0.V j %d = 0 := by decide +kernel' % (iu, iv),
          'theorem D0_Fw : ∀ i < D0.n, (Fw i).holo = true ∧ avoids %d (Fw i) = true ∧ avoids %d (Fw i) = true := by decide +kernel' % (iu, iv),
          'theorem D0_Hw : Hw.holo = true ∧ avoids %d Hw = true ∧ avoids %d Hw = true := by decide +kernel' % (iu, iv),
          'theorem D0_S : ∀ t < %d, %s.onlyPW %d %d (%s.Wv %d %d) (Sm t) = true := by decide +kernel' % (nC, G, kC, ps, G, kC, nC),
          'theorem D0_X : %s.onlyP %d %d X0f = true := by decide +kernel' % (G, kC, ps),
          'theorem D0_P : %s.realP %d %d Pf = true := by decide +kernel' % (G, kC, ps),
          'theorem D0_cL : chainOK (D0.pc %d - D0.h %d) (D0.pc %d + D0.h %d) (PL.map EPieceT.g) = true := by decide +kernel' % (iv, iv, iv, iv),
          'theorem D0_cR : chainOK (D0.pc %d - D0.h %d) (D0.pc %d + D0.h %d) (PR.map EPieceT.g) = true := by decide +kernel' % (iv, iv, iv, iv),
          'theorem D0_cB : chainOK (D0.pc %d - D0.h %d) (D0.pc %d + D0.h %d) (PB.map EPieceT.g) = true := by decide +kernel' % (iu, iu, iu, iu),
          'theorem D0_cT : chainOK (D0.pc %d - D0.h %d) (D0.pc %d + D0.h %d) (PT.map EPieceT.g) = true := by decide +kernel' % (iu, iu, iu, iu),
          '']
    for nm, s, sg, f in (('L', iu, '-', iv), ('R', iu, '+', iv), ('B', iv, '-', iu), ('T', iv, '+', iu)):
        o, n_ = offs[nm]
        args = 'D0 %d %d Hw ell0 Ylo0 %d (D0.pc %d %s D0.h %d) %d' % (iu, iv, s, s, sg, s, f)
        argsd = '%s %d %d Hw ell0 Ylo0 %d (%s.pc %d %s %s.h %d) %d' % (DD, iu, iv, s, DD, s, sg, DD, s, f)
        pre = ['  rw [D0_eqd]', '  exact '] if dag else ['', '  ']
        for j in range(n_):
            if kinds[o + j] == 'R':
                T += ['theorem D0_%s%d : C147SWFD1.K3.PieceOKR3 %s (pieceT %d) :=%s' % (nm, j, args, o + j, ' by' if dag else '')] + \
                     ([pre[0]] if dag else []) + \
                     [pre[1] + '%spieceOKR3_of_PKTabF %s (pieceT %d) rfl pkYtab pkYtabOK (by decide +kernel) (by decide +kernel)' % (PK, argsd, o + j),
                      '    (HKD.PKTc5.posTc_of_posTcP _ _ (by decide +kernel))']
            else:
                T += ['theorem D0_%s%d : C147SWFD1.K3.pieceOKT3 %s (pieceT %d) = true :=%s' % (nm, j, args, o + j, ' by' if dag else '')] + \
                     ([pre[0]] if dag else []) + \
                     [pre[1] + '%spieceOKT3_of_PKF %s (pieceT %d) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)' % (PK, argsd, o + j),
                      '    (HKD.PKTc5.posTc_of_posTcP _ _ (by decide +kernel))']
        T += ['theorem D0_%s : C147SWFD1.K3.PiecesOK3X %s P%s := by' % (nm, args, nm),
              '  intro p hp',
              '  simp only [P%s, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp' % nm,
              '  rcases hp with %s' % ' | '.join(['rfl'] * n_)]
        T += ['  · exact %s D0_%s%d' % ('Or.inr' if kinds[o + j] == 'R' else 'Or.inl', nm, j) for j in range(n_)]
        T += ['']
    chk = lambda tree: 'C147LB.posTc D0 (%s.chkX %d %d %d %d X0f Pf Sm %s) = true' % (G, kC, nC, ps, xs, tree)
    seen = {}
    for i, tree in enumerate(CHK):
        if tree in seen:
            T += ['theorem D0_c%d : %s := %s' % (i, chk(tree), seen[tree])]
        else:
            T += ['theorem D0_c%d : %s :=' % (i, chk(tree)), '  HKD.PKTc5.posTc_of_posTcP _ _ (by decide +kernel)']
            seen[tree] = 'D0_c%d' % i
    for nm, tree in (('k1', psi1), ('k2', psi2)):
        if tree in seen:
            T += ['theorem D0_%s : %s := %s' % (nm, chk(tree), seen[tree])]
        else:
            T += ['theorem D0_%s : %s :=' % (nm, chk(tree)), '  HKD.PKTc5.posTc_of_posTcP _ _ (by decide +kernel)']
            seen[tree] = 'D0_%s' % nm
    T += ['']
    vars_ = ['variable %s' % KB, ''] if KB else []
    chkT = ['theorem D0_chk : ∀ e ∈ %s.checks R2t, C147LB.posTc D0 (%s.chkX %d %d %d %d X0f Pf Sm e) = true := by' % (KN, G, kC, nC, ps, xs),
            '  intro e he',
            '  change e ∈ [%s] at he' % ', '.join(CHK),
            '  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he',
            '  rcases he with %s' % ' | '.join(['rfl'] * len(CHK))]
    chkT += ['  · exact D0_c%d' % i for i in range(len(CHK))] + ['']
    kargs = (' ' + kit.get('kit_args', '')) if KB else ''
    T += ['theorem tileOK3 : C147SWFD1.K3.TileOK3 D0 %d %d Fw Hw ell0 where' % (iu, iv),
          '  hok3 := D0_ell', '  hiu := by decide +kernel', '  hiv := by decide +kernel', '  huv := by decide',
          '  hhu := by decide +kernel', '  hhv := by decide +kernel', '  hV := D0_V', '  hF := fun _ _ => rfl', '  hFw := D0_Fw',
          '  hHw := D0_Hw', ''] + ([] if RK is None else [
        'theorem Fw_eq : Fw = %s.FwX %d %d %d %d %s X0f Sm := by' % (G, kC, nC, ps, xs, RK),
        '  funext i',
        '  show %s.FwX %d %d %d %d %s X0f Sm i = _' % (G, kC, nC, ps, xs, RT),
        '  rw [show (%s : Nat → CE) = %s from funext %s]' % (RT, RK, REQ),
        '',
        'theorem tileOK3K : C147SWFD1.K3.TileOK3 D0 %d %d (%s.FwX %d %d %d %d %s X0f Sm) Hw ell0 := by' % (iu, iv, G, kC, nC, ps, xs, RK),
        '  rw [← Fw_eq]',
        '  exact tileOK3',
        '']) + ['section kit', ''] + vars_ + chkT + [
        'noncomputable def T0 : %s.SwapTileX %s where' % (G, KN),
        '  D := D0', '  X0f := X0f', '  S := Sm', '  P := Pf', '  m := 0', '  ea := ![]', '  eb := ![]', '  R2 := R2t',
        '  ell := ell0', '  Ylo := Ylo0', '  PL := PL', '  PR := PR', '  PB := PB', '  PT := PT',
        '',
        'theorem ok : C147SWFD1.K3.GM.SwapTileOKX3M %s (T0%s) where' % (KN, kargs),
        '  hk := rfl', '  hn := rfl', '  tile := %s' % ('tileOK3' if RK is None else 'tileOK3K'), '  hS := D0_S', '  hX := D0_X', '  hP := D0_P',
        '  hYlo := D0_Ylo', '  pL := D0_L', '  pR := D0_R', '  pB := D0_B', '  pT := D0_T', '  cL := D0_cL', '  cR := D0_cR',
        '  cB := D0_cB', '  cT := D0_cT', '  hchk := D0_chk%s' % kargs, '  kill1 := D0_k1', '  kill2 := D0_k2',
        '', 'end kit']
    prof_opts = ['set_option profiler true', 'set_option profiler.threshold 200', ''] if prof else []
    files[mod] = '\n'.join(['import %sD' % mod, "import KT3P1.PK5.TileS" if SLOW else "import KT3P1.PK5.Tile", 'import HKD.PKTc5', 'import C147SWFD1.K3.GKitX3V2',
                            'import %s' % kitmod] + ['import %s' % x for x in kit.get('kill_modules', [])] + [''] + HDR + prof_opts + [
        '/-! # %s %s: ALL checks of ONE generic KT3 SWAP leaf (grouped: rows + tables + E + Y + side checks + %d pieces' % (mod, gen, len(kinds)),
        '(%d re-centred, %d direct) + kit checks), then the assembly tileOK3, T0 : %s.SwapTileX %s,' % (nR, len(kinds) - nR, G, KN),
        'ok : C147SWFD1.K3.GM.SwapTileOKX3M. -/', '',
        'namespace %s' % mod, '', OPENS, ''] + T + ['', 'end %s' % mod, '', '#print axioms %s.tileOK3' % mod, '#print axioms %s.ok' % mod, ''])
    if SLOW:
        for a_, b_ in (("pyfGuardF ", "pyfGuard "), ("crel_rowF ", "crel_row "), ("ytabOK_ofF ", "ytabOK_of "),
                       ("ellOK3_of_ellOK3PKTF ", "ellOK3_of_ellOK3PKT "), ("ylo_of_ytabF ", "ylo_of_ytab "),
                       ("pieceOKR3_of_PKTabF ", "pieceOKR3_of_PKTab "), ("pieceOKT3_of_PKF ", "pieceOKT3_of_PK ")):
            files[mod] = files[mod].replace(a_, b_)

    paths = {m: os.path.join(outdir, *m.split('.')) + '.lean' for m in (mod + 'D', mod)}
    for m, pth in paths.items():
        if os.path.exists(pth):
            sys.exit('refusing existing ' + pth)
    for m in (mod + 'D', mod):
        os.makedirs(os.path.dirname(paths[m]), exist_ok=True)
        with open(paths[m], 'x') as fo:
            fo.write(files[m])
    print(json.dumps(dict(mod=mod, magmode=("slow" if SLOW else "fast"), modules=[mod + 'D', mod], files=paths, pieces={k: v[1] for k, v in offs.items()},
                          recentred=nR, direct=len(kinds) - nR, kinds=''.join(kinds), W0=W0, WP=WP, K=K, N=N, nodes=len(NODES),
                          tab_s=round(t_tab - t_start, 1), cls_s=round(t_cls - t_tab, 1), bytes={m: len(files[m]) for m in files},
                          piece_stats=stats)))


if __name__ == '__main__':
    main()
