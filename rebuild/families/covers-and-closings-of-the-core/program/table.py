"""table.py: reads the tables data/covers/<number>.tab.gz and data/closings/<number>.tab.gz (hexadecimal digits, packed with gzip) and gives the texts of their files, one after the other.

A table begins with the length of its head (4 bytes) and the head, a list in JSON: stream, bytes a number (0 = lines of text, 12 = numbers below 2^96), way of packing, planes (1 = first all lowest bytes, then
the next ones ..), packed length, number of its entries. The streams follow, each packed on its own (LZMA2). Dictionaries (certificates with their facts, pairs, large whole numbers, modules, fixed pieces)
grow as the files of a table are read, so a file is read behind the ones before it. Whole numbers of a text are 2^100 + x; the dictionary holds x + 2^90."""
import array, json, lzma, re, struct
import closing as H
import text as K
O = 1 << 100; 
FILT = {'a': (3, 0, 0), 'b': (0, 2, 2), 'c': (0, 0, 0), 'd': (1, 1, 1), 'e': (4, 0, 0)}
def filt(k): lc, lp, pb = FILT[k]; return [{'id': lzma.FILTER_LZMA2, 'dict_size': 1 << 26, 'lc': lc, 'lp': lp, 'pb': pb, 'mode': lzma.MODE_NORMAL, 'nice_len': 273, 'mf': lzma.MF_BT4, 'depth': 512}]
def unplanes(b, w): n = len(b) // w; o = bytearray(len(b)); [o.__setitem__(slice(i, None, w), b[i * n:(i + 1) * n]) for i in range(w)]; return bytes(o)
class In:
    def __init__(s, b):
        n, = struct.unpack_from('<I', b); at = 4 + n; s.S = {}; s.p = {}
        for k, w, f, p, z, c in json.loads(b[4:at]):
            x = lzma.decompress(b[at:at + z], format=lzma.FORMAT_RAW, filters=filt(f)); at += z
            if w == 0: s.S[k] = x.decode().split('\n')
            else:
                x = unplanes(x, w) if p else x; s.S[k] = array.array({1: 'B', 2: 'H', 4: 'I'}[w], x) if w < 12 else [int.from_bytes(x[i:i + 12], 'little') for i in range(0, len(x), 12)]
            s.p[k] = 0
    def one(s, k): i = s.p[k]; s.p[k] = i + 1; return s.S[k][i]
    def many(s, k, n):
        if not n: return []
        i = s.p[k]; s.p[k] = i + n; return s.S[k][i:i + n]
def v(x): return x >> 1 if not x & 1 else -(x + 1 >> 1)
# trees as codes: 1 + 2 axis + side = a cut, 0 = members of a leaf
def tree_out(c, V, M):
    """the same back; the brackets follow from the codes"""
    vi, mi = iter(V), iter(M); o = []; st = []
    for x in c:
        if x: o.append('.split %d %s %d (' % (x - 1 >> 1, 'true' if (x - 1) & 1 else 'false', next(vi))); st.append(0); continue
        o.append('.pairs [%s]' % ', '.join(map(str, next(mi))))
        while st and st[-1]: o.append(')'); st.pop()
        if st: st[-1] = 1; o.append(') (')
    return ''.join(o)
def cov_out(c, V):
    vi = iter(V); o = []; st = []
    for x in c:
        if x < 8: o.append('.node %d %d (' % (x, next(vi))); st.append(0); continue
        o.append('.leaf %d' % (x - 8))
        while st and st[-1]: o.append(')'); st.pop()
        if st: st[-1] = 1; o.append(') (')
    return ''.join(o)
def fact_out(e, t, W, N):
    """the facts of the certificate e from their form t, the modules W and the numbers N"""
    if N: N = iter(N); t = re.sub('#', lambda m: str(next(N)), t)
    q = e[1].replace('MixTMCert', 'MixTMCensus'); return json.loads(re.sub(r'\{(\d+)\}\.@', lambda m: W[int(m[1])] + '.' + q, t).replace('&_', e[1] + '_'))
def rect(X, T):
    """the rectangle of a row: its tube over its box, rounded outwards"""
    cr, ci, rr, ri = T[6:]; lo = [cr - rr, ci - ri]; hi = [cr + rr, ci + ri]
    for j in range(3):
        x, y = X[2 * j] - O, X[2 * j + 1] - O
        for k in (0, 1): a = T[2 * j + k]; p, q = a * x, a * y; lo[k] += p if p < q else q; hi[k] += q if p < q else p
    return [(lo[0] >> 10) + O, O - (-hi[0] >> 10), (lo[1] >> 10) + O, O - (-hi[1] >> 10)]
def stream(data, name):
    """one stream of lines of a table"""
    n, = struct.unpack_from('<I', data); at = 4 + n
    for k, w, f, p, z, c in json.loads(data[4:at]):
        if k == name: return lzma.decompress(data[at:at + z], format=lzma.FORMAT_RAW, filters=filt(f)).decode().split('\n')
        at += z
def names(data):
    """only the names of the covers of a table"""
    return stream(data, 'name')
def models(data):
    """all pairs (module, model) of a table, in its order; a text that is kept whole comes as text"""
    s = In(data); S = s.S; MOD, STR, TPL, NUM = S['d.mod'], [json.loads(x) for x in S['d.str']], S.get('d.tpl', []), [x + O - (1 << 90) for x in S['d.num']]; KIND = [json.loads(x) for x in S['d.kind']]; FR = [json.loads(x) for x in S['frames']]; rec, fv, pair = [], [], []; one, many = s.one, s.many
    for name in S['name']:
        if one('how'): yield name, json.loads(one('whole')); continue
        parts, br = FR[one('frame')]; mod = name.split('.', 1)[1]; m = {'parts': [p.replace('\x01', mod) if isinstance(p, str) else p for p in parts], 'br': []}; need = set()
        for n_, form, full, LC, H in br:
            b = {'n': n_, 'form': form, 'full': full, 'H': H, 'raw': {}}; n = one('E.n'); I = many('E', n); E = []
            for i in I:
                if i == len(rec): k = KIND[one('r.kind')]; a, c = MOD[one('r.mod')], one('r.no'); rec.append((k[0], '%s.c%d' % (a, c) if k[4] else a, k[1], k[2], k[3])); fv.append([])
                E.append(rec[i])
            U = []
            for _ in range(one('U.n')):
                w = [list(many('U.m', one('U.k'))), STR[one('U.ty')], one('U.box')]; par = one('U.par'); c = []; st = 1
                while st: x = one('U.code'); c.append(x); st += 1 if x < 8 else -1
                t = cov_out(c, [NUM[x] for x in many('U.val', sum(x < 8 for x in c))]); w.append('(%s)' % t if par else t); U.append(w)
            A = []
            def fact(i):
                k = one('A')
                if k == 0: return None, None
                F = fv[I[i]]
                if k == 1: t = one('f.tpl'); w = tuple(many('f.mod', one('f.k'))); F.append((t, w, [x + O - (1 << 90) for x in many('f.num', TPL[t].count('#'))])); k = 1 + len(F)
                t, W, N = F[k - 2]; W = [MOD[x] for x in W]; need.update(W); return fact_out(E[i], TPL[t], W, N)
            for g in range(one('A.n')):
                if g < n: A.append(['o', [fact(g)]])
                elif one('A.u'): A.append(['u', [fact(i) for i in U[g - n][0]], g - n])
                else: A.append(['o', [(None, None)]])
            P = []
            for k in many('P', one('P.n')):
                if k == len(pair): pair.append([None if x == '-' else x for x in one('pairs').split(' ')])
                P.append(pair[k]); need.add(P[-1][1].rsplit('.', 1)[0]); need |= {P[-1][2]} - {None}
            nl = one('L.n'); cnt = many('LC', len(LC)); b['LC'] = {}; at = {'leaves': 0, 'lvs': 0}
            for k, c in zip(LC, cnt): w = k.split('_')[0]; b['LC'][k] = (at[w], at[w] + c); at[w] += c
            L = []
            for _ in range(nl):
                x = [NUM[i] for i in many('L.box', 6)]; y = [NUM[i] for i in many('L.rb', 4)]; c = many('T.code', one('T.n')); z = sum(1 for q in c if not q); V = [NUM[i] for i in many('T.val', len(c) - z)]; L.append([x, y, '.leaf (' + tree_out(c, V, [many('T.m', one('T.k')) for _ in range(z)]) + STR[one('T.end')]])
            for w in U: w[2] = L[w[2]][0]
            V = []
            for _ in range(one('V.n')):
                h = one('V.b'); x = [NUM[q] for q in many('V.x', 6)] if h & 1 else None; y = [NUM[q] for q in many('V.x', 4)] if h & 2 else None; i = one('V.i'); T = [v(one('V.s%d' % k)) for k in range(6)]; a, r, c, q = one('V.e0') - (1 << 90), one('V.e1') >> 1, one('V.e2') - (1 << 90), one('V.e3') >> 1; T += [a + r, c + q, r, q]; V.append([i, x, T, y or rect(x or L[i][0], T)])
            need |= {e[1].rsplit('.', 1)[0].replace('MixTMCert', 'MixTMCensus') for e in E}; b.update(E=E, U=U, A=A, P=P, L=L, V=V); m['br'].append(b)
        need |= {MOD[x] for x in many('I.x', one('I.k'))}; al = sorted(need); g = many('I', len(al)); fr, tail = [x.split('\x02') if x else [] for x in STR[one('I.end')].split('\x03')]; m['imp'] = fr + [x for x, y in zip(al, g) if not y] + [x for x, y in zip(al, g) if y] + tail; yield name, m

def texts(data):
    """all pairs (module, text) of a table, in its order"""
    for name, m in models(data): yield name, m if isinstance(m, str) else K.write(m)
def closings(cov, data):
    """all pairs (module, text) of a table of closings; cov is the table of the covers of the same units.  For every certificate the lines that occur for it are kept once, the first time; a text says for each
    certificate of its cover which of them stands in it"""
    s = In(data); one, many = s.one, s.many; FO, WO = s.S.get('d.form', []), s.S.get('d.word', []); FR = [json.loads(x) for x in s.S.get('frames', [])]; line = {}
    for n, c in models(cov):
        k = one('n')
        if not k: continue
        if not isinstance(c, str): B = [(b['E'], b['U'], b['P']) for b in c['br']]; ks, ps = H.order(B)          # the closings of a cover that is kept whole are kept whole too
        for _ in range(k):
            if one('how'): x, t = json.loads(one('whole')); yield x, t; continue
            m = {'v': str(one('v')), 'frame': FR[one('frame')]}
            for key, G in (('K', ks), ('P', ps)):
                D = m[key] = []
                for q in G:
                    F = line.setdefault(q, []); i = one(key)
                    if not i: f = one(key + '.f'); F.append((FO[f], tuple(WO[x] for x in many(key + '.w', one(key + '.k'))))); i = len(F)
                    D.append(F[i - 1])
            m['X'] = [WO[x] for x in many('X', one('X.k'))]; x = 'HVRKM.CoreKill.CoreP%sV%s' % (n.split('.', 1)[1], m['v']); yield x, H.write(x, m, B)
