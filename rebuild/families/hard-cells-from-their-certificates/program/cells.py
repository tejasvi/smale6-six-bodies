"""cells.py: a group (one place or a few places: definitions, check files, closing file) as one line of the table, and the line as files again.

reduce_group(M, {ending: text}, forms, parent) -> entry      expand_group(entry, form, parent) -> {ending: text}
entry = [M, N, places, files]
place = [number, certificate, lift, path, kind, ..]   kind 'd': twelve fine radii; 'e': the same and the differences of the inverse in the last places; 't': degree, seed of root and inverse (differences to the exact ones in the last place), twelve radii; 's': the same with the seed as it stands; 'r': the numbers stand in the text
file  = [ending, form, number of check files, number of parts, [[place, tree, first number, blocks, other texts, number lines, paths, and for the face s = 1: tree, first number, blocks, other texts, paths], ..]]
kinds of the form: [type, program], program ! = text kept, with + = the differences of its fit stand among the other texts, with * = the steps of its end points
blocks: one word a block, 0 1 2 = halving, t = sign of the first kind, [ = other leaf (text kept), A B .. = leaf, the letter counts in the list of kinds of the form
"""
import json, re
import forms as FO, placenum as NU

Other = FO.Other; US = '\x1d'
INT = re.compile(r'Int\.negSucc \(nat_lit (\d+)\)|(-?\d+)')
ints = lambda q: [-int(a) - 1 if a else int(b) for a, b in INT.findall(q)]  # noqa: E731
LAST = {}
# files that were written from the certificate itself, although the other files of the same cell were written from the slightly different record (its differences stand with the certificate)
PLAIN = set('PHES161.E0001a PHES161.E0006a PHES162.E0002a PHES162.E0005a PHES163.E0007a PHES163.E0007b PHES163.E0007c PHES164.E0007a PHES164.E0007b PHES165.E0005a PHES165.E0005b PHES165.E0005c PHES165.E0005d PHES165.E0005e PHES165.E0008a PHES166.E0005a PHES166.E0005b PHES168.E0007a PHES172.E0003a PHES172.E0005a PHES172.E0006a PHES172.E0008a'.split())


def field(q, n):
    m = re.search(r'^noncomputable def %s : [^\n]*? := (.*?)(?=\nnoncomputable|\nenv_lit|\n\n|\nset_option)' % n, q, re.S | re.M); return m[1] if m else None


def nums(q, n):
    y = field(q, n); return None if y is None else ints(y)


def pack72(v): return [[(v[12 * i + 2 * j], v[12 * i + 2 * j + 1]) for j in range(6)] for i in range(6)]
def pack12(v): return [(v[2 * i], v[2 * i + 1]) for i in range(6)]


def width(t): return 192 if 'MixTMKitsW192' in t else 160


class Numbers:
    """place with the texts of its numbers"""
    def __init__(s, rec, W, par, q=None):
        """rec = entry of the place; q = its text (only for kind 'r')"""
        i, n, l, w, k = rec[:5]; p = FO.path_of(w); s.V = {}
        if k in 'de':
            s.pl = pl = NU.Place(par, W, l, p); pl.deep(rec[5], rec[6] if k == 'e' else None); r = pl.rad; f = rec[5]
            s.V = dict(p=NU.ilist(pl.pc), h=NU.ilist(pl.h), r=NU.ilist(r[:6]), s=NU.ilist(r[6:]), o=NU.pairs(pl.x0), y='[' + ', '.join(NU.pairs(u) for u in pl.y0) + ']', d=NU.polys(pl.cs), P=par.cP(), R=NU.ilist(f[:6]), I=NU.ilist(f[6:]))
        elif k in 'st':
            d, v, r = rec[5:8]; s.pl = pl = NU.Place(par, W, l, p); v = pl.seed_in(v) if k == 't' else v; x0, y0 = pack12(v[:12]), pack72(v[12:]); pl.plain(d, x0, y0, r); s.V = dict(p=NU.ilist(pl.pc), h=NU.ilist(pl.h), r=NU.ilist(r[:6]), s=NU.ilist(r[6:]), o=NU.pairs(x0), y='[' + ', '.join(NU.pairs(u) for u in y0) + ']')
        else:
            s.pl = pl = NU.Place(par, W, l, p, nums(q, 'p_pc'), nums(q, 'p_h')); r = nums(q, 'p_rR') + nums(q, 'p_rI')
            if field(q, 'p_cs'): pl.poly([[ints(u) for u in y.split('], [')] for y in field(q, 'p_cs').split('\n')], r)
            else: d = int(re.search(r'newton Ks 3 6 (\d+) 4', q)[1]); pl.plain(d, pack12(nums(q, 'p_x0')), pack72(nums(q, 'p_y0')), r)
        if pl.L and k != 'r': s.V.update({'1': str(pl.L[0]), '2': str(pl.L[1])})


def place_entry(h, q, par, W):
    """(entry, Numbers) of a place with definitions, the shortest way that gives the text"""
    head = [int(h['i']), h['n'], h['l'], h['w']]; ways = []
    if par is not None:
        if field(q, 'q_rR'): ways.append(head + ['d', nums(q, 'q_rR') + nums(q, 'q_rI')])
        m = re.search(r'newton Ks 3 6 (\d+) 4', q)
        if field(q, 'p_x0') and m:
            try: t = NU.Place(par, W, h['l'], FO.path_of(h['w'])).seed_out(nums(q, 'p_x0') + nums(q, 'p_y0'))
            except Exception: t = None
            if t is not None: ways.append(head + ['t', int(m[1]), t, nums(q, 'p_rR') + nums(q, 'p_rI')])
            ways.append(head + ['s', int(m[1]), nums(q, 'p_x0') + nums(q, 'p_y0'), nums(q, 'p_rR') + nums(q, 'p_rI')])
    for rec in ways:
        try: N = Numbers(rec, W, par)
        except Exception: continue
        if rec[4] == 'd' and field(q, 'q_y0') != N.V['y'] and field(q, 'p_pc') == N.V['p']:
            try: a, b = nums(q, 'q_y0'), ints(N.V['y']); rec = rec[:4] + ['e', rec[5], ','.join(str(x - y) for x, y in zip(a, b))]; N = Numbers(rec, W, par) if len(a) == 72 else N
            except Exception: continue
        V = N.V; F = dict(p='p_pc', h='p_h', r='p_rR', s='p_rI', o='q_x0' if rec[4] in 'de' else 'p_x0', y='q_y0' if rec[4] in 'de' else 'p_y0', d='p_cs', P='p_cP', R='q_rR', I='q_rI')
        if all(field(q, F[k]) in (V[k], None) for k in F if k in V) and field(q, 'p_pc') == V['p']: return rec, N
    rec = head + ['r']; return rec, Numbers(rec, W, par, q)


def bad(e, w):
    q = Other(w); q.ending = e; raise q


def reduce_group(M, files, form_id, parent):
    """entry of a group; raises Other for a file of another form"""
    order = sorted(files, key=lambda e: (e != 'D', e[:1] == 'K', e)); PL, NUM, TT, out, N0 = {}, {}, {}, [], ''
    for e in order:                                         # the definitions first
        t = files[e]
        for m in FO.PLACE.finditer(t):
            h_ = FO.HEAD.match(m[0])
            if not h_: bad(e, 'head of the place')
            k = (h_[1], h_[2], h_[4], h_[5])
            if field(m[0], 'p_pc') and k not in PL:
                h = dict(i=h_[1], n=h_[2], l=h_[4], w=h_[5]); PL[k], NUM[k] = place_entry(h, m[0], parent(h_[2]), width(t)); kd = re.search(r'^noncomputable def kd : [^\n]*? := (.*)$', m[0], re.M); NUM[k].pl.set_kind(kd[1] if kd else '')
    keys = list(PL)

    def marks(h, q):
        if (h['i'], h['n'], h['l'], h['w']) not in NUM: raise Other('place without definitions')
        V = NUM[(h['i'], h['n'], h['l'], h['w'])].V; return sorted(((V[k], '~' + k) for k in V if k in 'dPoypRIrs' or k in '12'), key=lambda a: (a[1][1] not in 'dPoy', -len(a[0]))) + ([(V['h'], '~h')] if 'h' in V else [])
    cutd = {}
    for e in order:
        try: form, G = FO.cut(M + e, files[e], marks)
        except Other as ex: ex.ending = e; raise
        cutd[e] = (form, G); N0 = G['N'] or N0
        for h in G['P']:
            for T in 'TV':
                if T in h: TT[(h['i'], h['n'], h['l'], h['w'], T)] = h[T]
    for e in order:
        form, G = cutd[e]; FF, HP = [], []
        if G['N'] not in ('', N0): bad(e, 'number of places')
        for h in G['P']:
            k = (h['i'], h['n'], h['l'], h['w'])
            if k not in NUM: bad(e, 'place without definitions')
            pl = NUM[k].pl; one = [blocks_entry(e, h['f' + B], h[B], TT.get(k + (T,)), pl, B == 'A') if h[B] else (None, 0, '', [], '') for B, T in (('B', 'T'), ('A', 'V'))]
            FF.append([q[0] for q in one] if one[1][0] else one[0][0]); (_, j0, w, O, Q), (_, j1, w1, O1, Q1) = one; z = [keys.index(k), h.get('T', ''), j0, w, O, h['X'], Q, h.get('V', ''), j1, w1, O1, Q1]
            while len(z) > 6 and not z[-1]: z.pop()
            HP.append(z)
        out.append([e, form_id(form + US + json.dumps(FF, ensure_ascii=False, separators=(',', ':'))), G['K'], G.get('k', 0), HP])
    return [M, N0, [PL[k] for k in keys], out]


def blocks_entry(e, f, B, T, pl, face):
    """(form part, first number, words, other texts, paths) of the blocks of one kind"""
    P = FO.t_text(T)[2] if T else None; j0 = f['j0']; lit = {}; words, O, kinds = [], [], []; xf = set(re.findall(r'[xzy]', ''.join(re.sub(r'\[[^\x1c]*\x1c', '', c) for c, _, _ in B))); Q = ''
    if len(xf) > 1: bad(e, 'two forms of a leaf')
    if P is None or any(j0 + r >= len(P) or P[j0 + r] != w for r, (_, _, w) in enumerate(B)): Q = ' '.join(FO.path_text(w) or '-' for _, _, w in B)
    for code, L, w in B:
        o, i = [], 0; it = iter(FO.s_paths(code)); pos = 0
        while pos < len(code):
            c = code[pos]; pos += 1
            if c in '012': o.append(c); continue
            p, mk, tx = next(it)
            if c == 't': o.append('t'); continue
            if c == '[': o.append('['); O.append(tx); pos = code.index(FO.END, pos) + 1; continue
            m = 2 if L[i][0] == 'PHZF.LfKa' else 1; ty = [a for a, _ in L[i:i + m]]; bo = [b for _, b in L[i:i + m]]; i += m
            for y, b in zip(ty, bo):
                if lit.setdefault(y, b.startswith('lit% ')) != b.startswith('lit% '): bad(e, 'lit')
            bo = [b[5:] if b.startswith('lit% ') else b for b in bo]; c, d = find(ty, bo, pl, w + p, face)
            if c is None: c = '!'; O += bo
            elif d is not None: c += '*' if d[:1] == '*' else '+'; O.append(d)
            z = [' '.join(ty), c]
            if z not in kinds: kinds.append(z)
            if len(kinds) > 26: bad(e, 'too many kinds')
            o.append(chr(65 + kinds.index(z)))
        words.append(''.join(o))
    return [f['fl'], f['fs'], f['fh'], f['last'], f['chk'], f['ty'], kinds, sorted(y for y in lit if lit[y]), (xf or {'y' if face else 'x'}).pop()], j0, ' '.join(words), O, Q


def find(ty, bo, pl, p, face=False):
    """(the program that writes these leaves or None, differences of its fit or None)"""
    y = ty[0].split('#')[0]; key = (y, tuple(pl.kits.items()), face); C = (NU.FACE if face else NU.CODES).get(y, []); c0 = LAST.get(key); C = ([c0] if c0 else []) + [c for c in C if c != c0]
    fit = not face and (y == 'CFSC.LeafD' or y == 'CFEL.LfMX' and not bo[0].startswith('Sum.inl') and '.dz (.a ' not in bo[0][:60])
    if y == 'CFEL.LfMX' and not face: C = ['m', 'o', 'o-'] if '.dz (.a ' in bo[0][:60] else [c for c in C if c != 'm']
    for c in C:
        d = None
        try:
            if fit: d = NU.fitted(c, y, pl, p, bo[0]); ok = d is not None
            elif c in NU.SPOT and not face: d = NU.nearly(c, y, pl, p, bo[0]); ok = d is not None; d = '*' + d if d else None
            else: ok = all(NU.leaf(c, a, pl, p) == b for a, b in zip(ty, bo))
        except Exception: ok = False
        if ok: LAST[key] = c; return c, d
    return None, None


def expand_group(en, form, parent, only=None):
    """{ending: text} of an entry; form(id) = text of a form; only = endings wanted"""
    M, N, PLC, files = en; out, NUM, TT = {}, {}, {}; info = []
    for e, fi, nk, na, HP in files:
        fo, ff = form(fi).split(US); FF = [f if f and len(f) == 2 else [f, None] for f in json.loads(ff)]; HP = [list(a) + ['', '', 0, '', [], ''][len(a) - 6:] for a in HP]; G = dict(M=M, E=e, N=N, K=nk, k=na, P=[]); info.append((e, fo, FF, G, HP))
        for pi, T, j0, words, O, X, Q, V, *_ in HP:
            i, n, l, w = PLC[pi][:4]; h = dict(i=str(i), n=n, l=l, w=w, X=X, B=None, A=None); G['P'].append(h)
            for y, k in ((T, 'T'), (V, 'V')):
                if y: h[k] = y; TT[(pi, k)] = y
    for e, fo, FF, G, HP in info:
        if only is not None and e not in only and e not in ('D', ''): continue
        for (pi, T, j0, words, O, X, Q, V, j1, words1, O1, Q1), h, f in zip(HP, G['P'], FF):
            for B, k, f_, j_, w_, o_, q_ in (('B', 'T', f[0], j0, words, O, Q), ('A', 'V', f[1], j1, words1, O1, Q1)):
                if f_: h['c' + B] = (j_, j_ + w_.count(' ') + 1); h['f' + B], h[B], h['leaf' + B] = blocks(f_, j_, w_, o_, dict(enumerate((FO.path_of('' if q == '-' else q) for q in q_.split(' ')), j_)) if q_ else FO.t_text(TT[(pi, k)])[2])

        def vals(r):
            pi = HP[r][0]
            if pi not in NUM: NUM[pi] = Numbers(PLC[pi], width(fo), parent(PLC[pi][1], M not in PLAIN))
            return NUM[pi].V
        pre = None
        if any(PLC[a[0]][4] == 'r' and a[0] not in NUM for a in HP): pre = FO.glue(fo, G, lambda r, B: lambda a, b: '', lambda r: {} if PLC[HP[r][0]][4] == 'r' else vals(r))
        elif 'def kd ' in fo: pre = fo
        if pre is not None:
            Q = [m[0] for m in FO.PLACE.finditer(pre)] if pre is not fo else fo.split(FO.SEP)[1::2]
            for r, a in enumerate(HP):
                pi = a[0]; kd = re.search(r'^noncomputable def kd : [^\n]*? := (.*)$', Q[r], re.M)
                if not kd: continue
                if PLC[pi][4] == 'r' and pi not in NUM: NUM[pi] = Numbers(PLC[pi], width(pre), parent(PLC[pi][1], M not in PLAIN), Q[r])
                vals(r); NUM[pi].pl.set_kind(kd[1])

        def body(r, B):
            L = G['P'][r]['leaf' + B]; pl = NUM[HP[r][0]].pl
            return lambda a, b: L[a][b][0] + (L[a][b][3] if L[a][b][1] == '!' else NU.leaf(L[a][b][1], L[a][b][2], pl, L[a][b][3]))
        out[e] = FO.glue(fo, G, body, vals)
    return out


def blocks(f, j0, words, O, P):
    """blocks for blocks_glue and, for every leaf, (lit, program, type, path or text)"""
    fl, fs, fh, last, chk, ty, kinds, lit, xf = f; B, LF, O = [], [], iter(O)
    for r, w in enumerate(words.split(' ')):
        code, types, L, i = [], [], [], 0; base = P[j0 + r]

        def go(p):
            nonlocal i
            c = w[i]; i += 1
            if c in '012': code.append(c); go(p + ((int(c), False),)); go(p + ((int(c), True),)); return
            if c == 't': code.append('t'); return
            if c == '[': code.append('[' + next(O) + FO.END); return
            t, k = kinds[ord(c) - 65]; code.append(xf)
            for y in t.split(' '): types.append(y); L.append(('lit% ' if y in lit else '', k.rstrip('+*'), y, next(O) if k == '!' else (p, next(O)) if k[-1] in '+*' else p))
        go(base); B.append((''.join(code), [(y, None) for y in types], base)); LF.append(L)
    return dict(fl=fl, fs=fs, fh=fh, last=last, chk=chk, ty=ty, j0=j0), B, LF
