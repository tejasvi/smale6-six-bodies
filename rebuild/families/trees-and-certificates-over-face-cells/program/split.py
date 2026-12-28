"""split.py: a tree with thousands of leaves in many small files.

Input: the texts of the tree file Rt and of its kill file Kt as one piece each.  The statements of the theorems TQ, root (Rt) and kSR, kNR, kS, kN (Kt) keep their text; the tree t and the
look-ups cf, cb, kk, kn keep their values but are written in two levels (blocks of 256), the tree as a skeleton with subtrees t_i of at most ML leaves.
  RtD.<name>       t_i, t, cf, cb, lemma leaf_bigP                      (namespace of the root)
  RtP<i>.<name>    look-ups and leaf facts of some subtrees, TQ_i for each of them
  Rt.<name>        TQ from the TQ_i, root (text as before)
  KtD, KtP<i>, Kt  the same for the two kill trees tS, tN"""
import re
import sys
sys.setrecursionlimit(100000)
B = 256
LF = re.compile(r'WT1LB\.FQOkD\.leafOKP_of_okD (\S+) \(cf (\d+)\) rfl rfl \(fun _ => rfl\) (\([^()]*(?:\([^()]*\)[^()]*)*\)|\S+) \(cb (\d+)\) (\S+) (\(\S+\.\w+ \d+ (?:\(by decide\) ?)+\))$')
LEM = '''theorem leaf_bigP {C : WT1L.MixChartP} {R : Fin 5 → CRect} {cf : Nat → KDataT} {cb : Nat → LBoxK} {k : Nat} {D : KDataT} {L : LBoxK}
    (e : cf k = D) (e2 : cb k = L) (h : WT1L.LeafOKP C R D L) : WT1L.LeafOKP C R (cf k) (cb k) := by
  rw [e, e2]
  exact h
'''


def tree(s):
    """STree literal -> ('n', axis, cut text, left, right) | ('c', k) | ('d', text)"""
    tk = re.findall(r'\(\.node (\S+) (\([-0-9]+\)|\S+) |\(\.cert (\d+)\)|\(\.drop (\([-0-9]+\)|[-0-9]+)\)|(\))|( +)', s); pos = 0

    def go():
        nonlocal pos
        while tk[pos][5]: pos += 1
        a = tk[pos]; pos += 1
        if a[0]:
            l = go(); r = go()
            while tk[pos][5]: pos += 1
            assert tk[pos][4], tk[pos]; pos += 1
            return ('n', a[0], a[1], l, r)
        if a[2]: return ('c', int(a[2]))
        return ('d', a[3])
    t = go(); assert not any(x[4] or x[0] or x[2] or x[3] for x in tk[pos:]), 'rest'; return t


def pairs(s):
    """nested anonymous constructors -> pairs, leaves = text"""
    pos = 0; n = len(s)

    def ws():
        nonlocal pos
        while pos < n and s[pos] in ' \n': pos += 1

    def go():
        nonlocal pos
        ws()
        if s[pos] == '⟨':
            pos += 1; a = go(); ws(); assert s[pos] == ',', s[pos:pos + 40]; pos += 1; b = go(); ws(); assert s[pos] == '⟩', s[pos:pos + 40]; pos += 1; return (a, b)
        i = pos; d = 0
        while pos < n:
            c = s[pos]
            if c in '(⟨': d += 1
            elif c in ')⟩':
                if d == 0: break
                d -= 1
            elif c == ',' and d == 0: break
            pos += 1
        return s[i:pos].strip()
    r = go(); ws(); assert pos == n, s[pos:pos + 60]; return r


count = lambda t: count(t[3]) + count(t[4]) if t[0] == 'n' else 1
lit = lambda t: '(.node %s %s %s %s)' % (t[1], t[2], lit(t[3]), lit(t[4])) if t[0] == 'n' else '(.cert %d)' % t[1] if t[0] == 'c' else '(.drop %s)' % t[1]
certs = lambda t: certs(t[3]) + certs(t[4]) if t[0] == 'n' else [t[1]] if t[0] == 'c' else []


def frontier(t, ML):
    """subtrees with at most ML leaves: list of (subtree, path of (side, axis, cut)); skeleton with ('s', i)"""
    F = []

    def go(t, p):
        if count(t) <= ML or t[0] != 'n': F.append((t, p)); return ('s', len(F) - 1)
        return ('n', t[1], t[2], go(t[3], p + [('lower', t[1], t[2])]), go(t[4], p + [('upper', t[1], t[2])]))
    sk = go(t, []); return sk, F


def groups(F, ML):
    G = []; cur = []; n = 0
    for i, (t, p) in enumerate(F):
        c = count(t)
        if cur and n + c > ML: G.append(cur); cur = []; n = 0
        cur.append(i); n += c
    if cur: G.append(cur)
    return G


def two(name, typ, D, dflt):
    """a function on Nat given by the table D (k -> text), two levels"""
    m = max(D) if D else 0; o = []
    for j in range(m // B + 1):
        o += ['noncomputable def %s_%d : Nat → %s' % (name, j, typ)] + ['  | %d => %s' % (k - j * B, D[k]) for k in range(j * B, min(m + 1, (j + 1) * B)) if k in D] + ['  | _ => %s' % dflt, '']
    return o + ['noncomputable def %s (k : Nat) : %s :=' % (name, typ), '  match k / %d with' % B] + ['  | %d => %s_%d (k %% %d)' % (j, name, j, B) for j in range(m // B + 1)] + ['  | _ => %s' % dflt, '']


def join(sk, f):
    return '⟨%s,\n %s⟩' % (join(sk[3], f), join(sk[4], f)) if sk[0] == 'n' else f(sk[1])


def table(t, name):
    m = re.search(r'^noncomputable def %s : Nat → (\S+)\n((?:  \| [^\n]*\n)+)' % name, t, re.M); D = {}; d = None
    for l in m.group(2).split('\n'):
        a = re.match(r'  \| (\d+|_) => (.*)$', l)
        if a: D.update({int(a.group(1)): a.group(2)}) if a.group(1) != '_' else None; d = a.group(2) if a.group(1) == '_' else d
    return m, m.group(1), D, d


def split(RT, rt_text, KT=None, kt_text=None, ML=600):
    """{module: text}; KT None: only the files of the tree"""
    name, t, out = RT.split('.')[-1], rt_text, {}

    def write(lv, m, x):
        out[m] = x
    ns = t.index('\nnamespace %s\n' % RT); imp = re.findall(r'^import \S+$', t[:ns], re.M); opt = '\n'.join(re.findall(r'^set_option [^\n]*$', t[:ns], re.M)); opn = re.search(r'^open [^\n]*$', t[ns:], re.M).group(0); doc = re.search(r'^/-! .*?-/', t[:ns], re.M | re.S).group(0)
    T = tree(re.search(r'^noncomputable def t : STree := ([^\n]*)$', t, re.M).group(1)); _, _, CF, dcf = table(t, 'cf'); _, _, CB, dcb = table(t, 'cb'); sk, F = frontier(T, ML); G = groups(F, ML)
    h = re.search(r'^theorem TQ : (WT1L\.TreeOKP (\S+) (\S+) cf cb (\(fun B => [^\n]*? = true\))) t (\S+) :=\n', t, re.M); j = re.search(r'^theorem root ', t, re.M).start(); PF = pairs(t[h.end():j].strip()); C0 = h.group(5)
    box = lambda p: '(%s)' % C0 if not p else '(%s.%s %s %s)' % (box(p[:-1]), p[-1][0], p[-1][1], p[-1][2])
    # leaf data in tree order
    leafp = {}

    def walk(t, q):
        if t[0] == 'n': walk(t[3], q[0]); walk(t[4], q[1])
        elif t[0] == 'c': leafp[t[1]] = q
        else: leafp[id(t)] = q
    walk(T, PF)
    H = lambda ims, extra='': '\n'.join(ims) + '\n\n' + opt + '\n\n' + extra + '\nnamespace %s\n\n%s\n\n' % (RT, opn)
    rd = 'WT1L.FQ.RtD.' + name; tl = ['noncomputable def t_%d : STree := %s\n' % (i, lit(f[0])) for i, f in enumerate(F)]; sl = lambda s: '(.node %s %s %s %s)' % (s[1], s[2], sl(s[3]), sl(s[4])) if s[0] == 'n' else 't_%d' % s[1]
    write(0, rd, H(['import FCK1.Big'] + imp, '/-! # %s (c143mch1 split_big_v1): definitions of the root %s in two levels: tree in %d subtrees, %d leaves. -/\n' % (rd, RT, len(F), count(T))) + '\n'.join(tl) + '\nnoncomputable def t : STree := %s\n\n' % sl(sk) + '\n'.join(two('cf', 'KDataT', CF, dcf) + two('cb', 'LBoxK', CB, dcb)) + '\n' + LEM + '\nend %s\n' % RT)
    pm = []
    for gi, g in enumerate(G):
        m = 'WT1L.FQ.RtP%d.%s' % (gi, name); pm.append(m); x = []; seen = set(); sf = 'p%d' % gi      # a leaf can stand in several subtrees: names carry the number of the module
        for i in g:
            for k in sorted(set(certs(F[i][0])) - seen):
                seen.add(k); q = leafp[k]; assert isinstance(q, tuple) and q[1] == 'by decide +kernel', q; a = LF.match(q[0]); assert a, q[0][:200]; ch, k1, lk, k2, R, L = a.groups(); assert int(k1) == int(k2) == k
                x.append(('theorem c%d@ : cf %d = %s := by krfl\ntheorem b%d@ : cb %d = %s := by krfl\ntheorem f%d@ : WT1L.LeafOKP %s %s (cf %d) (cb %d) :=\n  leaf_bigP c%d@ b%d@ (WT1LB.FQOkD.leafOKP_of_okD %s (%s) rfl rfl (fun _ => rfl) %s %s %s %s)\n' % (k, k, CF[k], k, k, CB[k], k, ch, R, k, k, k, k, ch, CF[k], lk, CB[k], R, L)).replace('@', sf))
            pr = lambda t: '⟨%s,\n %s⟩' % (pr(t[3]), pr(t[4])) if t[0] == 'n' else '⟨f%d%s, FCK1.img_big b%d%s (by decide +kernel)⟩' % (t[1], sf, t[1], sf) if t[0] == 'c' else leafp[id(t)]
            x.append('theorem TQ_%d : %s t_%d %s :=\n %s\n' % (i, h.group(1), i, box(F[i][1]), pr(F[i][0])))
        write(1, m, H(['import %s' % rd]) + '\n'.join(x) + '\nend %s\n' % RT)
    write(2, RT, H(['import %s' % m for m in pm] + imp, doc + '\n') + 'theorem TQ : %s t %s :=\n %s\n\n' % (h.group(1), C0, join(sk, lambda i: 'TQ_%d' % i)) + t[j:])
    if KT is not None:
        t = kt_text; kn_ = KT.split('.')[-1]; ns = t.index('\nnamespace %s\n' % KT); imp = re.findall(r'^import \S+$', t[:ns], re.M); opt2 = '\n'.join(re.findall(r'^set_option [^\n]*$', t[:ns], re.M)); opn2 = re.search(r'^open [^\n]*$', t[ns:], re.M).group(0); doc2 = re.search(r'^/-! .*?-/', t[:ns], re.M | re.S).group(0)
        HK = lambda ims, extra='': '\n'.join(ims) + '\n\n' + opt2 + '\n\n' + extra + '\nnamespace %s\n\n%s\n\n' % (KT, opn2)
        KNM = lambda e: '.im true' if e.endswith('.kce true)') else '.im false' if e.endswith('.kce false)') else '.re' if e.endswith('.kre') else '.rp' if e.endswith('.krp') else None
        ZB = {}; Z = re.compile(r'^theorem (z(\d+)_\w+) : C147LB\.posTc \((.*)\) (\(WKL1\.PC\.K\.[^)]*\)|WKL1\.PC\.K\.\S+) = true := by\n(?:  [^\n]*\n)+', re.M)
        for m in Z.finditer(t): ZB[m.group(1)] = (int(m.group(2)), m.group(3), KNM(m.group(4)), m.group(0))
        kd = 'WT1L.FQ.KtD.' + kn_; body = []; res = {}; tr = {}; kind = {}
        for th, rs, kf, S in (('tS', 'resS', 'kk', 'S'), ('tN', 'resN', 'kn', 'N')):
            g = re.search(r'^theorem %s : (\S+ \S+ \S+ \S+ %s \(fun k => k ∈ %s\)) (\S+) :=\n(.*?)\n(?=\n*(?:theorem|/--|noncomputable|end) )' % (th, kf, rs), t, re.M | re.S); assert g, th
            mm, ty, KD, dk = table(t, kf); used = [ZB[a] + (a,) for a in dict.fromkeys(re.findall(r'\(Or\.inr (z\w+)\)', g.group(3)))]; ks = {u[2] for u in used}; rl = re.search(r'^noncomputable def %s : List Nat := \[([^\]]*)\]$' % rs, t, re.M); body.append(rl.group(0) + '\n'); L = [int(v) for v in rl.group(1).split(',')] if rl.group(1).strip() else []
            if len(ks) <= 1: v = ks.pop() if ks else ('.re' if S == 'S' else '.rp'); body.append('noncomputable def %s : Nat → %s := fun _ => %s\n' % (kf, ty, v)); e2 = 'rfl'
            else: body += two(kf, ty, KD, dk); e2 = '(by krfl)'
            if L: M = sum(1 << k for k in set(L)); body.append('theorem M%s : FCK1.bitsOf %s = 0x%x := by decide +kernel\n' % (S, rs, M))
            res[S] = set(L); lp = {}; Q = pairs(g.group(3).strip())

            def wk(t, q):
                if t[0] == 'n': wk(t[3], q[0]); wk(t[4], q[1])
                else: lp[t[1] if t[0] == 'c' else id(t)] = q
            wk(T, Q); tr[S] = (g.group(1), g.group(2), lp, e2, {u[0]: u for u in used})
        write(3, kd, HK(['import FCK1.BigK', 'import %s' % rd] + [i for i in imp if RT not in i], '/-! # %s (c143mch1 split_big_v1): residue lists and kinds of %s. -/\n' % (kd, KT)) + '\n'.join(body) + '\nend %s\n' % KT); km = []
        for gi, g in enumerate(G):
            m = 'WT1L.FQ.KtP%d.%s' % (gi, kn_); km.append(m); x = []; seen = set(); sf = 'p%d' % gi
            for i in g:
                for S in 'SN':
                    st, rt_, lp, e2, U = tr[S]
                    for k in sorted(set(certs(F[i][0]))):
                        q = lp[k]; a = re.fullmatch(r'\(Or\.inr (z\w+)\)', q)
                        if a:
                            kk_, D, kd_, txt = ZB[a.group(1)]
                            zn = a.group(1) + sf
                            if a.group(1) not in seen: x.append(txt.replace('theorem %s ' % a.group(1), 'theorem %s ' % zn, 1)); seen.add(a.group(1))
                            if ('c', k) not in seen: x.append('theorem c%d%s : %s.cf %d = %s := by krfl\n' % (k, sf, RT, k, D)); seen.add(('c', k))
                            lem = {'S': {'.im true': 'killS_im (sg := true)', '.im false': 'killS_im (sg := false)', '.re': 'killS_re'}, 'N': {'.im true': 'killN_im (sg := true)', '.im false': 'killN_im (sg := false)', '.rp': 'killN_rp'}}[S][kd_]
                            x.append('theorem u%s%d%s : %s (.cert %d) := FCK1.%s c%d%s %s %s\n' % (S, k, sf, st, k, lem, k, sf, e2, zn)) if ('u' + S, k) not in seen else None; seen.add(('u' + S, k))
                    ar = lambda t: ar(t[3]) and ar(t[4]) if t[0] == 'n' else t[0] == 'c' and lp[t[1]].startswith('(Or.inl ')
                    pk = lambda t: '(FCK1.res%s_tree M%s (by decide +kernel))' % (S, S) if ar(t) else '⟨%s,\n %s⟩' % (pk(t[3]), pk(t[4])) if t[0] == 'n' else 'u%s%d%s' % (S, t[1], sf) if t[0] == 'c' else lp[id(t)]
                    x.append('theorem t%s_%d : %s %s.t_%d :=\n %s\n' % (S, i, st, RT, i, pk(F[i][0])))
            write(4, m, HK(['import %s' % kd]) + '\n'.join(x) + '\nend %s\n' % KT)
        e = re.search(r'^theorem kS : ', t, re.M).start()
        write(5, KT, HK(['import %s' % m for m in km] + imp, doc2 + '\n') + '\n\n'.join('theorem t%s : %s %s :=\n %s' % (S, tr[S][0], tr[S][1], join(sk, lambda i, S=S: 't%s_%d' % (S, i))) for S in 'SN') + '\n\n' + t[e:])
    return out
