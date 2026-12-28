"""f_kill.py: the Lean texts of the family WDL1.F.Kt, written from the tree of the root (record of f_text.text_Rt) and one letter a leaf and side.

A file says for every leaf of a root why a block of masses with this branch on the set side (S) or with its mirror image on the partner side (N) is dead: one sign.
Letters: 'T' | 'F' sign of the imaginary part, 'r' (S) | 'p' (N) sign of the real part, '-' left over (listed in resS / resN);
small letters 't' 'f' 'e' (S) and 't' 'f' 'q' (N): the sign is taken from a theorem of another file, given in the order of the tree.
Editions: '' plain; 'v2' the same with plain definitions (first files); 'q' packed sign checks first; 'big' for trees with many leaves.
"""
import re
from f_text import HA, key, term

CE = {'T': '.im true', 'F': '.im false', 'r': '.re', 'p': '.rp', 't': '.im true', 'f': '.im false', 'e': '.re', 'q': '.rp'}
ZN = {'T': ('kceT', 'T'), 'F': ('kceF', 'F'), 'r': ('kre', 're'), 'p': ('krp', 'rp')}


def walk(t, leaf, ind=1):
    pad = '  ' * ind
    if t[0] == 'cert':
        return pad + leaf(t[1])
    if t[0] == 'drop':
        return pad + 'trivial'
    return '%s⟨\n%s,\n%s⟩' % (pad, walk(t[3], leaf, ind + 1), walk(t[4], leaf, ind + 1))


def order(t):
    out, st = [], [t]
    while st:
        x = st.pop()
        if x[0] == 'cert':
            out.append(x[1])
        elif x[0] == 'node':
            st += [x[4], x[3]]
    return out


def base_text(mod, r, k):
    kj, c = key(mod)
    rt, cb, vt, S, N = k['rt'], r['cb'], k['vt'], k['S'], k['N']
    inst = '%s.ChI.%s.chart%s%s' % (r['cns'], r['tag'], r['T'], r['sg'])
    kinst, km = 'WKL1.PC.KR.%s.kill_chart%s%s' % (vt, r['T'], r['sg']), 'WKL1.PC.K.%s' % vt
    ce = {'T': '(%s.kce true)' % km, 'F': '(%s.kce false)' % km, 'r': km + '.kre', 'p': km + '.krp'}
    n = len(S)
    od = order(r['tree'])
    pt = {(i, s): x for s, q, l in (('S', S, k.get('ptS', ())), ('N', N, k.get('ptN', ()))) for i, x in zip([i for i in od if q[i] in 'tfeq'], l)}
    kp, ch = bool(pt), '%s.Ch.%s' % (r['cns'], r['tag'])
    resS, resN = [i for i in range(n) if S[i] == '-'], [i for i in range(n) if N[i] == '-']
    B = ['', 'open HA1.GK HA1.GK.TM2 L8B.F1.Iv RCLOC RCLOC.EdgeW C143L1 GBQ1E1C WCC1 WDL1', '']
    for i in range(n):
        x = r['leaves'][i]
        for z in sorted({q for q in S[i] + N[i] if q in ZN}, key=lambda q: ZN[q][0]):
            B += ['theorem z%d_%s : C147LB.posTc (%s) %s = true := by' % (i, ZN[z][1], term(x[3] == 'pf', x[0] + '.', x[2], ch), ce[z]), '  decide +kernel', '']
    B += ['noncomputable def resS : List Nat := [%s]' % ', '.join(map(str, resS)), 'noncomputable def resN : List Nat := [%s]' % ', '.join(map(str, resN)), 'noncomputable def kk : Nat → WCC1.LK']
    B += ['  | %d => %s' % (i, CE[S[i]]) for i in range(n) if S[i] != '-'] + ['  | _ => .re', 'noncomputable def kn : Nat → WDL1.NK']
    B += ['  | %d => %s' % (i, CE[N[i]]) for i in range(n) if N[i] != '-'] + ['  | _ => .rp', '']

    def cert(i, s):
        q = (S if s == 'S' else N)[i]
        if q == '-':
            return '(Or.inl (show %d ∈ res%s by decide))' % (i, s)
        if q in ZN:
            return ('(Or.inr (Or.inl z%d_%s))' if kp else '(Or.inr z%d_%s)') % (i, ZN[q][1])
        return '(Or.inr (Or.inr (%s %s.k%d)))' % (pt[(i, s)], r['leaves'][i][0], r['leaves'][i][2])
    x = 'kp' if kp else ''
    B += ['theorem tS : TreeKillPD2%s %s %s %s.cf kk (fun k => k ∈ resS) %s.t :=' % (x, inst, kinst, rt, rt), walk(r['tree'], lambda i: cert(i, 'S')), '',
          'theorem tN : TreeNegPD2%s %s %s %s.cf kn (fun k => k ∈ resN) %s.t :=' % (x, inst, kinst, rt, rt), walk(r['tree'], lambda i: cert(i, 'N')), '']
    I = 'treeImgD2 %s %s.cf %s.cb %s.t %s.C' % (inst, rt, rt, rt, cb)
    L = 'leafImgD2 %s (%s.cf k) (%s.cb k)' % (inst, rt, rt)
    B += ['theorem kS : ∀ b ∈ %s, RCLOC.BlockDead b ∨ ∃ k, k ∈ resS ∧ b ∈ %s :=' % (I, L), '  partS_treeD2%s %s %s _ %s.cf %s.cb _ kk (fun k => k ∈ resS) %s.t %s.C %s.T tS' % (x, inst, kinst, rt, rt, rt, cb, rt), '',
          'theorem kN : ∀ b ∈ K03HG.Cover.negSet (%s), RCLOC.BlockDead b ∨' % I, '    ∃ k, k ∈ resN ∧ b ∈ K03HG.Cover.negSet (%s) :=' % L,
          '  partN_treeD2%s %s %s _ %s.cf %s.cb _ kn (fun k => k ∈ resN) %s.t %s.C %s.T tN' % (x, inst, kinst, rt, rt, rt, cb, rt), '',
          '/-- the residue leaf sets of this root (set side and partner side) -/', 'noncomputable def RR : Set (Set RG.BK) := {s | ∃ k ∈ resS, s = %s} ∪' % L, '  {s | ∃ k ∈ resN, s = K03HG.Cover.negSet (%s)}' % L, '',
          'theorem kSR : ∀ b ∈ %s, RCLOC.BlockDead b ∨ ∃ r ∈ RR, b ∈ r := by' % I, '  intro b hb', '  rcases kS b hb with h | ⟨k, hk, hb2⟩', '  · exact Or.inl h', '  · exact Or.inr ⟨%s, Or.inl ⟨k, hk, rfl⟩, hb2⟩' % L, '',
          'theorem kNR : ∀ b ∈ K03HG.Cover.negSet (%s), RCLOC.BlockDead b ∨ ∃ r ∈ RR, b ∈ r := by' % I, '  intro b hb', '  rcases kN b hb with h | ⟨k, hk, hb2⟩', '  · exact Or.inl h',
          '  · exact Or.inr ⟨K03HG.Cover.negSet (%s), Or.inr ⟨k, hk, rfl⟩, hb2⟩' % L, '']
    H = ['import WDL1.KillPart%s' % ('V2' if kp else 'V1'), 'import C143L1.CheckV1', 'import %s' % rt, 'import WKL1.PC.KR.%s' % vt] + ['import %s' % m for m in k.get('mods', ())] + ['', *HA, '']
    if kp:
        doc = '/-! # %s (wcDiagL1 emit_kill_v4): point-level kills of root %s (%d leaves, variant %s; P-centre kills: set %d, partner %d; residue: set %d, partner %d). -/' % (
            mod, kj, n, vt, sum(s == 'S' for i, s in pt), sum(s == 'N' for i, s in pt), len(resS), len(resN))
    else:
        doc = '/-! # %s (wcDiagL1 emit_kill_v3): point-level kills of root %s (%d leaves, variant %s; residue: set %d, partner %d). -/' % (mod, kj, n, vt, len(resS), len(resN))
    return '\n'.join(H + [doc, '', 'namespace %s' % mod] + B + ['end %s' % mod, '', '#print axioms %s.kSR' % mod, '#print axioms %s.kNR' % mod]) + '\n'


Z = re.compile(r'^(theorem \w+ : C147LB\.posTc [^\n]* = true := by)\n  decide \+kernel$', re.M)


def packed(t):
    """edition 'q': the packed sign checks stand first"""
    x, n = Z.subn(r'\1\n  first\n  | exact RT0A.P384.posTc_of_posG _ _ (by decide +kernel)\n  | exact RT0A.P512.posTc_of_posG _ _ (by decide +kernel)\n  | decide +kernel', t)
    if n:
        k = max(m.end() for m in re.finditer(r'^import .*\n', x, re.M))
        x = x[:k] + 'import RT0A.P384.GenV1\nimport RT0A.P512.GenV1\n' + x[k:]
        i = x.index('set_option Elab.async false\n') + len('set_option Elab.async false\n')
        x = x[:i] + 'set_option linter.unusedTactic false\nset_option linter.unreachableTactic false\n' + x[i:]
    return x


Z2 = re.compile(r'^theorem (z(\d+)_\w+) : C147LB\.posTc \((.*)\) (\(WKL1\.PC\.K\.[^)]*\)|WKL1\.PC\.K\.\S+) = true := by$', re.M)


def kind(e):
    return '.im true' if e.endswith('.kce true)') else '.im false' if e.endswith('.kce false)') else '.re' if e.endswith('.kre') else '.rp' if e.endswith('.krp') else None


def pairs(s):
    """the tree proof as nested pairs, a leaf is its text"""
    pos = 0

    def go():
        nonlocal pos
        while s[pos] in ' \n':
            pos += 1
        if s[pos] == '⟨':
            pos += 1
            a = go()
            while s[pos] in ' \n':
                pos += 1
            pos += 1
            b = go()
            while s[pos] in ' \n':
                pos += 1
            pos += 1
            return (a, b)
        i, d = pos, 0
        while pos < len(s):
            c = s[pos]
            if c in '(⟨':
                d += 1
            elif c in ')⟩':
                if d == 0:
                    break
                d -= 1
            elif c == ',' and d == 0:
                break
            pos += 1
        return s[i:pos].strip()
    return go()


def big(t, sg=True):
    """edition 'big' of a packed text: each look-up in a small theorem of its own; sg: the sign is written out where a side has both kinds"""
    z = {m.group(1): (int(m.group(2)), m.group(3), kind(m.group(4))) for m in Z2.finditer(t)}
    rt = re.search(r'^import (\S+\.Rt\.\S+)$', t, re.M).group(1)
    dec, seen, new, kinds_all = [], set(), {}, {}
    for th, kd, S in (('tS', 'kk', 'S'), ('tN', 'kn', 'N')):
        g = re.search(r'^theorem %s : [^\n]* :=\n(.*?)\n(?=\n*(?:theorem|/--|noncomputable|end) )' % th, t, re.M | re.S)
        used = [(z[a][0], a) for a in dict.fromkeys(re.findall(r'\(Or\.inr (z\w+)\)', g.group(1)))]
        kinds = {z[a][2] for k, a in used}
        kinds_all[S] = set(kinds)
        ent = re.search(r'^noncomputable def %s : Nat → (\S+)\n((?:  \| [^\n]*\n)+)' % kd, t, re.M)
        if len(kinds) <= 1:
            v = kinds.pop() if kinds else ('.re' if S == 'S' else '.rp')
            nd, e2 = 'noncomputable def %s : Nat → %s := fun _ => %s\n' % (kd, ent.group(1), v), 'rfl'
        else:
            nd, e2 = ent.group(0), '(by krfl)'
        new[kd] = (ent.group(0), nd)
        hd = re.search(r'^theorem %s : (\S+ \S+ \S+ \S+ \S+ \(fun k => k ∈ res%s2?\)) \S+ :=$' % (th, S), t, re.M).group(1)
        for k, a in used:
            D, kn = z[a][1], z[a][2]
            if k not in seen:
                seen.add(k)
                dec.append('theorem c%d : %s.cf %d = %s := by krfl' % (k, rt, k, D))
            lem = {'S': {'.im true': 'killS_im', '.im false': 'killS_im', '.re': 'killS_re'}, 'N': {'.im true': 'killN_im', '.im false': 'killN_im', '.rp': 'killN_rp'}}[S][kn]
            if sg and len(kinds_all[S]) > 1 and kn.startswith('.im '):
                lem += ' (sg := %s)' % kn[4:]
            dec.append('theorem u%s%d : %s (.cert %d) := FCK1.%s c%d %s %s' % (S, k, hd, k, lem, k, e2, a))
        P = pairs(g.group(1))
        rl = re.search(r'\(show \d+ ∈ (\w+) by decide', g.group(1))
        if rl:
            rl, M = rl.group(1), 0
            for k in re.search(r'^noncomputable def %s : List Nat := \[([^\]]*)\]$' % rl, t, re.M).group(1).split(','):
                M |= 1 << int(k)
            dec.append('theorem M%s : FCK1.bitsOf %s = 0x%x := by decide +kernel' % (S, rl, M))

        def allres(p):
            return allres(p[0]) and allres(p[1]) if isinstance(p, tuple) else p.startswith('(Or.inl ')

        def txt(p, ind):
            s = '  ' * ind
            if rl and allres(p):
                return '%s(FCK1.res%s_tree M%s (by decide +kernel))' % (s, S, S)
            if isinstance(p, tuple):
                return '%s⟨\n%s,\n%s⟩' % (s, txt(p[0], ind + 1), txt(p[1], ind + 1))
            m = re.fullmatch(r'\(Or\.inr z(\d+)_\w+\)', p)
            return s + ('u%s%s' % (S, m.group(1)) if m else p)
        new[th] = (g.group(0), g.group(0)[:g.group(0).index(' :=\n') + 4] + txt(P, 1) + '\n')
    x = t
    for a, b in new.values():
        assert x.count(a) == 1
        x = x.replace(a, b, 1)
    i = re.search(r'^theorem tS : ', x, re.M).start()
    return 'import FCK1.BigK\n' + x[:i] + '\n'.join(dec) + '\n\n' + x[i:]


def text_Kt(mod, r, k):
    t = base_text(mod, r, k)
    if k['ed'] == 'v2':
        return t.replace('\nnoncomputable def ', '\ndef ').replace(' (wcDiagL1 emit_kill_v3): ', ' (wcDiagL1 emit_kill_v2): ')
    if k['ed'] in ('q', 'big', 'big0'):
        t = packed(t)
    if k['ed'] in ('big', 'big0'):
        t = big(t, k['ed'] == 'big')
    return t


LF = re.compile(r'⟨(FCK1\.leafOKD2_of_okD|leafOKD2_of_K3v4|leafOKD2_of_Q3) (\S+) \(cf (\d+)\) rfl rfl \(fun _ => rfl\) (\(by first \| exact (\S+) \| exact FCK1\.okD_of_(?:K3|Q3) \S+\)|\S+) \(cb (\d+)\) (\S+) (\(\S+\.cAll \d+ \(by decide\)\)|\(\S+\.cGood \d+ \(by decide\) \(by decide\)\)), by decide \+kernel⟩')


def big_root(t):
    """edition 'big' of a tree file Rt: each look-up of a certificate and of a box in a small theorem of its own"""
    cf = dict(re.findall(r'^  \| (\d+) => ((?:C143T3P1\.CP\.DofPf|DofP) [^\n]*)$', t, re.M))
    cb = dict(re.findall(r'^  \| (\d+) => (⟨[^\n]*⟩)$', t, re.M))
    seen, dec = set(), []

    def f(m):
        lem, ch, k, lk, lk1, k2, R, L = m.groups()
        if not lk.startswith('('):
            lk = '(by first | exact %s | exact FCK1.okD_of_%s %s)' % (lk, 'Q3' if lem == 'leafOKD2_of_Q3' else 'K3', lk)
        if k not in seen:
            seen.add(k)
            dec.append('theorem c%s : cf %s = %s := by krfl\ntheorem b%s : cb %s = %s := by krfl\ntheorem f%s : LeafOKD2 %s %s (cf %s) (cb %s) :=\n  FCK1.leaf_big c%s b%s (FCK1.leafOKD2_of_okD %s (%s) rfl rfl (fun _ => rfl) %s %s %s %s)\n' % (
                k, k, cf[k], k, k, cb[k], k, ch, R, k, k, k, k, ch, cf[k], lk, cb[k], R, L))
        return '⟨f%s, FCK1.img_big b%s (by decide +kernel)⟩' % (k, k)
    i = re.search(r'^theorem T : TreeOKD2 ', t, re.M).start()
    j = re.search(r'^theorem root ', t, re.M).start()
    body = LF.sub(f, t[i:j])
    x = t[:i] + '\n'.join(dec) + '\n' + body + t[j:]
    for m in ('FCK1.Big', 'FCK1.Q3', 'FCK1.Face'):
        if 'import %s\n' % m not in x:
            x = 'import %s\n' % m + x
    return x
