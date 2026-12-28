import re, sys
CAP = 8 * 8192
RX = re.compile(r"^theorem ([LNMF])(\d+)_(\d*) : (Ex \(PtR \(.*\)\) B(\d+) U0) := (.*)$"); RUN = {'L': 'S0EZ.runL', 'N': "S0EZ.runL'", 'M': 'S0EZ.runM', 'F': 'S0EQ.runF'}
NUM = re.compile(r'-?\d+')
def pack(txt, n):
    v = [int(x) for x in NUM.findall(txt)]; assert len(v) == n, (len(v), n, txt[:100]); return v
def ptab(l):
    m = re.match(r'def (t\d+) : TB := (.*)$', l); v = pack(m.group(2), 139); r = 0
    for i, x in enumerate(v):
        y = x if i % 3 == 2 or i == 138 else x + (1 << 63); assert 0 <= y < 1 << 64; r |= y << 64 * i
    return 'def %s : TB := S0EQ.utb 0x%x' % (m.group(1), r)
def pwit(l):
    m = re.match(r'theorem tab\d+ : .* := (tab_of_aff|S0EY\.tab_of_affw) (⟨⟨[^⟩]*⟩(?:, ⟨[^⟩]*⟩)*⟩) ((?:⟨[^⟩]*⟩ )?t\d+ \(by decide \+kernel\))$', l); assert m, l[:200]; v = pack(m.group(2), 72); r = 0
    for i, x in enumerate(v): y = x + (1 << 63); assert 0 <= y < 1 << 64; r |= y << 64 * i
    return '%s (S0EQ.uwa 0x%x) %s' % ({'tab_of_aff': 'S0EZ.tab_of_aff', 'S0EY.tab_of_affw': 'S0EZ.tab_of_affw'}[m.group(1)], r, m.group(3))
def pbox(l):
    m = re.match(r'def (B\d+) : BX := (.*)$', l); v = pack(m.group(2), 6); r = 0
    for i, x in enumerate(v): y = x if i < 2 else x + (1 << 63); assert 0 <= y < 1 << 64; r |= y << 64 * i
    return 'def %s : BX := S0EQ.ubx 0x%x' % (m.group(1), r)
def cell(L, st):
    for z in ('leaf', 'quad', 'cut', 'chunk', 'up', 'base', 'bits'): st.setdefault(z, 0)
    """the lines of one cell (inside its namespace) -> new lines"""
    head, tree, tail, order = [], {}, [], []; tabs, cuts, ttx = {}, {}, {}; root = int(re.search(r'\) B(\d+) U0 := ex_tab', next(l for l in L if l.startswith('theorem ex '))).group(1)); st['cells'] = st.get('cells', 0) + 1
    for l in L:
        m = RX.match(l)
        if m:
            nm = m.group(1) + m.group(2) + '_' + m.group(3); tree[nm] = [m.group(1), int(m.group(2)), m.group(4), m.group(6), l]; order.append(nm); continue
        if l.startswith('theorem tab'):
            n = int(re.match(r'theorem tab(\d+)', l).group(1)); tabs[n] = pwit(l); head.append(('tab', n, l[:l.index(' := ')] + ' := ' + tabs[n])); continue
        m = re.match(r'theorem ck(\d+)_(\d+) : ', l)
        if m: head.append(('ck', int(m.group(1)), int(m.group(2)), l)); continue
        m = re.match(r'def T(\d+)_(\d+) : T := T\.c[sat] \S+ \(T\.use B(\d+) U0\) \(T\.use B(\d+) U0\)$', l) or re.match(r'def T(\d+)_(\d+) : T := T\.c[sat] \(-?\d+\) \(T\.use B(\d+) U0\) \(T\.use B(\d+) U0\)$', l)
        if m: cuts[int(m.group(1)), int(m.group(2))] = (int(m.group(3)), int(m.group(4))); ttx[int(m.group(1)), int(m.group(2))] = l.split(' := ', 1)[1]
        m = re.match(r'def T(\d+)_(\d+) : T := ', l)
        if m: head.append(('ck', int(m.group(1)), int(m.group(2)), l)); continue
        if l.startswith('def t'): l = ptab(l)
        elif re.match(r'def B\d+ : BX', l) and int(re.match(r'def B(\d+)', l).group(1)) != root: l = pbox(l)
        (tail if l.startswith('theorem rad') or l.startswith('/--') or l.startswith('theorem ex ') else head).append(l)
    box = {int(m.group(1)): m.group(2) for l in head if isinstance(l, str) for m in [re.match(r'def B(\d+) : BX := (.*)$', l)] if m}; first = {}
    box[root] = None
    for n in sorted(box, key=lambda n: (n not in tabs, n)): first.setdefault(box[n], n)
    can = {n: first[box[n]] for n in box}; acut = {}
    st['same'] = st.get('same', 0) + sum(1 for n in can if can[n] != n); BR = re.compile(r'\bB(\d+)\b'); fix = lambda l: BR.sub(lambda m: 'B%d' % can[int(m.group(1))], l)
    ncut = {}
    for (a, j), (b, c) in sorted(cuts.items()):
        d = acut.setdefault(can[a], {}); k = re.match(r'T\.c[sat] \S+', ttx[a, j]).group(0); d.setdefault(k, (len(d), can[b], can[c], fix(ttx[a, j])))
        if d[k][1:3] == (can[b], can[c]): ncut[a, j] = d[k][0]
    par = {}; opq = set()
    for nm in order:
        rg, n, ty, pf, l = tree[nm]
        m = re.match(r"S0EA\.leaf(L'?|M|H|F) tab(\d+) \((?:LEx\.run3?|MEx\.run|HEx\.run) 40 (0x[0-9a-f]+|\d+) \(by decide \+kernel\)\)$", pf)
        if m:
            assert int(m.group(2)) == n; v = int(m.group(3), 0); k = v.bit_length() - 1; v -= 1 << k; par[nm] = ('leaf', [(2, 3), (v, k)] if m.group(1) == 'H' else [(v, k)], k + (3 if m.group(1) == 'H' else 0)); st['leaf'] += 1; continue
        m = re.match(r"(?:S0EA\.leafL'?|NPCP1T\.leafLH'?) tab(\d+) \((?:LEx\.(?:sr|dt)|NPCP1T\.LHEx\.d[hx]) 0x[0-9a-f]+ \(by decide \+kernel\)\)$", pf)
        if m:
            assert int(m.group(1)) == n; opq.add(can[n]); par[nm] = ('opq', [], 10 ** 12); tree[nm][4] = l.replace(' tab%d (LEx.' % n, ' tab%d (LEx.' % can[n]).replace(' tab%d (NPCP1T.' % n, ' tab%d (NPCP1T.' % can[n]); st['opq'] = st.get('opq', 0) + 1; continue
        m = re.match(r"NPCP1T\.leafQ tab(\d+) N\d+_ \(by decide \+kernel\) \(by decide \+kernel\)$", pf)
        if m:
            assert int(m.group(1)) == n; opq.add(can[n]); par[nm] = ('opq', [], 10 ** 12); tree[nm][4] = l.replace(' tab%d N' % n, ' tab%d N' % can[n]); st['opq'] = st.get('opq', 0) + 1; continue
        m = re.match(r"NPCP1T\.leafF(?:L'?|M) tab(\d+) 0x[0-9a-f]+ \(by decide \+kernel\)$", pf)
        if m:
            assert int(m.group(1)) == n; opq.add(can[n]); par[nm] = ('opq', [], 10 ** 12); tree[nm][4] = l.replace(' tab%d 0x' % n, ' tab%d 0x' % can[n]); st['opq'] = st.get('opq', 0) + 1; continue
        m = re.match(r"Q11HQ\.leafQ'? tab(\d+) \(by decide \+kernel\)$", pf)
        if m:
            assert int(m.group(1)) == n; opq.add(can[n]); par[nm] = ('opq', [], 10 ** 12); tree[nm][4] = l.replace(' tab%d (by' % n, ' tab%d (by' % can[n]); st['opq'] = st.get('opq', 0) + 1; continue
        m = re.match(r"Q11HQ\.leafHR[30F]'? tab(\d+) \(?-?\d+\)? \(?-?\d+\)? ⟨[^⟩]*⟩ ⟨[^⟩]*⟩ ⟨[^⟩]*⟩ \(by decide \+kernel\)$", pf)
        if m:
            assert int(m.group(1)) == n; opq.add(can[n]); par[nm] = ('opq', [], 10 ** 12); tree[nm][4] = l.replace(' tab%d ' % n, ' tab%d ' % can[n]); st['opq'] = st.get('opq', 0) + 1; continue
        m = re.match(r"Q11HQ\.leafH[WX] tab(\d+) 40 0x[0-9a-f]+ \(by decide \+kernel\)$", pf)
        if m:
            assert int(m.group(1)) == n; opq.add(can[n]); par[nm] = ('opq', [], 10 ** 12); tree[nm][4] = l.replace(' tab%d 40 0x' % n, ' tab%d 40 0x' % can[n]); st['opq'] = st.get('opq', 0) + 1; continue
        m = re.match(r"S0EA\.leafR tab(\d+) (0x[0-9a-f]+|\d+) \(by decide \+kernel\)$", pf)
        if m:
            w = int(m.group(2), 0); assert int(m.group(1)) == n and w < 1 << 48; par[nm] = ('leaf', [(4, 3), (w, 48)], 51); st['leaf'] += 1; continue
        m = re.match(r"quad(L'?|N|F) \(by decide \+kernel\) (\S+) (\S+) (\S+) (\S+)$", pf)
        if m:
            ch = [m.group(i) for i in (2, 3, 4, 5)]; assert all(tree[c][1] == n for c in ch); par[nm] = ('quad', ch, 3 + sum(par[c][2] for c in ch)); st['quad'] += 1; continue
        m = re.match(r"cutB T(\d+)_(\d+) ck(\d+)_(\d+) ⟨(\S+), (\S+)⟩$", pf); assert m, 'line: ' + l[:200]
        a, j = int(m.group(1)), int(m.group(2)); ch = [m.group(5), m.group(6)]; ok = ncut.get((a, j), 9) < 3 and all(c in tree and tree[c][1] == b for c, b in zip(ch, cuts[a, j])); assert a == n
        par[nm] = ('cut', ch, 5 + sum(par[c][2] for c in ch) if ok else 10 ** 12, j, ncut.get((a, j))); st['cut'] += 1; st['nomerge'] = st.get('nomerge', 0) + (not ok)
    roots = re.search(r'ex_tab tab\d+ rad (\S+) (\S+) (\S+) (\S+)$', next(l for l in tail if l.startswith('theorem ex '))).groups(); keep, chunks, base = set(), [], set()
    def used(nm):
        s = [nm]
        while s:
            q = s.pop(); base.add(can[tree[q][1]])
            if par[q][0] != 'leaf': s += par[q][1]
    def pieces(nm, acc):
        s = [nm]
        while s:
            q = s.pop()
            if isinstance(q, tuple): acc.append(q); continue
            p = par[q]
            if p[0] == 'leaf': acc.extend(p[1])
            elif p[0] == 'quad': acc.append((7, 3)); s.extend(reversed(p[1]))
            else: acc.append((3 | p[4] << 3, 5)); s.extend(reversed(p[1]))
        return acc
    def lit(acc):
        while len(acc) > 1:
            acc = [(acc[i][0] | acc[i + 1][0] << acc[i][1], acc[i][1] + acc[i + 1][1]) if i + 1 < len(acc) else acc[i] for i in range(0, len(acc), 2)]
        v, k = acc[0]; st['bits'] += k; return v | 1 << k
    todo = list(roots); chunk = {}
    while todo:
        q = todo.pop()
        if par[q][2] <= CAP or par[q][0] == 'leaf': chunk[q] = lit(pieces(q, [])); used(q); st['chunk'] += 1
        else: keep.add(q); st['up'] += 1; todo += par[q][1]
    R = []; done = set()
    def emit(n):
        s = [(n, 0)]
        while s:
            m, f = s.pop()
            if m in done: continue
            al = sorted(acut.get(m, {}).values())[:3]; ch = [(c[1], c[2]) if c[1] in base and c[2] in base else None for c in al] + [None] * (3 - len(al))
            if not f: s.append((m, 1)); s += [(x, 0) for c in ch if c for x in c if x not in done]; continue
            done.add(m); st['base'] += 1; a = ' '.join('r%d r%d' % c if c else '.nil .nil' for c in ch); alt = ' '.join('(.mk (%s) (by decide +kernel) (fun _ a b => ⟨a, b⟩) g%d g%d)' % (al[j][3], *c) if c else '.no' for j, c in enumerate(ch))
            if m in tabs: R.extend(['def r%d : S0EQ.TR := .nd t%d %s' % (m, m, a), 'theorem g%d : S0EQ.Good U0 r%d B%d := .mk (%s) %s' % (m, m, m, tabs[m], alt)])
            else: R.extend(['def r%d : S0EQ.TR := .nt %s' % (m, a), 'theorem g%d : S0EQ.Good U0 r%d B%d := .mt %s' % (m, m, m, alt)])
    for n in sorted(base): emit(n)
    B, RN = [], []
    for nm in order:
        if nm in chunk: RN.append(("theorem %s : %s := %s g%d 0x%x (by decide +kernel)" % (nm, fix(tree[nm][2]), RUN[tree[nm][0]], can[tree[nm][1]], chunk[nm]), chunk[nm].bit_length()))
        elif nm in keep: B.append(fix(tree[nm][4]))
    up = {(tree[nm][1], par[nm][3]) for nm in keep if par[nm][0] == 'cut'}; tb = int(re.search(r'ex_tab tab(\d+) ', next(l for l in tail if l.startswith('theorem ex '))).group(1))
    head = [l if isinstance(l, str) else l[-1] for l in head if isinstance(l, str) or (l[0] == 'tab' and (l[1] == tb or l[1] in opq)) or (l[0] == 'ck' and (l[1], l[2]) in up)]
    use = set(can.values()); head = [fix(l) if re.match(r'(def T|theorem ck)', l) else l for l in head if not (re.match(r'def [Bt]\d+ : ', l) and int(re.match(r'def [Bt](\d+)', l).group(1)) not in use)]
    d = [l for l in head if re.match(r'def [Bt]\d+ : ', l)]; i0 = next((i for i, l in enumerate(head) if re.match(r'(def [BtT]\d|theorem )', l)), len(head))
    head = [l for l in head[:i0] if l not in set(d)] + d + [l for l in head[i0:] if not re.match(r'def [Bt]\d+ : ', l)]
    kd = lambda l: l.replace('by decide +kernel', 'by kd')
    return [kd(l) for l in head + R], [(kd(l), b) for l, b in RN], [kd(l) for l in B + tail]
