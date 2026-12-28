"""blocks.py: the text of one block C143FoldHBlk..: a list of boxes ("members") of one or two pairs of solutions, a list of pieces that they cover, and for every two members that meet
a point certificate: at a common point of both there is exactly one pair of solutions, and it lies in both tubes.

A block is written in one of three forms:  5 = one certificate serves all members that meet at its point;  4 = one certificate for each two members, in the middle of what they have in
common, none where they only touch in a corner and a third member stands between them;  3 = the same without this exception."""
NS = 'Smale6AllMasses.C143NonReal.'
ONE = 1 << 60


def lit(n): return str(n) if n >= 0 else '(%d)' % n
def rect(b): return b.m2 - b.h2, b.m2 + b.h2, b.m3 - b.h3, b.m3 + b.h3
def interval(t): return '(Iv.mk %s %s)' % (lit(t[0]), lit(t[1]))


def place(b, x, y):
    """where the point (x, y) stands in the box, from -1 to 1, in units of 2^-60, rounded down and up"""
    p = (x - b.m2) * ONE; q = (y - b.m3) * ONE
    return (p // b.h2, -((-p) // b.h2)), (q // b.h3, -((-q) // b.h3))


def seeds(B, form, certificate):
    """B = the members of one pair.  Answers: certificates (texts), the seeds of each member, its detours, and for form 5 the points with the places of the members"""
    n = len(B); R = [rect(b) for b in B]; cps = []; sd = [[] for _ in B]; vs = [[] for _ in B]

    def common(i, j):
        a, b = R[i], R[j]
        return max(a[0], b[0]), min(a[1], b[1]), max(a[2], b[2]), min(a[3], b[3])
    sides, corners = [], []
    for i in range(n):
        for j in range(i + 1, n):
            a, b, c, d = common(i, j)
            if a <= b and c <= d: (corners if a == b and c == d and form > 3 else sides).append((i, j))
    edge = set(sides); via = {}
    for i, j in corners:
        a, b, c, d = common(i, j)
        for k in range(n):
            r = R[k]
            if k not in (i, j) and r[0] <= a and b <= r[1] and r[2] <= c and d <= r[3] and (min(i, k), max(i, k)) in edge and (min(k, j), max(k, j)) in edge:
                via[i, j] = k; break

    def middle(i, j):
        a, b, c, d = common(i, j)
        x, y = (a + b) // 2, (c + d) // 2
        text, good = certificate([B[i], B[j]], x, y)
        if min(good) <= 0: raise ValueError('no certificate')
        return x, y, text
    if form < 5:
        for i, j in sides + corners:
            if (i, j) in via: vs[i].append('ViaRec.mk %d %d' % (j, via[i, j])); continue
            x, y, text = middle(i, j); t = place(B[i], x, y); u = place(B[j], x, y)
            sd[i].append('SeedRec.mk %d %s %s cp_@%d %s %s %s %s' % (j, lit(x), lit(y), len(cps), interval(t[0]), interval(t[1]), interval(u[0]), interval(u[1]))); cps.append(text)
        return cps, sd, vs, None
    need = set(sides) | set(c for c in corners if c not in via); every = set(sides) | set(corners); cand = {}      # the order of these sets decides the order of the seeds
    for i, j in every:
        a, b, c, d = common(i, j)
        for x in (a, b):
            for y in (c, d):
                if (x, y) not in cand: cand[x, y] = [k for k in range(n) if R[k][0] <= x <= R[k][1] and R[k][2] <= y <= R[k][3]]
    cov = {}
    for c, s in cand.items(): t = set(s); cov[c] = set(p for p in need if p[0] in t and p[1] in t)
    open_ = set(need); done = set(); dead = set(); pts = []
    while open_:
        best = None; most = 0
        for c, s in cov.items():
            if c in dead: continue
            m = len(s & open_)
            if m > most or (m == most and m > 0 and best is not None and len(cand[c]) < len(cand[best])): best, most = c, m
        if best is None or most == 0: break
        x, y = best; aim = cov[best] & open_; mem = sorted(set(k for p in aim for k in p))
        while mem:
            text, good = certificate([B[k] for k in mem], x, y); bad = [k for k, g in zip(mem, good) if g <= 0]
            if not bad: break
            mem = [k for k in mem if k not in bad]
        ok = [p for p in aim if p[0] in mem and p[1] in mem]
        cov[best] = cov[best] - set(p for p in aim if not (p[0] in mem and p[1] in mem))
        if not ok: dead.add(best); continue
        more = [p for p in every if p[0] in mem and p[1] in mem and p not in done and p not in ok]
        used = sorted(set(k for p in ok + more for k in p)); pts.append((len(cps), x, y, used, ok + more)); cps.append(text)
        for p in ok + more: done.add(p)
        open_ -= set(ok) | set(more); cov[best] = cov[best] - set(ok) - set(more)
        if not cov[best] & open_: dead.add(best)
    for i, j in sorted(open_):
        x, y, text = middle(i, j); pts.append((len(cps), x, y, [i, j], [(i, j)])); cps.append(text); done.add((i, j))
    for i, j in corners:
        if (i, j) not in done and (i, j) in via: vs[i].append('ViaRec.mk %d %d' % (j, via[i, j]))
    at = {}
    for q, x, y, used, prs in pts:
        for k in used: at[q, k] = place(B[k], x, y)
        for i, j in prs:
            t, u = at[q, i], at[q, j]
            sd[i].append((q, j, 'SeedRec.mk %d %s %s cp_@%d %s %s %s %s' % (j, lit(x), lit(y), q, interval(t[0]), interval(t[1]), interval(u[0]), interval(u[1]))))
    return cps, sd, vs, (pts, at)


HEAD = '/-\n%s: block of %d chart-7 packed fold boxes (pairs %s), %d pieces, %s.\nfour : Four (pcSet pcs) V (V = union of the pairs foldV ms_p (ayN / SCALE)) via C143FoldHBlock7V%d.block_four%s.\n-/'


def text(name, form, pairs, pieces, member, certificate):
    """pairs = [('E' | 'F' | 'B', [(module, number), ..]), ..]; member(module, number) = its box"""
    refs = [r for _, L in pairs for r in L]; box = {r: member(*r) for r in refs}; low = min(b.m3 - b.h3 for b in box.values()); cps = []; S = {}; checks = 0
    for p, L in pairs:
        c, sd, vs, pt = seeds([box[r] for r in L], form, certificate); k = len(cps)
        if pt: pt = [(q + k, x, y, u, prs) for q, x, y, u, prs in pt[0]], {(q + k, m): v for (q, m), v in pt[1].items()}; sd = [[(q + k, j, s.replace('cp_@%d ' % q, 'cp_%d ' % (q + k))) for q, j, s in l] for l in sd]; checks += sum(len(u) for _, _, _, u, _ in pt[0])
        else: sd = [[s.replace('cp_@', 'cp_') if not k else _moved(s, k) for s in l] for l in sd]
        cps += c; S[p] = sd, vs, pt
    o = ['import C143FoldHBlock7V%d\nimport C143FoldHConsumer7V1' % form] + ['import ' + m for m in sorted(set(m for m, _ in refs))]
    o.append(HEAD % (name, len(refs), ','.join(p for p, _ in pairs), len(pieces), '%d shared seed points (%d member checks)' % (len(cps), checks) if form == 5 else '%d point-certificate seeds' % len(cps), 4 if form == 5 else 2, '4' if form == 5 else ''))
    o.append('set_option Elab.async false\nset_option maxHeartbeats 4000000\nset_option maxRecDepth 100000\n\nnoncomputable section\n'); o.append('namespace %s%s\n' % (NS, name))
    o += ['open ' + NS + x for x in ('FastCheckV2', 'FastArithSound', 'TM2CheckV1', 'FoldHPack7', 'FoldPairCheckC7cV1', 'CollarC.TreeG', 'CollarC.FoldCell', 'FoldHBlock7')] + ['']
    o += ['def cp_%d : FoldPairCert := %sFoldPairCheckC7cV1.FoldPairCert.mk %s\n' % (k, NS, c) for k, c in enumerate(cps)]
    o.append('def pcs : List (Int × Int × Int × Int) := [' + ', '.join('(%s, %s, %s, %s)' % tuple(map(lit, pc)) for pc in pieces) + ']\n'); o.append('def ayN : Int := %d\n' % low)
    for p, L in pairs:
        sd, vs, pt = S[p]; names = []; o.append('def ms%s : List FoldBoxCert7 := [\n  ' % p + ',\n  '.join('%s%s.D.getD %d dfltBox' % (NS, m, k) for m, k in L) + ']\n')
        for q, x, y, used, _ in pt[0] if pt else ():
            o.append('theorem kr%s_%d : checkFoldPairKraw %s 0 %s 0 cp_%d = true := by decide +kernel\n' % (p, q, lit(x), lit(y), q))
            o += ['theorem pm%s_%d_%d : ptMem (ms%s.getD %d dfltBox) %s %s cp_%d %s %s = true := by decide +kernel\n' % (p, q, k, p, k, lit(x), lit(y), q, interval(pt[1][q, k][0]), interval(pt[1][q, k][1])) for k in used]
        for k, l in enumerate(sd):
            if not l: names.append(('([] : List SeedRec)', 'rfl')); continue
            o.append('def sd%s_%d : List SeedRec := [%s]\n' % (p, k, ', '.join(s[2] if pt else s for s in l))); proof = ' by decide +kernel'
            if pt:
                proof = 'rfl'
                for q, j, _ in reversed(l): proof = '(all_cons_true (seedOK_of kr%s_%d pm%s_%d_%d pm%s_%d_%d) %s)' % (p, q, p, q, k, p, q, j, proof)
                proof = ' by\n  unfold sd%s_%d\n  exact %s' % (p, k, proof)
            o.append('theorem hs%s_%d : (sd%s_%d).all (fun s => seedOK (ms%s.getD %d dfltBox) (ms%s.getD s.j dfltBox) s) = true :=%s\n' % (p, k, p, k, p, k, p, proof)); names.append(('sd%s_%d' % (p, k), 'hs%s_%d' % (p, k)))
        o.append('def sd%s : List (List SeedRec) := [\n  ' % p + ',\n  '.join(a for a, _ in names) + ']\n'); chain = '(seedsAll_nil _ _)'
        for _, h in reversed(names): chain = '(seedsAll_cons_of %s %s)' % (h, chain)
        o.append('theorem hseeds%s : seedsAll ms%s sd%s 0 = true := by\n  unfold sd%s\n  exact %s\n' % (p, p, p, p, chain))
        if form > 3: o.append('def vs%s : List (List ViaRec) := [\n  ' % p + ',\n  '.join('[' + ', '.join(l) + ']' for l in vs) + ']\n'); o.append('theorem hl%s : blockLight2 ms%s sd%s vs%s pcs ayN = true := by decide +kernel\n' % (p, p, p, p))
        else: o.append('theorem hl%s : blockLight ms%s sd%s pcs ayN = true := by decide +kernel\n' % (p, p, p))
        h = 'List.forall_mem_nil _'
        for m, k in reversed(L): h = 'List.forall_mem_cons.2 ⟨checkFoldBox7_of_all %s%s.all_ok (FoldHConsumer7.getD_mem (by decide +kernel : %d < (%s%s.D).length)), %s⟩' % (NS, m, k, NS, m, h)
        o.append('theorem hms%s : ∀ b, b ∈ ms%s -> checkFoldBox7 b = true := by\n  unfold ms%s\n  exact %s\n' % (p, p, p, h))
        o.append('theorem four%s : Four (pcSet pcs) (foldV ms%s ((ayN : Real) / scaleR)) := block_four%d hl%s hseeds%s hms%s\n' % (p, p, min(form, 4), p, p, p))
    a = pairs[0][0]; V = 'def V : Set ((Real × Real) × (Fin 6 -> Complex)) := foldV ms%s ((ayN : Real) / scaleR)'
    if len(pairs) == 2: b = pairs[1][0]; o.append("/-- The block V = union of the two pairs' tubes. -/\n" + V % a + ' ∪ foldV ms%s ((ayN : Real) / scaleR)\n' % b); o.append('theorem four : Four (pcSet pcs) V := four_union four%s four%s\n' % (a, b))
    else: o.append(V % a + '\n'); o.append('theorem four : Four (pcSet pcs) V := four%s\n' % a)
    o.append('end %s%s\n' % (NS, name)); o.append('#print axioms %s%s.four' % (NS, name))
    return '\n'.join(o) + '\n'


def _moved(s, k):
    a, b = s.split('cp_@'); n, c = b.split(' ', 1)
    return '%scp_%d %s' % (a, int(n) + k, c)
