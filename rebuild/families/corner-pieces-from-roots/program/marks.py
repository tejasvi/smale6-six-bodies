"""marks.py: puts the numbers of the records back into the skeleton of a text. A row of a record = (z0: 14 doubles, r: 14 radii, dH: 14 small numbers, ell: 14 numbers or None, fix: list of (place, difference), mostly empty).
Three forms:  L  the light form, one packed number a record (mark @L);  R  packed decimal numbers (marks @cR @cI @V @rR @rI @Y @Y1);  B  plain lists (marks @Q0 .. @Q6 @cR @cI @V @rR @rI @Y @Y1 @ell @rl @rh @il @ih)."""
import re
import crec as C, branch as B
MARKED = re.compile(r'nat_lit @L⟩|=> @cR$|:= @Q0$', re.M)
MARK = re.compile(r'@([A-Za-z0-9]+)')
LIGHT = re.compile(r'def (r\d+) : KT4X\.CRec := ⟨([^,\n]+), ([^,\n]+), nat_lit @L⟩'); LKEY = re.compile(r'KT4X\.cA2? (\S+)\.k(\d+) (r\d+) ')
RKEY = re.compile(r'noncomputable def T\d+ : KDataT where\n.*\n.*\n  F := (?:\S+\.)?(\w+\.F\w+)\n  pc := fun t => (.*)\n  h := fun t => (.*)\n')
BKEY = re.compile(r'abbrev kfR := (\S+) ⟨(\d+), by decide⟩')
BOX = re.compile(r'def (bP|bh)(\d+) : Nat := nat_lit (0x[0-9a-f]+)')


def lanes(x, signed):
    M = (1 << 192) - 1
    return [((x >> (192 * i)) & M) - ((1 << 191) if signed else 0) for i in range(3)]


def boxes(lu):
    """the parameter boxes of a cell out of its text LU: name -> three integers"""
    return {m[1] + m[2]: lanes(int(m[3], 16), m[1] == 'bP') for m in BOX.finditer(lu)}


def box_of(s, bx, signed):
    return bx[s] if s in bx else lanes(int(s.split()[-1], 16), signed)


def together(items, kind, third=True, light=False):
    """the numbers of all records of a text, those of one chart together (branch.py): items = (Chart, centre, half-widths, root); for each: rows F, rows Q of the inverse (light: shift and rounded rows, else Y and Y1)"""
    out = [None] * len(items); G = {}
    for i, x in enumerate(items): G.setdefault(id(x[0]), []).append(i)
    for I in G.values():
        for i, (F, Y, Y1) in zip(I, B.numbers(items[I[0]][0], *([items[i][k] for i in I] for k in (1, 2, 3)), third, kind)): out[i] = (F, B.rounded(Y, Y1) if light else (Y, Y1))
    return out


def fill(text, rows, bx, chart, kind):
    """rows: iterator over the rows of this text; bx: boxes(); chart(module or name, index) -> Chart; kind: 'x' or 'h', the kind of matrix routines (write.py)"""
    rows = iter(rows)
    if '@L' in text:
        key = {m[3]: (m[1], int(m[2])) for m in LKEY.finditer(text)}   # the chart of a record stands in its theorem
        M = list(LIGHT.finditer(text)); R = [next(rows) for _ in M]; N = iter(together([(chart(*key[m[1]]), box_of(m[2], bx, True), box_of(m[3], bx, False), r[0]) for m, r in zip(M, R)], kind, light=True)); R = iter(R)

        def one(m):
            z0, r, dH, _, fix = next(R); h = box_of(m[3], bx, False); F, (s, U) = next(N); C.correct(fix, F, U); H = [a + b for a, b in zip(C.half_widths(F, r, h), dH)]
            return m[0].replace('@L', '0x%x' % C.light_number(F, s, U, r, H), 1)
        return LIGHT.sub(one, text)
    heavy = '@Q0' in text; o = []; p = 0; J = []; key = BKEY if heavy else RKEY
    for m in key.finditer(text):
        n = key.search(text, m.end()); s = text[m.start():n.start() if n else len(text)]
        if '@' not in s: continue
        if heavy: q = re.search(r'def pcL : List Int := (.*)\n.*def hL : List Int := (.*)\n', s); pc, h = [[int(x) for x in re.findall(r'-?\d+', q[g])] for g in (1, 2)]; ch = chart(m[1], int(m[2]))
        else: pc, h = C.undec(m[2]), C.undec(m[3]); ch = chart(m[1].replace('.F', '.', 1), None)
        J.append((ch, pc, h, next(rows)))
    N = iter(together([(ch, pc, h, r[0]) for ch, pc, h, r in J], kind, third=heavy)); J = iter(J)
    for m in key.finditer(text):
        # the marks of the record stand behind its key; the text up to the next key belongs to it
        o.append(text[p:m.start()]); p = m.start(); n = key.search(text, m.end()); e = n.start() if n else len(text); s = text[p:e]; p = e
        if '@' not in s: o.append(s); continue
        _, pc, h, (z0, r, dH, ell, fix) = next(J); F, (Y, Y1) = next(N); C.correct(fix, F, Y + [y for q in Y1 for y in q])
        if heavy:
            H = [a + b for a, b in zip(C.half_widths(F, r, h), dH)]; c = [f[0] for f in F]; W = {'Q%d' % j: C.shift_term(F[j], F[7 + j], pc) for j in range(7)}
            W.update(cR=C.list1(c[:7]), cI=C.list1(c[7:]), V=C.list2([f[1:4] for f in F]), rR=C.list1(r[:7]), rI=C.list1(r[7:]), Y=C.list2(Y), Y1=C.list3(Y1), ell=C.list1(ell), rl=C.list1([c[a] - H[a] for a in range(7)]), rh=C.list1([c[a] + H[a] for a in range(7)]), il=C.list1([c[a] - H[a] for a in range(7, 14)]), ih=C.list1([c[a] + H[a] for a in range(7, 14)]))
        else:
            c = [f[0] for f in F]
            W = dict(cR=C.dec1(c[:7], 'j'), cI=C.dec1(c[7:], 'j'), V=C.dec2([f[1:] for f in F], 'a', 't'), rR=C.dec1(r[:7], 'j'), rI=C.dec1(r[7:], 'j'), Y=C.dec2(Y, 'a', 'c'), Y1=C.dec3(Y1, 't', 'a', 'c'))
        o.append(MARK.sub(lambda k: W[k[1]] if k[1] in W else k[0], s))
    o.append(text[p:]); return ''.join(o)
