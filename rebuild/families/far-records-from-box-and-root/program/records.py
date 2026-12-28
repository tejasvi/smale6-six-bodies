"""records.py: puts the numbers of the records back into the skeleton of a text.
A record encloses one solution branch z(p) of a chart (seven complex unknowns, three real parameters) over a box. Its numbers follow from the seven equations of the chart, the box and the 14 doubles of the root (series.c); a row of the tables adds what a search has chosen: 14 radii, 14 numbers ell and a small difference of the 14 half-widths.
Three written forms: R packed numbers, first order; B plain lists, second and third order as terms in p - centre; E plain lists, second and third order as tables."""
import re
import charts as S, forms as C

KEY = re.compile(r'abbrev kfR := (\S+) ⟨(\d+), by decide⟩|(?:noncomputable )?def T\d+ : KDataT where\n.*\n.*\n  F := (?:\S+\.)?(\w+)\.F(\w+)\n  pc := fun t => (.*)\n  h := fun t => (.*)\n')
BOX = re.compile(r'def pcL : List Int := (.*)\n.*def hL : List Int := (.*)\n'); MARK = re.compile(r'@([A-Za-z0-9]+)'); NUM = re.compile(r'-?\d+')


class Record:
    """one record of a skeleton: the text from its key to the next key, its form, chart and box"""
    __slots__ = ('text', 'form', 'chart', 'pc', 'h')


def parts(text):
    """the skeleton in pieces: a string, or a Record"""
    M = list(KEY.finditer(text)); o = [text[:M[0].start()] if M else text]
    for a, m in enumerate(M):
        s = text[m.start():M[a + 1].start() if a + 1 < len(M) else len(text)]
        if '@' not in s: o.append(s); continue
        r = Record(); r.text = s; r.form = 'B' if '@Q0' in s else 'E' if '@C3' in s else 'R'
        if m[1]: q = BOX.search(s); r.chart = m[1] + ' ' + m[2]; r.pc, r.h = [[int(x) for x in NUM.findall(q[g])] for g in (1, 2)]
        else: r.chart = m[3] + '.' + m[4]; r.pc, r.h = C.undec(m[5]), C.undec(m[6])
        o.append(r)
    return o


def computed(items, chart):
    """items: list of (Record, root as 14 doubles, kind of the matrix routines 1 or 0, list of last digits); the numbers of all, those of one chart together: for each (F 14 rows, Y 14 rows, Y1 3 x 14 rows) as whole numbers"""
    out = [None] * len(items); G = {}
    for i, (r, z, sky, last) in enumerate(items): G.setdefault((r.chart, r.form != 'R', sky), []).append(i)
    for (c, third, sky), I in G.items():
        for i, x in zip(I, S.numbers(chart(c), [items[i][0].pc for i in I], [items[i][0].h for i in I], [items[i][1] for i in I], third, sky, [items[i][3] for i in I])): out[i] = x
    return out


def strings(rec, num, r, H, ell):
    """what stands at the marks of a record: name -> string"""
    F, Y, Y1 = num; c = [f[0] for f in F]
    if rec.form == 'R': return dict(cR=C.dec1(c[:7], 'j'), cI=C.dec1(c[7:], 'j'), V=C.dec2([f[1:4] for f in F], 'a', 't'), rR=C.dec1(r[:7], 'j'), rI=C.dec1(r[7:], 'j'), Y=C.dec2(Y, 'a', 'c'), Y1=C.dec3(Y1, 't', 'a', 'c'))
    W = dict(cR=C.list1(c[:7]), cI=C.list1(c[7:]), V=C.list2([f[1:4] for f in F]), rR=C.list1(r[:7]), rI=C.list1(r[7:]), Y=C.list2(Y), Y1=C.list3(Y1), ell=C.list1(ell))
    for k, a, s in (('rl', 0, -1), ('rh', 0, 1), ('il', 7, -1), ('ih', 7, 1)): W[k] = C.list1([c[j] + s * H[j] for j in range(a, a + 7)])
    if rec.form == 'B': W.update(('Q%d' % j, C.shift_term(F[j], F[7 + j], rec.pc)) for j in range(7))
    else: W.update(W=C.list3([C.table2(f[4:10]) for f in F]), C3=C.list4([C.table3(f[10:]) for f in F]))
    return W


def filled(rec, W): return MARK.sub(lambda m: W[m[1]], rec.text)
