"""store.py: the leaves out of the tables data/leaves/*.xz

A table is a list of leaves, each of them eleven lines:
 1  a dictionary: mod, kind, src, beats, deep, u4, sd (see leaf.py); how: [sky, step] (records.c); groups: [family, chart, centre, half-widths]; count: records of each group;
    tbr, mbr: the breaks; U: the record of the disc, as it is printed; for leaf_v3 sub: the second index of each group instead of the breaks
 2  the numbers of the exclusion tests, one for each record
 3  first and last break of the box of each record in both parameters, four numbers each (empty for leaf_v3)
 4  for each record a letter: with how many binary places its solution is stored: PLACES['abc..'.index(letter)]
 5  the rounded solutions: how many hexadecimal digits each number has; the digits follow in line 6 (sign in the last bit)
 7  what must be added to the solution that Newton's method finds from there, in units of the last place, sign in the last bit, written like 5 and 6: digits in line 8
 9  the radii, written like 5 and 6; digits in line 10
11  corrections: record:place,units;place,units;.. (records.c)"""
import json, lzma, os, re
from fractions import Fraction as Fr
import bridge
from leaf import Leaf

DATA = os.path.join(bridge.DATA, 'leaves')
PLACES = (3, 5, 7, 9, 12, 16, 21, 27, 35, 45, 80)
LEN = '0123456789:;<=>?@[]^{|}~'


def index():
    """name of the leaf -> (table, place in it, names of its files behind the name of the leaf)"""
    with lzma.open(os.path.join(bridge.DATA, 'index.json.xz'), 'rt', encoding='ascii') as f:
        return json.load(f)


def table(name):
    with lzma.open(os.path.join(DATA, name + '.xz'), 'rt', encoding='ascii') as f:
        L = f.read().split('\n')
    return [L[i:i + 11] for i in range(0, len(L) - 1, 11)]


def numbers(lens, digits, signed):
    out, at = [], 0
    for c in lens:
        n = LEN.index(c)
        v = int(digits[at:at + n], 16) if n else 0
        at += n
        out.append((-(v >> 1) - 1 if v & 1 else v >> 1) if signed else v)
    return out


I = lambda v: '.ofNat %d' % v if v >= 0 else '.negSucc %d' % (-v - 1)
L1 = lambda v: '[' + ', '.join(map(I, v)) + ']'


def files(lines):
    """name of the file -> text, for a leaf; the five leaves of other printers (kind text) stand in data/texts.json.xz, with a mark in place of each record"""
    X = leaf(lines)
    if X.kind != 'text':
        return X.files()
    with lzma.open(os.path.join(bridge.DATA, 'texts.json.xz'), 'rt', encoding='ascii') as f:
        T = json.load(f)[X.mod]
    T['Data'] = re.sub('\x01(\\d+)\x02', lambda m: X.recs[int(m.group(1))]['text'], T['Data'])
    return {X.mod + n + '.lean': t for n, t in T.items()}


def leaf(lines):
    """the leaf with all its records as they are printed"""
    top = json.loads(lines[0])
    X = Leaf()
    X.mod, X.kind, X.src, X.beats, X.deep, X.u4, X.sd = [top[k] for k in ('mod', 'kind', 'src', 'beats', 'deep', 'u4', 'sd')]
    X.kc = [int(v) for v in lines[1].split()]
    ends = [int(v) for v in lines[2].split()]
    near, add, rad = numbers(lines[4], lines[5], True), numbers(lines[6], lines[7], True), numbers(lines[8], lines[9], False)
    fixes = {}
    for w in lines[10].split():
        i, _, v = w.partition(':')
        fixes[int(i)] = [tuple(map(int, x.split(','))) for x in v.split(';')]
    sky, step = top['how']
    X.recs, X.gkeys, at = [], [], 0
    for g, ((fam, chart, pc, h), count) in enumerate(zip(top['groups'], top['count'])):
        n = bridge.CHART[chart][1]
        X.gkeys.append((fam, tuple(pc), tuple(h)))
        for _ in range(count):
            i = len(X.recs)
            q = PLACES['abcdefghijklmnop'.index(lines[3][i])]
            if q == 80:                                        # the solution itself
                root = near[at:at + 2 * n]
            else:
                w, u = bridge.solution(chart, sky, [v * 2.0 ** -q for v in near[at:at + 2 * n]], pc)
                root = [a + b * c for a, b, c in zip(w, add[at:at + 2 * n], u)]
            r = rad[at:at + 2 * n]
            at += 2 * n
            V, Y, Y1 = bridge.lists(chart, step if chart in ('L', 'B', 'X') else 0, sky, root, pc, fixes.get(i, ()))
            t = '{ pc := %s, h := %s, cR := %s, cI := %s, V := %s, rR := %s, rI := %s, Y := %s, Y1 := %s }' % (L1(pc), L1(h), L1(root[:n]), L1(root[n:]), V, L1(r[:n]), L1(r[n:]), Y, Y1)
            X.recs.append(dict(pc=pc, h=h, n=n, k=len(pc), text=t, _g=g, chart=chart))
    if X.kind == 'text':
        return X
    X.U = dict(top['U'], n=2)
    if X.kind == 'leaf_v3':
        X.boxes, X.subs = {}, {}
        for (fam, chart, pc, h), b in zip(top['groups'], top['sub']):
            X.boxes[chart, b] = (pc, h)
            X.subs.setdefault(chart, []).append(b)
        for r in X.recs:
            r['sub'] = top['sub'][r['_g']]
    else:
        for i, r in enumerate(X.recs):
            r['_ta'], r['_tbi'], r['_ma'], r['_mbi'] = ends[4 * i:4 * i + 4]
        X.tbr, X.mbr = [Fr(v) for v in top['tbr']], [Fr(v) for v in top['mbr']]
    return X
