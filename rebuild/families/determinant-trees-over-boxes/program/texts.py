"""A whole text <-> its short form. In the short form four marks (the characters 1 to 5) enclose what is written shorter:
  1 .. 2   the boxes of a statement: letter of the way to write them, then lo hi of the four coordinates; several boxes in brackets
  3 .. 2   the trees of the proof, one for each of these boxes, as codes: S split, C contraction, D O L G P T E M the kinds of leaves (leaves.py), ! a term kept as it is
  4 .. 2   a contraction step between two theorems (box, smaller box, six inverse cubes)
  5 .. 2   any other box
  7 .. 2   a box and its tree in a theorem whose tree is packed into words of 4096 bits
Everything else stands as it is. shorten(text) makes the short form, lengthen(short form) the text."""
import collections
import re

import leaves as R
from leaves import K24, K30, WAYS, No, parse

HEX = '%02x'
BOX = re.compile(r'\((uBox4|u9Box4|Box4\.mk) ')
STAT = re.compile(r'(?:check[A-Za-z0-9]*Tree|Exists[A-Za-z0-9]*Boxes|BoxOK) (\d+) (?=[(\[])')
PROOF = re.compile(r'Exists\.intro (?=[(\[])')
CONTR = re.compile(r'exists_checkContract[A-Za-z0-9]* (\d+) (?=\()')
WORDS = re.compile(r'kdomp \S+ (\d+) (?=\()')
END = '] : List (List Nat))'
def unpack(n, w): m = (1 << w) - 1; v = [(n >> w * i) & m for i in range(8)]; return [-((x + 1) >> 1) if x & 1 else x >> 1 for x in v]
def read_box(x):
    a = x[2]
    if a[0] == 'uBox4': v = unpack(int(a[1]), 48); k = 'a'
    elif a[0] == 'u9Box4': v = unpack(int(a[1]), 56); k = 'b'
    elif a[0] == 'Box4.mk': v = []; [v.extend((int(q[2][1][2][0]) if isinstance(q[2][1], list) else int(q[2][1]), int(q[2][2][2][0]) if isinstance(q[2][2], list) else int(q[2][2]))) for q in a[1:]]; k = 'c'
    else: raise No
    return k, tuple((v[2 * i], v[2 * i + 1]) for i in range(4))
def tag(b): return ' '.join('%d %d' % p for p in b)
def pack_code(c):
    k = c[0]; rm = lambda e, q, ix: '%d%d%s' % (e, q, ''.join(str(ix[l]) for l in range(4) if l != q))
    if k in 'DOLGP': return k + ''.join(map(str, c[1:]))
    if k == 'T': return 'T' + rm(*c[1:4]) + str(c[4])
    if k == 'M': return 'M' + rm(*c[1:4]) + '%d%d' % (c[4], c[5])
    s = 'E' + rm(*c[1:4])
    for x in c[4]:
        if x[0] == 'r': s += 'rs'[x[3]] + HEX % x[1] + str(x[2])
        else: s += 'c' + HEX % x[1] + rm(*x[2:5]) + ('n' if x[5] is None else 'rs'[x[5][1]] + str(x[5][0]))
    return s + '.'
def unpack_code(s, p):
    k = s[p]; p += 1
    def rm(p):
        e, q = int(s[p]), int(s[p + 1]); v = [int(x) for x in s[p + 2:p + 5]]; v.insert(q, 0); return (e, q, tuple(v)), p + 5
    if k == 'D': return ['D'], p
    if k in 'OLP': return [k, int(s[p])], p + 1
    if k == 'G': return [k, int(s[p]), int(s[p + 1])], p + 2
    if k == 'T': r, p = rm(p); return ['T', *r, int(s[p])], p + 1
    if k == 'M': r, p = rm(p); return ['M', *r, int(s[p]), int(s[p + 1])], p + 2
    if k == 'E':
        r, p = rm(p); o = []
        while s[p] != '.':
            h = s[p]; i = int(s[p + 1:p + 3], 16); p += 3
            if h in 'rs': o.append(('r', i, int(s[p]), h == 's')); p += 1
            else:
                q, p = rm(p)
                if s[p] == 'n': o.append(('c', i, *q, None)); p += 1
                else: o.append(('c', i, *q, (int(s[p + 1]), s[p] == 's'))); p += 2
        return ['E', *r, o], p + 1
    raise ValueError('code ' + k)
WRAP = {'DomTree.ofV1': 'V', 'Det9T3Tree.ofDet9': 'W', 'Det9F2Tree.ofT3': 'X'}; UNWRAP = {v: k for k, v in WRAP.items()}
def halves(b, ax): lo, hi = b[ax]; m = (lo + hi) // 2; return b[:ax] + ((lo, m),) + b[ax + 1:], b[:ax] + ((m, hi),) + b[ax + 1:]
class Enc:
    def __init__(s, t): s.t = t; s.st = collections.Counter(); s.bad = []
    def plain(s, out, t):
        """text between the marked places; the boxes in it are written shorter"""
        p = 0
        for m in BOX.finditer(t):
            if m.start() < p: continue
            try: x = parse(t, m.start()); w, b = read_box(x)
            except (No, ValueError, IndexError, TypeError): continue
            if WAYS[w].box(b) != t[x[0]:x[1]]: continue
            out.append(t[p:x[0]]); out.append('\5' + w + tag(b) + '\2'); p = x[1]
        out.append(t[p:])
    def raw(s, x, why): s.st['kept ' + why] += 1; s.st['kept bytes'] += x[1] - x[0]; return '!%d,' % (x[1] - x[0]) + s.t[x[0]:x[1]]
    def tree(s, x, b, W, K, row):
        if not isinstance(x, list) or not isinstance(x[2][0], str): raise No
        a = x[2]; h = a[0]; T = s.t
        if h in WRAP: return WRAP[h] + s.tree(a[1], b, W, K, row)
        fam, _, op = h.partition('.')
        if op == 'split':
            ax = int(a[1]); p, q = halves(b, ax); return 'S%d%d' % ('Det8Tree DomTree Det9T3Tree Det9F2Tree'.split().index(fam), ax) + s.tree(a[2], p, W, K, row) + s.tree(a[3], q, W, K, row)
        if op == 'contractDzDet':
            f = 'Det8Tree DomTree Det9T3Tree Det9F2Tree'.split().index(fam); nb = read_box(a[2])[1]; s.st['contractions'] += 1
            try:
                L = R.Leaf(K, row, K.clamp(row, b)); d = L.det(); g = K.contract(L.bc, d)
                if g == nb and T[a[1][0]:a[1][1]] == W.ir3(L.ir3()) and T[a[2][0]:a[2][1]] == W.box(nb): return 'C%d' % f + s.tree(a[3], nb, W, K, row)
            except No: pass
            return 'c%d' % f + s.raw(a[1], 'ir3 of a contraction') + s.raw(a[2], 'box of a contraction') + s.tree(a[3], nb, W, K, row)
        c = R.leaf_code(x); s.st['leaves'] += 1
        if c is None: return s.raw(x, h)
        try: g = R.leaf_text(W, K, row, b, c)
        except (No, IndexError, KeyError, ZeroDivisionError, TypeError, ValueError) as e: s.bad.append((h, b, repr(e)[:80])); return s.raw(x, h + ' (not computed)')
        if g != T[x[0]:x[1]]: s.bad.append((h, b, g, T[x[0]:x[1]])); return s.raw(x, h + ' (differs)')
        s.st['leaves right'] += 1; return pack_code(c)
    def packed(s, x, b, K, row):
        """the code of a tree read out of its words"""
        if x[0] == 'S': p, q = halves(b, x[1]); return 'S1%d' % x[1] + s.packed(x[2], p, K, row) + s.packed(x[3], q, K, row)
        if x[0] == 'C':
            s.st['contractions'] += 1; L = R.Leaf(K, row, K.clamp(row, b)); g = K.contract(L.bc, L.det())
            if g != x[2] or same(L.ir3()) != same(x[1]): raise No
            return 'C1' + s.packed(x[3], g, K, row)
        s.st['leaves'] += 1; c = R.code_of(x); g = R.numbers(K, row, b, c)
        if same(g) != same(x): s.bad.append((x[0], b, repr(same(g)), repr(same(x)))); raise No
        s.st['leaves right'] += 1; return pack_code(c)
    def run(s):
        t = s.t; out = []; p = 0; boxes = []; row = 1; K = K30 if 'WSPSDet9' in t[:600] or 'Det9PackV1' in t[:600] else K24; ev = sorted([(m.start(), m.end(), 'S', m) for m in STAT.finditer(t)] + [(m.start(), m.end(), 'P', m) for m in PROOF.finditer(t)] + [(m.start(), m.end(), 'K', m) for m in CONTR.finditer(t)] + [(m.start(), m.end(), 'W', m) for m in WORDS.finditer(t)])
        for a, e, k, m in ev:
            if a < p: continue
            s.plain(out, t[p:e]); p = e
            try: x = parse(t, e)
            except (ValueError, IndexError): continue
            if k == 'S':
                row = int(m.group(1)); L = x[2][1:] if x[2][0] == '[' else [x]; boxes = []; s.st['statements'] += 1
                try: B = [read_box(q) for q in L]
                except (No, ValueError, IndexError, TypeError): continue
                if not all(WAYS[w].box(b) == t[q[0]:q[1]] for q, (w, b) in zip(L, B)): continue
                if x[2][0] == '[': out.append('\1[' + ','.join(w + tag(b) for w, b in B) + '\2')
                else: out.append('\1' + B[0][0] + tag(B[0][1]) + '\2')
                boxes = [b for _, b in B]; p = x[1]
            elif k == 'P':
                L = x[2][1:] if x[2][0] == '[' else [x]
                if len(L) != len(boxes) or not boxes: s.st['proof without boxes'] += 1; continue
                w = 'b' if '(u9' in t[x[0]:x[1]] or 'z9' in t[x[0]:x[1]] else 'a' if '(u' in t[x[0]:x[1]] else 'd' if '[SurvRumpWit.mk' in t[x[0]:x[1]] or '[SurvContractWit.mk' in t[x[0]:x[1]] else 'c'; W = WAYS[w]
                try: c = [s.tree(q, b, W, K, row) for q, b in zip(L, boxes)]
                except (No, ValueError, IndexError, TypeError) as e: s.st['proof not read ' + repr(e)[:60]] += 1; continue
                out.append('\3' + ('[' if x[2][0] == '[' else '(') + w + ('3' if K is K30 else '2') + '%d ' % row + ''.join(c) + '\2'); p = x[1]
            elif k == 'W':
                q = t.find(END, x[1]); s.st['packed trees'] += 1; row = int(m.group(1))
                if q < 0 or t[x[1]:x[1] + 4] != ' ([[': continue
                try:
                    w, b = read_box(x); y = R.Read([int(v, 16) for v in re.findall('0x([0-9a-f]+)', t[x[1]:q])]).tree(); c = s.packed(y, b, K, row)
                    if WAYS[w].box(b) != t[x[0]:x[1]] or R.words(y) != t[x[1] + 1:q + len(END)]: continue
                except (No, ValueError, IndexError, KeyError, TypeError): s.st['packed trees kept'] += 1; continue
                out.append('\7' + w + ('3' if K is K30 else '2') + '%d ' % row + tag(b) + ',' + c + '\2'); p = q + len(END)
            else:
                q1 = x; y = parse(t, q1[1]); z = parse(t, y[1]); row = int(m.group(1)); s.st['steps'] += 1
                try:
                    w, b = read_box(q1); w2, nb = read_box(y); W = WAYS['b' if t.startswith('(u9', z[0]) else 'a' if t.startswith('(u', z[0]) else 'c']; L = R.Leaf(K, row, K.clamp(row, b)); g = K.contract(L.bc, L.det())
                    if g == nb and t[q1[0]:z[1]] == '%s %s %s' % (WAYS[w].box(b), WAYS[w2].box(nb), W.ir3(L.ir3())): out.append('\4' + w + w2 + W.t + ('3' if K is K30 else '2') + '%d ' % row + tag(b) + '\2'); p = z[1]; s.st['steps right'] += 1
                except (No, ValueError, IndexError, TypeError): pass
        s.plain(out, t[p:]); return ''.join(out)


NAMES = 'Det8Tree DomTree Det9T3Tree Det9F2Tree'.split()
MARK = re.compile('[\1\3\4\5\7]')


def untag(s):
    v = [int(x) for x in s.split(' ')]
    return tuple((v[2 * i], v[2 * i + 1]) for i in range(4))


class Dec:
    def __init__(s, c): s.c = c; s.p = 0
    def raw(s):
        """a term kept as it is: ! length , term"""
        c = s.c; q = c.index(',', s.p); n = int(c[s.p + 1:q]); s.p = q + 1 + n; return c[q + 1:s.p]
    def tree(s, b, W, K, row):
        c = s.c; k = c[s.p]
        if k == '!': return s.raw()
        if k in UNWRAP: s.p += 1; return '(%s %s)' % (UNWRAP[k], s.tree(b, W, K, row))
        if k == 'S': f, ax = NAMES[int(c[s.p + 1])], int(c[s.p + 2]); s.p += 3; p, q = halves(b, ax); x = s.tree(p, W, K, row); return '(%s.split %d %s %s)' % (f, ax, x, s.tree(q, W, K, row))
        if k == 'C': f = NAMES[int(c[s.p + 1])]; s.p += 2; L = R.Leaf(K, row, K.clamp(row, b)); nb = K.contract(L.bc, L.det()); return '(%s.contractDzDet %s %s %s)' % (f, W.ir3(L.ir3()), W.box(nb), s.tree(nb, W, K, row))
        if k == 'c': f = NAMES[int(c[s.p + 1])]; s.p += 2; x = s.raw(); y = s.raw(); return '(%s.contractDzDet %s %s %s)' % (f, x, y, s.tree(read_box(parse(y, 0))[1], W, K, row))
        q, s.p = unpack_code(c, s.p); return R.leaf_text(W, K, row, b, q)
    def packed(s, b, K, row):
        c = s.c; k = c[s.p]
        if k == 'S': ax = int(c[s.p + 2]); s.p += 3; p, q = halves(b, ax); x = s.packed(p, K, row); return 'S', ax, x, s.packed(q, K, row)
        if k == 'C': s.p += 2; L = R.Leaf(K, row, K.clamp(row, b)); nb = K.contract(L.bc, L.det()); return 'C', L.ir3(), nb, s.packed(nb, K, row)
        q, s.p = unpack_code(c, s.p); return R.numbers(K, row, b, q)
    def run(s):
        c = s.c; out = []; boxes = []
        while True:
            m = MARK.search(c, s.p)
            if not m: out.append(c[s.p:]); return ''.join(out)
            out.append(c[s.p:m.start()]); k = m.group(); a = m.end()
            if k == '\3':
                h = c.index(' ', a); W = WAYS[c[a + 1]]; K = K30 if c[a + 2] == '3' else K24; row = int(c[a + 3:h]); s.p = h + 1; r = [s.tree(b, W, K, row) for b in boxes]; assert c[s.p] == '\2'; s.p += 1
                out.append('[' + ', '.join(r) + ']' if c[a] == '[' else r[0]); continue
            if k == '\7':
                w, K = WAYS[c[a]], K30 if c[a + 1] == '3' else K24; h = c.index(' ', a); q = c.index(',', h); b = untag(c[h + 1:q]); s.p = q + 1; y = s.packed(b, K, int(c[a + 2:h])); assert c[s.p] == '\2'; s.p += 1; out.append(w.box(b) + ' ' + R.words(y)); continue
            z = c.index('\2', a); x = c[a:z]; s.p = z + 1
            if k == '\1':
                B = [(y[0], untag(y[1:])) for y in (x[1:].split(',') if x[0] == '[' else [x])]; boxes = [b for _, b in B]; r = [WAYS[w].box(b) for w, b in B]; out.append('[' + ', '.join(r) + ']' if x[0] == '[' else r[0])
            elif k == '\5': out.append(WAYS[x[0]].box(untag(x[1:])))
            else: K = K30 if x[3] == '3' else K24; h = x.index(' '); row = int(x[4:h]); b = untag(x[h + 1:]); L = R.Leaf(K, row, K.clamp(row, b)); nb = K.contract(L.bc, L.det()); out.append('%s %s %s' % (WAYS[x[0]].box(b), WAYS[x[1]].box(nb), WAYS[x[2]].ir3(L.ir3())))


def same(x): return tuple(map(same, x)) if isinstance(x, (tuple, list)) else x


def shorten(t):
    """the short form of a text and what was counted; the text itself, with the mark 6 before it, when it does not come back"""
    e = Enc(t); c = e.run() if not re.search('[\1-\7]', t) else None
    if c is not None and lengthen(c) == t: return c, e.st
    return '\6' + t, e.st


def lengthen(c): return c[1:] if c[:1] == '\6' else Dec(c).run()
