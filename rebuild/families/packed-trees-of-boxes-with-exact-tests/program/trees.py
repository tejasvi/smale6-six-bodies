"""trees.py: the texts that hold nothing but trees of boxes: read from data/trees, written again

A text shows some boxes (sub_0, sub_1, ..). Each of them is halved again and again; at the end of every branch stands a word: l, l7, l9 (the test at this
box), p (the box holds no point that counts), n A B (a test with two numbers). For Lean the tree is cut into pieces c0, c1, .. (sometimes into smaller ones,
c0_0, c0_1, ..), each checked by itself. The tables hold the outer boxes and, node by node, the side that is halved or the word at the end, and the cuts."""
import json, lzma, os, re

DATA = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'data', 'trees')
OPEN = {}


def table(kind):
    """data/trees/<kind>.xz: first line: the heads of the files, the words at the ends of the branches, and what every letter of the trees means (see pieces);
    then for every text: rest of the name, number of the head, 1 if its pieces stand in four modules, number of boxes; for every box three lines: the words of the
    test, the bounds, the tree -> rest of the name -> (form, four, boxes)"""
    if kind not in OPEN:
        with lzma.open(os.path.join(DATA, kind + '.xz'), 'rt', encoding='ascii') as f:
            top = json.loads(f.readline())
            letter, T = {ord(a): v for a, v in top['letters']}, {}
            for line in f:
                rest, form, four, n = line.split()
                subs = [(f.readline()[:-1], tuple(map(int, f.readline().split())), f.readline()[:-1].translate(letter).encode('latin-1')) for _ in range(int(n))]
                T[rest] = (top['forms'][int(form)] + [top['words']], four == '1', subs)
        OPEN[kind] = T
    return OPEN[kind]


def modules():
    """all modules that are written here"""
    names = []
    for k in sorted(f[:-3] for f in os.listdir(DATA) if f.endswith('.xz')):
        for rest, (_, four, _) in table(k).items():
            names += ['P77Pack.%s%s%s' % (k, rest, x) for x in (('', '_a', '_b', '_c', '_d') if four else ('',))]
    return names


def module(name):
    kind, rest = re.fullmatch(r'P77Pack\.(\w+\.[A-Za-z0-9]*?S)(\d+)(?:_[abcd])?', name).groups()
    form, four, subs = table(kind)[rest]
    return text(name, form, subs, four)


def halves(b, k):
    m = (b[2 * k] + b[2 * k + 1]) // 2
    return b[:2 * k + 1] + (m,) + b[2 * k + 2:], b[:2 * k] + (m,) + b[2 * k + 1:]


def show(b):
    return ' '.join('(%d)' % x if x < 0 else '%d' % x for x in b)


def pieces(form, subs):
    """form = (kind of tree, name of the splitting lemma, head, words); subs = list of (words of the test, box, nodes)
    nodes: one letter each, in the order node, first half, second half: 0 to 3 = halved there, inside a piece; 4 to 7 = halved above the pieces; 8 to 11 = halved
    between a piece and its smaller pieces; a word has a letter from 12 on (words[letter - 12]); + 64: a piece c begins here, + 128: a smaller piece begins here
    -> the lines of the pieces c0, c1, .. (each with the lines of its smaller pieces) and the lemmas sub_0, sub_1, .."""
    tree, split, head, words = form
    groups, public = [], []
    for test, box, nodes in subs:
        at = [0]
        claim = lambda b: 'Exists (fun t : %s => %s (E4Box.mk %s) t = true)' % (tree, test, show(b))

        def inner():
            v = nodes[at[0]] & 63
            at[0] += 1
            if v >= 12:
                return words[v - 12]
            return '(s (nat_lit %d) %s %s)' % (v & 3, inner(), inner())

        def small(b, piece, lines):
            v = nodes[at[0]]
            if v & 128:
                s = '%s_%d' % (piece, len(lines))
                lines.append('private theorem %s : %s := Exists.intro %s (by decide +kernel)\n' % (s, claim(b), inner()))
                return s
            at[0] += 1
            one, two = halves(b, v & 3)
            a = small(one, piece, lines)
            return '(%s %d rfl %s %s)' % (split, v & 3, a, small(two, piece, lines))

        def above(b):
            v = nodes[at[0]]
            if v & 64:
                s, lines = 'c%d' % len(groups), []
                groups.append((s, lines))
                if v & 128 or 8 <= v & 63 < 12:
                    lines.append('private theorem %s : %s := %s\n' % (s, claim(b), small(b, s, lines)))
                else:
                    lines.append('private theorem %s : %s := Exists.intro %s (by decide +kernel)\n' % (s, claim(b), inner()))
                return s
            at[0] += 1
            one, two = halves(b, v & 3)
            a = above(one)
            return '(%s %d rfl %s %s)' % (split, v & 3, a, above(two))

        body = above(box)
        public.append('theorem sub_%d : %s :=\n  %s\n' % (len(public), claim(box), body))
    return groups, public


def text(name, form, subs, four=False):
    """the text of a module; four: its pieces stand in four modules <name>_a to <name>_d, and <name> itself holds only the lemmas sub_0, .."""
    base, part = (name[:-2], name[-1]) if four and name[-2] == '_' else (name, '')
    groups, public = pieces(form, subs)
    head = form[2].replace('PIECES', str(len(groups))).replace('BOXES', str(len(subs))).replace('NAME', name)
    if not four:
        return head + ''.join(l for _, g in groups for l in g) + '\n' + ''.join(public) + '\nend %s\n' % name
    top, _, rest = head.partition('\n')
    parts = [[0, []] for _ in 'abcd']
    size = lambda g: sum('decide +kernel' in l for l in g[1])
    for g in sorted(groups, key=lambda g: -size(g)):          # the largest first, each to the module that has the least
        p = min(parts, key=lambda p: p[0])
        p[0] += size(g)
        p[1].append(g)
    if part:
        n, gs = parts['abcd'.index(part)]
        s = '/- 4-way split part %s (%d chunks). Zero defs. ASCII only. -/\n' % (name, n) + rest
        for _, g in gs:
            s += ''.join(g[:-1]) + g[-1][len('private '):]
        return s + '\nend %s\n' % name
    names = ['%s_%s' % (base, c) for c, p in zip('abcd', parts) if p[1]]
    imp, _, rest = rest.partition('\n')
    rest = rest[:rest.rindex('open ')]                        # the last name of the head is not opened here
    return ('/- 4-way glue shard %s (imports %d parts). Zero defs. ASCII only. -/\n' % (name, len(names)) + imp + '\n' + ''.join('import %s\n' % n for n in names) + rest
            + ''.join('open %s\n' % n for n in names) + '\n' + ''.join(public) + '\n\nend %s\n' % name)
