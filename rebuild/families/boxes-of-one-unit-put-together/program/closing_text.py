"""The text of a closing file: the boxes of all units of a root box joined two by two, until the root box is reached.

A file is three lines of data/closings.txt.xz: its name and, separated by tabs, the head, the box, the chart, the last lines and names from elsewhere (see entry);
the word; an empty line.  The word is the tree of boxes, a node before its two halves, the lower half first:
  a b c d   the root box or a part of it is halved in parameter 0 to 3; the parts at the ends of these letters are the units, numbered from 0 on in this order;
  0 1 2 3   inside a unit: a box is halved in this parameter;   p   a box that is closed in one of the imported files;
  u         a unit that is closed as a whole in one of the imported files;   x   a unit that is closed by a theorem with a name from elsewhere;   o   a unit that is not part of this file.
Inside a unit the letters p and the halved boxes are counted together, and a theorem is written behind the theorems of its two halves; the same holds for the halvings of the root box, which come last."""


def whole(x):
    return '(%d)' % x if x < 0 else str(x)


def halves(b, ax):
    m = (b[2 * ax] + b[2 * ax + 1]) // 2; lo = list(b); hi = list(b); lo[2 * ax + 1] = m; hi[2 * ax] = m
    return m, lo, hi


def text(head, box, chart, last, names, word, rooted, own=False, late=False):
    """head and last: lines as they stand; chart: the name of the statement and the two parts of the name of the halving lemma; rooted: the halvings of the root box are part of the file;
    own: pieces and halved boxes of a unit have numbers of their own, k0, k1, .. and t1, t2, .., in place of one count for p and g;
    late: the units with a name from elsewhere stand behind the others"""
    out = []; roots = []; behind = []; at = unit = count = 0; halved = 0; left = list(names); B, L, M = chart

    def split(name, b, ax, m, u, v):
        e = ' '.join(map(whole, b)); return 'theorem %s : %s %s :=\n  %s%d%s %s %s (by decide) %s %s\n' % (name, B, e, L, ax, M, e, whole(m), u, v)

    def inside(b, pre):
        nonlocal at, count, halved
        c = word[at]; at += 1
        if c == 'p': count += 1; return '%sk%d' % (pre, count - 1) if own else '%s_p%d' % (pre, count)
        ax = int(c); m, lo, hi = halves(b, ax); u = inside(lo, pre); v = inside(hi, pre)
        if own: halved += 1; name = '%st%d' % (pre, halved)
        else: count += 1; name = '%s_g%d' % (pre, count)
        out.append(split(name, b, ax, m, u, v))
        return name

    def above(b):
        nonlocal at, unit, count, halved
        c = word[at]
        if c in 'abcd':
            at += 1; ax = 'abcd'.index(c); m, lo, hi = halves(b, ax); u = above(lo); v = above(hi); roots.append((b, ax, m, u, v)); return 'r%d' % len(roots)
        k = unit; unit += 1; name = 'u%d' % k
        if c in 'uo': at += 1; return name
        if c == 'x': at += 1; top = left.pop(0)
        else: count = halved = 0; top = inside(b, 'c%d' % k)
        (behind if late and c == 'x' else out).append('theorem %s : %s %s := %s\n' % (name, B, ' '.join(map(whole, b)), top)); return name

    top = above(box)
    if at != len(word) or left: raise SystemExit('the word does not end with the tree')
    out += behind
    if rooted: out += [split('r%d' % (i + 1), *r) for i, r in enumerate(roots)] + ['theorem %s : %s %s := %s\n' % (last[0], B, ' '.join(map(whole, box)), top)]; last = last[1:]
    return '\n'.join(head + out + last)
