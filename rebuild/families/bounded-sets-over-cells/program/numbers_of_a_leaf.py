"""numbers_of_a_leaf.py: the numbers of one leaf of a cover and its text; and the search for a cover (search_cover).
Leaves by letter: e = excl; four letters each, one for the enclosed signs + +, + -, - +, - -: abcd excl3, ABCD wall3, ijkl out4, IJKL wallS,
pqrs none5, PQRS trip; w = wall."""
import leaves as L
import texts

KINDS = {'e': 'excl', 'abcd': 'excl3', 'ABCD': 'wall3', 'ijkl': 'out4', 'IJKL': 'wallS', 'pqrs': 'none5', 'PQRS': 'trip', 'w': 'wall'}
KIND = {c: k for s, k in KINDS.items() for c in s}
LETTERS = {k: s for s, k in KINDS.items()}
WEIGHT = {'excl': 1, 'excl3': 4, 'out4': 4, 'none5': 4, 'wall3': 8, 'wallS': 8, 'trip': 8, 'wall': 8}
OTHERS = ((1, -1), (-1, 1), (-1, -1))


def leaf(y, i, letter, box):
    o, kind = L.Over(*box), KIND[letter]
    if kind == 'excl':
        return texts.excl(y, i, box, *L.limit_certificate(o))
    if kind == 'wall':
        roots, signs, K, B, S = wall(o)
        return texts.wall(y, i, box, roots, signs, K, B, S)
    E = L.Enclosure(o, *L.SIGNS[LETTERS[kind].index(letter)])
    E.finish()
    if kind == 'none5':
        return texts.none5(y, i, box, E, L.choices(o, E, L.SIGNS, y.square, True))
    others = L.choices(o, E, OTHERS, y.square, y.aux == 9)
    if kind == 'excl3':
        return texts.excl3(y, i, box, E, others)
    if kind == 'out4':
        return texts.out4(y, i, box, E, others)
    if kind == 'trip':
        return texts.trip(y, i, box, E, others, L.triple(o, E))
    return texts.wall3(y, i, box, E, others, L.strip(o, E) if kind == 'wall3' else L.strip_scaled(o, E), kind)


def wall(o, check=False):
    """the numbers of a leaf wall; with check only when all tests hold"""
    c = L.inner_certificate(o)
    K = c and L.inner_box(c[2])
    if not K:
        return None
    c = L.inner_certificate(o, K)
    if not c:
        return None
    B = L.Local(o, K)
    if not B.ok:
        return None
    B.finish()
    if check and not (B.inverse_holds() and B.alone_in()):
        return None
    S = L.strip_local(o, B)
    return None if check and S['qn'] >= .95 * S['qd'] else (c[0], c[1], K, B, S)


def letter_of(y, box):
    """the first way that closes the box, as a letter, or None"""
    if y.letter == 'I':                 # first without the way outP
        return first_way(y, box, False) or first_way(y, box, True)
    return first_way(y, box, y.aux == 9)


def first_way(y, box, large):
    """large = the way outP may exclude one of the three others"""
    o = L.Over(*box)
    a, b, c, d = box
    if b < c and L.limit_certificate(o):
        return 'e'
    if (a + b) % 2 or (c + d) % 2:
        return None
    if y.letter == 'B':
        return 'w' if wall(o, True) else None
    ways = {'C': '', 'D': '', 'F': 'on', 'G': 'ont', 'H': 'onts', 'I': 'on', 'J': 'onts'}[y.letter]
    signs = sorted((abs(complex(*L.closed(o.m2, o.m3, *s)[5])),) + s for s in L.SIGNS)[:2 if y.letter == 'C' else 4]
    found, enclosed = [], []
    for _, sa, sb in signs:
        k = L.SIGNS.index((sa, sb))
        E = L.Enclosure(o, sa, sb)
        if not E.ok:
            continue
        E.finish()
        if not E.inverse_holds() or not b < c:
            continue
        enclosed.append((k, E))
        if not (E.misses(1, L.SC) and E.misses(2, L.SC)) or L.size(L.cadd(L.cmul(L.cmul(E.box(2), E.box(2)), o.s3), o.r3))[0] <= 0:
            continue
        if L.choices(o, E, OTHERS, y.square, large) is None:
            continue
        found.append((k, E))
        if E.misses(5, 0):
            return 'abcd'[k]
        if 'o' in ways and L.apart(E.c[3], E.c[13], E.f[3], y.square):
            return 'ijkl'[k]
        S = L.strip(o, E)
        if S['qn'] < .95 * S['qd']:
            return 'ABCD'[k]
        if 's' in ways:
            S = L.strip_scaled(o, E)
            if S and S['qn'] < S['qd'] and L.scaled_fits(o, E, S):
                return 'IJKL'[k]
    if 'n' in ways:
        for k, E in enclosed:
            if L.choices(o, E, L.SIGNS, y.square, True):
                return 'pqrs'[k]
    if 't' in ways:
        for k, E in found:
            if L.triple(o, E):
                return 'PQRS'[k]
    return None


def search_cover(y, box, depth=40):
    """halves the box until every part is closed; the longer side is halved, measured in sides of the whole box"""
    p, q = box[1] - box[0], box[3] - box[2]

    def go(a, b, c, d, left):
        k = letter_of(y, (a, b, c, d))
        if k or not left:
            return k
        if (b - a) * q >= (d - c) * p:
            m = (a + b) // 2
            s = go(a, m, c, d, left - 1)
            t = s and go(m, b, c, d, left - 1)
            return t and 'x' + s + t
        m = (c + d) // 2
        s = go(a, b, c, m, left - 1)
        t = s and go(a, b, m, d, left - 1)
        return t and 'y' + s + t
    return go(*box, depth)
