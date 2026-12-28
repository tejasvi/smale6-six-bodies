"""The Lean text of one module ANFH.<chart>.<tube>_f<number> out of its table entry.

An entry holds
  the module name,
  one letter for the setting of the linear algebra library (see README.md),
  the numbers of the tube itself: middle and half width of the box, radii, the six centre polynomials of degree 5,
  the text with marks in place of the long numbers.
Marks:  @N module name, @B file of the tube, @P chart; behind ':=' in a definition of the name <c>_pc, _h, _rR, _rI, _X, _Y the
single mark @ stands for the numbers of the certificate <c>.  The certificate w is the tube itself.  A certificate f<number>
belongs to the whole box, a certificate h<number>_<path> to a part of it: each step of the path is an axis (0, 1, 2) and a for
the lower, b for the upper half.  The degrees of a certificate are read off its line  theorem <c>_ok : checkE K.. K.. K.. K.. .
"""
import re

from certificate import certificate, list_term, packed, pair_term, part

DEF = re.compile(r'^noncomputable def (\w+)_(pc|h|rR|rI|X|Y) : ([^=]*):= @$')
OK = re.compile(r'^theorem (\w+)_ok : checkE K(\d+) K(\d+) K(\d+) K(\d+) ', re.M)


def names(module):
    """chart, tube and number of a module"""
    _, chart, last = module.split('.')
    return chart, last.rsplit('_f', 1)[0]


def plain(module, text):
    chart, tube = names(module)
    return text.replace('@N', module).replace('@B', 'FCF.Box.%s.%s' % (chart, tube)).replace('@P', 'WCDF1.SEAM.K1.%s' % chart)


def whole(w):
    """the tube itself out of its list of numbers"""
    X, q = [], w[18:]
    for j in range(6):
        X.append((q[112 * j:112 * j + 56], q[112 * j + 56:112 * j + 112]))
    return dict(pc=w[0:3], h=w[3:6], rR=w[6:12], rI=w[12:18], X=X)


def certificates(module, text, tube, charts):
    """all certificates of the text besides the tube itself: name -> degrees and numbers"""
    chart, out = charts[names(module)[0]], {}
    for c, gR, gM, cd, yd in OK.findall(text):
        if c[0] == 'h':
            path = [(int(a), b == 'b') for a, b in re.findall(r'(\d)([ab])', c.split('_', 1)[1])]
            pc, h, start = part(tube['pc'], tube['h'], tube['X'], path)
        else:
            pc, h, start = tube['pc'], tube['h'], [(re_[0], im_[0]) for re_, im_ in tube['X']]
        z = certificate(chart, pc, h, start, (int(cd), int(yd), int(gR), int(gM)))
        if z is not None:
            out[c] = dict(pc=pc, h=h, rR=z['r'], rI=z['r'], X=z['X'], Y=z['Y'], cd=int(cd), yd=int(yd))
    return out


def term(c, kind, numbers):
    """the Lean term of one entry of a certificate"""
    if kind == 'X':
        return list_term(lambda p: pair_term(numbers.get('cd', 5), p), numbers['X'])
    if kind == 'Y':
        return list_term(lambda row: list_term(lambda p: pair_term(numbers['yd'], p), row), numbers['Y'])
    return list_term(lambda v: str(v) if v >= 0 else '(%d)' % v, numbers[kind])


def text_of(module, w, marked, charts):
    """the whole Lean text"""
    text = plain(module, marked)
    tube = whole(w)
    found = certificates(module, text, tube, charts)
    found['w'] = tube
    out = []
    for line in text.split('\n'):
        m = DEF.match(line)
        if m:
            line = line[:-1] + term(m[1], m[2], found[m[1]])
        out.append(line)
    return '\n'.join(out)
