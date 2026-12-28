"""tube_texts.py CODE.so DATA OUT MODULE ..: writes the Lean texts of the named modules WCDT.<..> to OUT/<path>.lean.   MODULE may also be   all:<beginning>   for every module whose name begins so.
End: 0 all written, 1 a name is not known, 3 a text does not have its recorded SHA-256 (the compiler changed the order of the operations; the text is not written).

A module WCDT.T<..>.M<number> holds up to 24 tubes.  A tube: a solution of the six equations of a chart over a small box of three parameters, as six power series of degree 5
(X), the inverse of the Jacobian along it as 6 x 6 power series of degree 3 (Y), radii, and for each unknown a rectangle that holds it over the whole box.
data/tubes/<group>.xz has two lines for a module: a head (JSON: number, charts, sources, boxes, SHA-256) and the coded numbers (seven bits a byte, highest bit set).  codec.c
computes X and Y anew from the box and a rough start and corrects them by the coded differences.  The rectangles follow from X and the radii by whole-number arithmetic.
All other modules are short and stand as they are in data/short.xz."""
import ctypes, hashlib, json, lzma, os, re, sys
getattr(sys, 'set_int_max_str_digits', lambda n: None)(0)
E, NU, CD, YD, WIDTH, EE, BITS = 2 ** 64, 6, 5, 3, 128, 40, 12      # unit of the numbers, unknowns, degrees, width of a packed coefficient, rectangles in units of 2^-40, bits of a start
NX, NY = 56, 20                                                    # monomials up to degree 5 and 3
OPS = dict(v=0, c=1, a=2, s=3, m=4, n=5, k=6, p=7)
ints = lambda v: (ctypes.c_int * len(v))(*v); doubles = lambda v: (ctypes.c_double * len(v))(*v); longs = lambda v: (ctypes.c_int64 * len(v))(*v)
wide = lambda v: b''.join(int(a).to_bytes(16, 'little', signed=True) for a in v); narrow = lambda b: [int.from_bytes(b[i:i + 16], 'little', signed=True) for i in range(0, len(b), 16)]


def load(so):
    global code
    code = ctypes.CDLL(so)
    code.coder_open.restype, code.coder_open.argtypes = ctypes.c_void_p, [ctypes.c_char_p, ctypes.c_size_t]
    code.coder_end.restype, code.coder_end.argtypes = ctypes.c_size_t, [ctypes.c_void_p]
    code.coder_bytes.restype, code.coder_bytes.argtypes = ctypes.c_void_p, [ctypes.c_void_p]
    code.coder_free.argtypes = [ctypes.c_void_p]


class Chart:
    """the equations of a chart as a straight-line program"""
    def __init__(s, P):
        q = [(t[1], 0, 0, 0) if t[0] in 'vn' else (0, 0, t[1], t[2]) if t[0] == 'c' else (t[1], 0, t[2], t[3]) if t[0] == 'k' else (t[1], t[2], 0, 0) for t in P['ins']]
        s.a = (len(q), ints([OPS[t[0]] for t in P['ins']]), ints([a[0] for a in q]), ints([a[1] for a in q]), doubles([float(a[2]) for a in q]), doubles([float(a[3]) for a in q]), NU, ints(P['out']))


def tubes(charts, head, coded=None, given=None):
    """the tubes of a module, read from the coded bytes; with given = [(X, Y, radii), ..] it writes the bytes and returns them"""
    c = code.coder_open(coded, len(coded or b'')); old, out = [0] * (2 * NU), []
    try:
        for n, (tag, pc, h) in enumerate(zip(head['chart'], head['pc'], head['h'])):
            X, Y, rad = given[n] if given else ([0] * (2 * NU * NX), [0] * (2 * NU * NU * NY), [0] * NU)
            num = lambda ctx, v: (lambda q: (code.coder_number(ctypes.c_void_p(c), ctx, ctypes.byref(q)), q.value)[1])(ctypes.c_int64(v))
            now = [(X[i * NX] + (1 << (63 - BITS))) >> (64 - BITS) for i in range(2 * NU)] if given else None
            start = [old[i] + num(i // 2, now[i] - old[i] if given else 0) for i in range(2 * NU)]; old = start
            rad = [num(6 + i, rad[i]) for i in range(NU)]
            x, y = ctypes.create_string_buffer(wide(X), 16 * len(X)), ctypes.create_string_buffer(wide(Y), 16 * len(Y))
            if code.tube(ctypes.c_void_p(c), *charts[tag].a, doubles([v / E for v in pc]), doubles([v / E for v in h]), CD, YD, 0, longs(start), BITS, x, y): raise ValueError('tube %d' % n)
            out.append((narrow(x.raw), narrow(y.raw), rad))
        if not given: return out
        n = code.coder_end(ctypes.c_void_p(c))
        if not n: raise MemoryError
        return ctypes.string_at(code.coder_bytes(ctypes.c_void_p(c)), n)
    finally: code.coder_free(ctypes.c_void_p(c))


def seven(b):
    """bytes as groups of seven bits with the highest bit set, so that no byte of the table is a letter by chance; 210 bytes give 240"""
    out = []
    for i in range(0, len(b), 210):
        p = b[i:i + 210]; n = int.from_bytes(p, 'big'); k = (8 * len(p) + 6) // 7
        out.append(bytes([0x80 | n >> 7 * j & 127 for j in range(k - 1, -1, -1)]))
    return b''.join(out)


def eight(t, size):
    out = []
    for i in range(0, size, 210):
        m = min(210, size - i); k = (8 * m + 6) // 7; n = 0
        for x in t[:k]: n = n << 7 | x & 127
        out.append(n.to_bytes(m, 'big')); t = t[k:]
    return b''.join(out)


def rectangles(X, rad, pad):
    """for each unknown, real and imaginary part: middle, plus and minus the sum of the other coefficients and the radius, in units of 2^-40, rounded outwards and widened by pad"""
    R = []
    for j in range(NU):
        for q in (0, 1):
            c = X[(2 * j + q) * NX:(2 * j + q + 1) * NX]; r = sum(map(abs, c[1:])) + rad[q][j]; s = 64 - EE
            R += [(c[0] - r >> s) - pad, -(-(c[0] + r) >> s) + pad]
    return [R[4 * j:4 * j + 4] for j in range(NU)]


lit = lambda v: str(v) if v >= 0 else '(%d)' % v
packed = lambda v: sum((c + (1 << (WIDTH - 1))) << (WIDTH * i) for i, c in enumerate(v))
series = lambda d, re_, im_: 'A2FL2.PK.unpackCT K%d %d %d %d' % (d, WIDTH, packed(re_), packed(im_))


def text(module, head, T):
    kinds = sorted(set(head['chart'])); L = ['import MixTMKitLok160V1', 'import A2FL2.PackV2', 'import WCDT.TubeLeafV1'] + ['import A2FC1.K1Pole%sV1' % k for k in kinds]
    L += ['', 'set_option autoImplicit false', 'set_option maxRecDepth 100000', 'set_option Elab.async false', '',
          '/-! %s (%s, kit W 160): LIGHT module of certificates in charts scaled at a class-2 pole curve, %d certs (%s), rectangles at 2^-%d. Sources (sha16): %s -/' % (
              head['by'], head['on'], len(T), ' '.join('P' + k for k in kinds), EE, '; '.join('%s %s' % tuple(s) for s in head['source'])), '',
          'namespace ' + module, '', 'open MixTM5 MixTMC6 MixTMS MixTMKits5', '']
    for i, (tag, pc, h, (X, Y, rad)) in enumerate(zip(head['chart'], head['pc'], head['h'], T)):
        n = 'c%d' % i; rad = rad, head['rI'].get(str(i), rad); R = rectangles(X, rad, 2 << 2 * head['wider'].get(str(i), 0)); x = lambda k: X[k * NX:(k + 1) * NX]; y = lambda k: Y[k * NY:(k + 1) * NY]
        L += ['noncomputable def %s_%s : List Int := [%s]' % (n, w, ', '.join(map(lit, v))) for w, v in (('pc', pc), ('h', h))]
        L += ['noncomputable def %s_X : List CT := [%s]' % (n, ', '.join(series(CD, x(2 * j), x(2 * j + 1)) for j in range(NU))),
              'noncomputable def %s_Y : List (List CT) := [%s]' % (n, ', '.join('[%s]' % ', '.join(series(YD, y(2 * (a * NU + b)), y(2 * (a * NU + b) + 1)) for b in range(NU)) for a in range(NU)))]
        L += ['noncomputable def %s_%s : List Nat := [%s]' % (n, w, ', '.join(map(str, r))) for w, r in zip(('rR', 'rI'), rad)]
        L += ['noncomputable def %s_r%d : A2FL2.RS.RB := ⟨%s⟩' % (n, j, ', '.join(map(lit, r))) for j, r in enumerate(R)]
        L += ['set_option maxHeartbeats 0 in', 'theorem %s_ok : WCDT.TL.leafB A2FB1.K1Pole%s.prog A2FB1.K1Pole%s.out K8 K5 K5 K3 K8_lok K5_lok %s %s %d = true := by decide +kernel' % (
            n, tag, tag, ' '.join('%s_%s' % (n, w) for w in ('pc', 'h', 'rR', 'rI', 'X', 'Y')), ' '.join('%s_r%d' % (n, j) for j in range(NU)), EE), '']
    return '\n'.join(L + ['end ' + module, ''] + ['#print axioms %s.c%d_ok' % (module, i) for i in range(len(T))] + [''])


def records(path):
    with lzma.open(path, 'rb') as f:
        while True:
            a = f.readline()
            if not a: return
            head = json.loads(a); b = f.readline()[:-1]; yield head, b


def put(out, module, t):
    p = '%s/%s.lean' % (out, module.replace('.', '/')); os.makedirs(os.path.dirname(p), exist_ok=True)
    q = '%s.%d' % (p, os.getpid())
    with open(q, 'w', encoding='utf-8') as f: f.write(t)
    os.replace(q, p)


def main():
    so, data, out, names = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4:]; exact, begin = {w for w in names if not w.startswith('all:')}, tuple(w[4:] for w in names if w.startswith('all:'))
    want = lambda m: m in exact or bool(begin) and m.startswith(begin); load(so); charts = {k: Chart(P) for k, P in json.load(open(data + '/charts.json')).items()}; n = 0
    for f in sorted(os.listdir(data + '/tubes')):
        g = 'WCDT.' + f[:-3] + '.'
        if not any(m.startswith(g) for m in exact) and not any(g.startswith(b) or b.startswith(g) for b in begin): continue
        for head, coded in records(data + '/tubes/' + f):
            m = g + head['m']
            if not want(m): continue
            t = text(m, head, tubes(charts, head, eight(coded, head['size'])))
            if hashlib.sha256(t.encode()).hexdigest() != head['sha256']: print('%s: other numbers than recorded. numbers.c, series.c and codec.c need a compiler that keeps the order of the operations (-ffp-contract=off, no -ffast-math)' % m); return 3
            put(out, m, t); n += 1
    if begin or any(not os.path.exists('%s/%s.lean' % (out, m.replace('.', '/'))) for m in exact):
        with lzma.open(data + '/short.xz', 'rt', encoding='utf-8') as f:
            for l in f:
                m, t = json.loads(l)
                if want(m): put(out, m, t); n += 1
    missing = [m for m in exact if not os.path.exists('%s/%s.lean' % (out, m.replace('.', '/')))]
    print('written', n, *(['no such module:'] + missing[:5] if missing else []), flush=True); return 1 if missing else 0


if __name__ == '__main__': sys.exit(main())
