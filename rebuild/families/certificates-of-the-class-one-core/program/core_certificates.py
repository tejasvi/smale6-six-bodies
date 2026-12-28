"""core_certificates.py CODE.so DATA OUT MODULE ..: writes the Lean texts of the named modules to OUT/<path>.lean.   MODULE may also be   all:<beginning>   for every module whose name begins so.
End: 0 all written, 1 a name is not known, 3 a text does not have its recorded SHA-256 (the compiler changed the order of the operations; the text is not written).

A module holds one certificate or some.  A certificate: a solution of the equations of a chart over a small box of three parameters, as power series of degree 5 (X), the inverse of the Jacobian along it
as power series of degree 3 (Y), radii, and for each unknown a rectangle that holds it over the whole box (HC).
data/index.xz names the file of every module; data/certificates/<file>.xz has two lines for a module: a head (JSON: names, programs, sources, boxes, SHA-256) and the coded numbers (seven bits a byte, highest
bit set).  codec.c computes X and Y anew from the box and a rough start and corrects them by the coded differences.  The rectangles follow from X and the radii by whole-number arithmetic."""
import ctypes, hashlib, json, lzma, os, re, sys
getattr(sys, 'set_int_max_str_digits', lambda n: None)(0)
E, BITS = 2 ** 64, 12                                              # unit of the numbers, bits of a start
OPS = dict(v=0, c=1, a=2, s=3, m=4, n=5, k=6, p=7, d=1)
count = lambda d: (d + 1) * (d + 2) * (d + 3) // 6                 # monomials in three letters up to degree d
ints = lambda v: (ctypes.c_int * len(v))(*v); doubles = lambda v: (ctypes.c_double * len(v))(*v); longs = lambda v: (ctypes.c_int64 * len(v))(*v)
wide = lambda v: b''.join(int(a).to_bytes(16, 'little', signed=True) for a in v); narrow = lambda b: [int.from_bytes(b[i:i + 16], 'little', signed=True) for i in range(0, len(b), 16)]
WEIGHT = {3: (19, 25), 5: (41, 57)}                                # places of the second and third letter in the packed models of the kit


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
        q = [(t[1], 0, 0, 0) if t[0] in 'vn' else (0, 0, t[1], t[2]) if t[0] == 'c' else (0, 0, t[1] / 2 ** t[3], t[2] / 2 ** t[3]) if t[0] == 'd' else (t[1], 0, t[2], t[3]) if t[0] == 'k' else (t[1], t[2], 0, 0) for t in P['ins']]
        s.nu = len(P['out']); s.a = (len(q), ints([OPS[t[0]] for t in P['ins']]), ints([a[0] for a in q]), ints([a[1] for a in q]), doubles([float(a[2]) for a in q]), doubles([float(a[3]) for a in q]), s.nu, ints(P['out']))


def certificates(charts, head, coded=None, given=None):
    """(X, Y, radii) of the certificates of a module, read from the coded bytes; with given = [(X, Y, radii), ..] it writes the bytes and returns them"""
    c = code.coder_open(coded, len(coded or b'')); old, out = [0] * 64, []; cd, yd = head['degrees'][2:]
    try:
        for n, (prog, pc, h) in enumerate(zip(head['program'], head['pc'], head['h'])):
            nu = charts[prog].nu; X, Y, rad = given[n] if given else ([0] * (2 * nu * count(cd)), [0] * (2 * nu * nu * count(yd)), [0] * nu)
            num = lambda ctx, v: (lambda q: (code.coder_number(ctypes.c_void_p(c), ctx, ctypes.byref(q)), q.value)[1])(ctypes.c_int64(v))
            now = [(X[i * count(cd)] + (1 << (63 - BITS))) >> (64 - BITS) for i in range(2 * nu)] if given else None
            start = [old[i] + num(i // 2, now[i] - old[i] if given else 0) for i in range(2 * nu)]; old[:2 * nu] = start
            large = head.get('large', {}).get(str(n)); rad = [num(24 + i, 0 if large else rad[i]) for i in range(nu)]; rad = large or rad       # radii of 2^62 and more stand in the head
            x, y = ctypes.create_string_buffer(wide(X), 16 * len(X)), ctypes.create_string_buffer(wide(Y), 16 * len(Y))
            if code.tube(ctypes.c_void_p(c), *charts[prog].a, doubles([v / E for v in pc]), doubles([v / E for v in h]), cd, yd, head['form'], longs(start), BITS, x, y): raise ValueError('certificate %d' % n)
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


lit = lambda v: str(v) if v >= 0 else '(%d)' % v; items = lambda v: '[' + ', '.join(map(lit, v)) + ']'
packed = lambda v, b: sum((c + (1 << (b - 1))) << (b * i) for i, c in enumerate(v))


def text(module, head, T, charts):
    cd, yd = head['degrees'][2:]; n5, n3 = count(cd), count(yd); one = 'name' not in head; L = []
    for i, ((X, Y, rad), prog, pc, h) in enumerate(zip(T, head['program'], head['pc'], head['h'])):
        nu = charts[prog].nu; rR, rI = rad, head['rI'].get(str(i), rad); x = [X[k * n5:(k + 1) * n5] for k in range(2 * nu)]; y = [Y[k * n3:(k + 1) * n3] for k in range(2 * nu * nu)]
        bx, by = (max(max(map(abs, v)) for v in w).bit_length() + 2 for w in (x, y)); size = lambda v, r: sum(map(abs, v[1:])) + r
        if not one: L += ['/-! certificate %s: program %s, %s -/' % (head['name'][i], prog, head['note'][i]), 'namespace %s' % head['name'][i], '']
        L += ['def pc : List Int := %s' % items(pc), 'def h : List Int := %s' % items(h),
              'def rR : List Nat := %s' % items(rR), 'def rI : List Nat := %s' % items(rI), 'def Xn : List (Nat × Nat) := [%s]' % ',\n '.join('(%d, %d)' % (packed(x[2 * j], bx), packed(x[2 * j + 1], bx)) for j in range(nu)),
              'noncomputable def X : List MixTM5.CT := Xn.map (ctN (pos 160 %d %d %d) %d 0)' % (cd, *WEIGHT[cd], bx),
              'def Yn : List (List (Nat × Nat)) := [%s]' % ',\n '.join('[' + ', '.join('(%d, %d)' % (packed(y[2 * (a * nu + b)], by), packed(y[2 * (a * nu + b) + 1], by)) for b in range(nu)) + ']' for a in range(nu)),
              'noncomputable def Y : List (List MixTM5.CT) := Yn.map fun row => row.map (ctN (pos 160 %d %d %d) %d 0)' % (yd, *WEIGHT[yd], by),
              'def HC : List HD45.PHD.HullDL := [%s]' % ', '.join('(%d, %s, %s, 64, %d, %d)' % (j, lit(x[2 * j][0]), lit(x[2 * j + 1][0]), size(x[2 * j], rR[j]), size(x[2 * j + 1], rI[j])) for j in range(nu)),
              '/-- the certificate passes (kernel) -/', 'theorem ok : checkG K%d K%d K%d K%d K%d_lok K%d_lok %s.nu %s.prog %s.out pc h rR rI X Y HC = true := by decide +kernel' % (*head['degrees'], *head['degrees'][:2], prog, prog, prog), '',
              'end %s' % (module if one else head['name'][i]), '']
    space = module if one else module.split('.')[0]
    L = ['import FLW494.EncV2', 'import FLW494.CheckGV1'] + ['import ' + p for p in sorted(set(head['program']))] + ['', 'set_option autoImplicit false', 'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0', '',
         '/-! %s %s -/' % (module, head['top']), '', 'namespace ' + space, '', 'open MixTM5 MixTMKits5 FLW494', ''] + L + ([] if one else ['end ' + space, ''])
    if head['print']: L += ['#print axioms %s.ok' % module] if one else ['#print axioms %s.%s.ok' % (space, n) for n in head['name']]
    else: L.pop()
    return '\n'.join(L) + '\n' * head['end']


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
    with lzma.open(data + '/index.xz', 'rt') as f: files = sorted({g for m, g in (l.split() for l in f) if want(m)})
    for f in files:
        for head, coded in records('%s/certificates/%s.xz' % (data, f)):
            m = head['m']
            if not want(m): continue
            t = text(m, head, certificates(charts, head, eight(coded, head['size'])), charts)
            if hashlib.sha256(t.encode()).hexdigest() != head['sha256']: print('%s: other numbers than recorded. numbers.c, series.c and codec.c need a compiler that keeps the order of the operations (-ffp-contract=off, no -ffast-math)' % m); return 3
            put(out, m, t); n += 1
    missing = [m for m in exact if not os.path.exists('%s/%s.lean' % (out, m.replace('.', '/')))]
    print('written', n, *(['no such module:'] + missing[:5] if missing else []), flush=True); return 1 if missing else 0


if __name__ == '__main__': sys.exit(main())
