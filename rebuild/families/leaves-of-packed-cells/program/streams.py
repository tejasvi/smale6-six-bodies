"""streams.py: the table of a cell -> the entries of the leaves; 455 numbers -> one packed number; the text round the numbers. Plain Python.

The leaves of a file are followed in blocks of 16: the first leaf of a block starts from the first of the block before, every other leaf from the leaf before it.
The entries of a leaf stand in the streams  box | mode raw sg z (its zero) | q hid (noise bits) | r0 r1 (radii) | sf sc (scales) | kind |
fix (a computed number that differs in its last place is corrected in the step where it arises, before the next step uses it)."""

HB = 32; BL = 16; Q = (0, 8, 16, 24, 32)


def before(i): return -1 if i == 0 else (i - 1 if i % BL else i - BL)


class In:
    def __init__(s, b): s.b = b; s.p = {k: 0 for k in b}
    def u(s, k):
        b, p = s.b[k], s.p[k]; v = sh = 0
        while True:
            c = b[p]; p += 1; v |= (c & 127) << sh; sh += 7
            if c < 128: s.p[k] = p; return v
    def i(s, k): v = s.u(k); return v >> 1 if not v & 1 else -((v + 1) >> 1)


def two(k):                          # whole number = odd part, power of two
    if k == 0: return 0, 0
    s = (k & -k).bit_length() - 1; return k >> s, s


def read(n, s):                      # the entries of n leaves out of their streams -> boxes, records
    rec = []; box = []; rad = (0, 0)
    for i in range(n):
        j = before(i); pb = box[j] if j >= 0 else [0, 0, 0, 0]; f = [0] * 4; sw = {}
        for k in (1, 3): m0, s0 = two(pb[k]); m = m0 + s.i('box'); sw[k] = s0 + s.i('box'); f[k] = m << sw[k]
        for k in (0, 2): m = s.i('box'); e = s.i('box') + sw[k + 1]; f[k] = pb[k] + (m << e if e >= 0 else m >> -e)
        box.append(f); md = s.u('mode'); ro = ([s.i('raw') for _ in range(4)], s.u('sg')) if md > 1 else None; z = [s.i('z') for _ in range(14)] if md else None
        if not md:
            z = []
            for _ in range(14): m = s.i('raw'); z.append(m << s.u('raw'))
        q = s.u('q'); c = q & 7; hid = [s.i('hid') << (HB - Q[c]) for _ in range(q >> 4)]; rad = (rad[0] + s.i('r0'), rad[1] + s.i('r1')); sc = None
        if s.u('sf'):
            sc = []
            for _ in range(7): m = s.i('sc'); sc.append(m << s.u('sc'))
        kd = s.i('kind'); fix = [(s.u('fix'), s.i('fix')) for _ in range(s.u('fix'))]; rec.append((md, z, (bool(q & 8), hid) if c else None, rad, sc, kd, fix, ro))
    return box, rec


def frame(ns, n, fl, imports=(), proof='by decide +kernel'):      # the text round the numbers; some files use a faster lemma for the single tests
    f = 'true' if fl else 'false'
    a = 'import HpG354L.PackV3\n' + ''.join('import %s\n' % m for m in imports) + '\nset_option Elab.async false\n\nnamespace %s\nopen HpG354L.PackV1 HpG354L.PackV3\n\nnoncomputable def D : List Nat := [' % ns
    t = ''.join('theorem c%d : tileOkK %s (nthD D %d) = true := %s\n' % (i, f, i, proof) for i in range(n))
    e = 'theorem e : (D.drop %d).all (tileOk %s) = true := by decide +kernel\n' % (n, f)
    k = 'set_option maxRecDepth 100000 in\ntheorem ok : D.all (tileOk %s) = true :=\n  ' % f + ''.join('all_stepK (D := D) (k := %d) c%d (' % (i, i) for i in range(n)) + 'e' + ')' * n + '\n'
    return a, ']\n\n' + t + e + k + '\nend %s\n' % ns


def text(ns, hexs, fl, imports=(), proof='by decide +kernel'):
    a, z = frame(ns, len(hexs), fl, imports, proof); return a + ',\n  '.join('0x' + h for h in hexs) + z


def pack(f):                         # 455 whole numbers -> hexadecimal digits of the packed number
    z = [2 * k if k >= 0 else -2 * k - 1 for k in f]; w = max(1, max(z).bit_length()); fm = '0%db' % w
    return '%x' % (int(''.join([format(k, fm) for k in reversed(z)]), 2) << 8 | w)
