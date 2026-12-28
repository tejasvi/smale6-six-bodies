import ast
import random
import re
import sys

U16 = 16


class W:

    def __init__(self):
        self.n = 0
        self.pos = 0

    def u(self, v, w):
        assert 0 <= v < (1 << w), (v, w)
        self.n |= v << self.pos
        self.pos += w

    def i(self, v):
        m = -v if v < 0 else v
        L = (m.bit_length() + 7) // 8
        assert L <= 255, 'integer too long for the 8-bit byte length'
        self.u(L, 8)
        self.u(1 if v < 0 else 0, 1)
        self.u(m, 8 * L)

    def tm(self, k, t):
        c, ls, qs, e = t
        assert all(0 <= x < k for x in ls), ('l index out of range', k, sorted(ls))
        assert all(0 <= s <= x < k for (s, x) in qs), ('Q index out of range or lower triangle', k, sorted(qs))
        self.i(c)
        for x in range(k):
            self.i(ls.get(x, 0))
        for s in range(k):
            for x in range(s, k):
                self.i(qs.get((s, x), 0))
        self.i(e)

    def ent(self, k, slot, a, b):
        self.u(slot, U16)
        self.tm(k, a)
        self.tm(k, b)

    def box(self, lo, hi):
        assert len(lo) == len(hi) and len(lo) < 256
        self.u(len(lo), 8)
        for v in list(lo) + list(hi):
            self.i(v)

    def bits(self, bs):
        assert len(bs) < (1 << U16)
        self.u(len(bs), U16)
        for b in bs:
            self.u(1 if b else 0, 1)


def enc_int1(v):
    w = W(); w.i(v); return w.n


def enc_tm(k, t):
    w = W(); w.tm(k, t); return w.n


def enc_ent(k, slot, a, b):
    w = W(); w.ent(k, slot, a, b); return w.n


def enc_outs(k, entries):
    assert len(entries) < (1 << U16)
    w = W(); w.u(len(entries), U16)
    for slot, (a, b) in entries:
        w.ent(k, slot, a, b)
    return w.n


def enc_box(lo, hi):
    w = W(); w.box(lo, hi); return w.n


def enc_boxes(boxes):
    assert len(boxes) < (1 << U16)
    w = W(); w.u(len(boxes), U16)
    for lo, hi in boxes:
        w.box(lo, hi)
    return w.n


def enc_bits(bs):
    w = W(); w.bits(bs); return w.n


def enc_routes(rs):
    assert len(rs) < (1 << U16)
    w = W(); w.u(len(rs), U16)
    for bs in rs:
        w.bits(bs)
    return w.n


def lean_lit(n):
    return '(nat_lit 0x%x)' % n


def _chunks(items, enc_one, limit):
    out, cur, size = [], [], U16
    for it in items:
        b = enc_one(it)
        if cur and size + b > limit:
            out.append(cur); cur, size = [], U16
        cur.append(it); size += b
    out.append(cur)
    return out


def _ent_bits(k):
    return lambda e: W_size(lambda w: w.ent(k, e[0], e[1][0], e[1][1]))


def W_size(f):
    w = W(); f(w); return w.pos


def lean_outs(k, entries, limit=60000):
    parts = _chunks(entries, _ent_bits(k), limit)
    if len(parts) == 1:
        return 'FastEval1.PackTM2.decOuts %d %s' % (k, lean_lit(enc_outs(k, parts[0])))
    return 'FastEval1.PackTM2.decOutsC %d [%s]' % (k, ', '.join(lean_lit(enc_outs(k, p)) for p in parts))


def lean_boxes(boxes, limit=60000):
    parts = _chunks(boxes, lambda b: W_size(lambda w: w.box(b[0], b[1])), limit)
    if len(parts) == 1:
        return 'FastEval1.PackTM2.decBoxes %s' % lean_lit(enc_boxes(parts[0]))
    return 'FastEval1.PackTM2.decBoxesC [%s]' % ', '.join(lean_lit(enc_boxes(p)) for p in parts)


def lean_routes(rs, limit=60000):
    parts = _chunks(rs, lambda bs: W_size(lambda w: w.bits(bs)), limit)
    if len(parts) == 1:
        return 'FastEval1.PackTM2.decRoutes %s' % lean_lit(enc_routes(parts[0]))
    return 'FastEval1.PackTM2.decRoutesC [%s]' % ', '.join(lean_lit(enc_routes(p)) for p in parts)


class R:
    def __init__(self, n):
        self.n = n

    def u(self, w):
        v = self.n & ((1 << w) - 1); self.n >>= w; return v

    def i(self):
        L = self.u(8); s = self.u(1); m = self.u(8 * L)
        return -m if s else m

    def tm(self, k):
        c = self.i()
        ls = {x: self.i() for x in range(k)}
        qs = {}
        for s in range(k):
            for x in range(s, k):
                qs[(s, x)] = self.i()
        e = self.i()
        return (c, ls, qs, e)


def dec_outs(k, n):
    r = R(n); m = r.u(U16)
    out = []
    for _ in range(m):
        slot = r.u(U16); a = r.tm(k); b = r.tm(k)
        out.append((slot, (a, b)))
    return out


def dec_boxes(n):
    r = R(n); m = r.u(U16)
    out = []
    for _ in range(m):
        c = r.u(8); lo = [r.i() for _ in range(c)]; hi = [r.i() for _ in range(c)]
        out.append((lo, hi))
    return out


def dec_routes(n):
    r = R(n); m = r.u(U16)
    out = []
    for _ in range(m):
        c = r.u(U16); out.append([bool(r.u(1)) for _ in range(c)])
    return out


def tm_eq(k, a, b):
    if a[0] != b[0] or a[3] != b[3]:
        return False
    for x in range(k + 1):
        if a[1].get(x, 0) != b[1].get(x, 0):
            return False
    for s in range(k + 1):
        for x in range(k + 1):
            if a[2].get((s, x), 0) != b[2].get((s, x), 0):
                return False
    return True


INT = r'\(?-?\d+\)?'
TM_RE = re.compile(r'\(⟨(' + INT + r'), fun t => (.*?), fun s t => (.*?), (' + INT + r')⟩ : TM\)')
L_RE = re.compile(r'if t = (\d+) then (' + INT + r')')
Q_RE = re.compile(r'if s = (\d+) ∧ t = (\d+) then (' + INT + r')')


def pint(s):
    return int(s.replace('(', '').replace(')', ''))


def parse_value(txt, tms):
    def sub(m):
        c, lch, qch, e = m.group(1), m.group(2), m.group(3), m.group(4)
        ls = {int(t): pint(v) for t, v in L_RE.findall(lch)}
        qs = {(int(s), int(t)): pint(v) for s, t, v in Q_RE.findall(qch)}
        assert lch.count('if ') == len(ls) and qch.count('if ') == len(qs), 'unparsed chain'
        k = 1 + max([t for t in ls] + [t for (s, t) in qs] + [0])
        tms.append((k, (pint(c), ls, qs, pint(e))))
        return '"TM#%d"' % (len(tms) - 1)
    t = TM_RE.sub(sub, txt)
    assert '⟨' not in t, 'unconverted anonymous constructor'
    t = re.sub(r'\btrue\b', 'True', re.sub(r'\bfalse\b', 'False', t))
    return ast.literal_eval(t)


def tmv(x, tms):
    assert isinstance(x, str) and x.startswith('TM#')
    return tms[int(x[3:])]


def zig(v):
    return 2 * v if v >= 0 else -2 * v - 1


def unz(n):
    return n // 2 if n % 2 == 0 else -(n // 2) - 1


def lean_outs_minka(k, entries):
    digs = []
    for slot, (a, b) in entries:
        for t in (a, b):
            c, ls, qs, e = t
            digs += [c] + [ls.get(x, 0) for x in range(k)] + [qs.get((s, x), 0) for s in range(k) for x in range(s, k)] + [e]
    zs = [zig(v) for v in digs]
    w = max([z.bit_length() for z in zs] + [1])
    B = 0
    for i, z in enumerate(zs):
        B |= z << (w * i)
    nf = 2 + k + k * (k + 1) // 2
    for i, v in enumerate(digs):
        assert unz((B >> (w * i)) & ((1 << w) - 1)) == v, 'minka mirror mismatch'
    assert len(digs) == len(entries) * 2 * nf
    return 'MinkA.Pack.%s %s %d [%s] 0' % ({2: 'outsP2', 3: 'outsP3'}[k], lean_lit(B), w,
                                          ', '.join(str(s) for s, _ in entries))


def conv_outs(row, tms, limit, minka_k=0):
    ents = []
    k = 1
    for slot, (a, b) in row:
        ka, ta = tmv(a, tms); kb, tb = tmv(b, tms)
        k = max(k, ka, kb)
        ents.append((slot, (ta, tb)))
    k = max(k, 2)
    if minka_k:
        assert k <= minka_k, ('row needs k', k, 'minka form', minka_k)
        conv_outs.n += len(ents)
        return lean_outs_minka(minka_k, ents)
    s = lean_outs(k, ents, limit)
    back = []
    for lit in re.findall(r'\(nat_lit (0x[0-9a-f]+)\)', s):
        back += dec_outs(k, int(lit, 16))
    assert len(back) == len(ents)
    for (s0, (a0, b0)), (s1, (a1, b1)) in zip(ents, back):
        assert s0 == s1 and tm_eq(k, a0, a1) and tm_eq(k, b0, b1), 'mirror decode mismatch'
    conv_outs.n += len(ents)
    return s
conv_outs.n = 0


def conv_boxes(row, limit):
    s = lean_boxes([(list(lo), list(hi)) for lo, hi in row], limit)
    back = []
    for lit in re.findall(r'\(nat_lit (0x[0-9a-f]+)\)', s):
        back += dec_boxes(int(lit, 16))
    assert back == [(list(lo), list(hi)) for lo, hi in row], 'box mirror mismatch'
    conv_boxes.n += len(row)
    return s
conv_boxes.n = 0


def conv_routes(row, limit):
    s = lean_routes([list(r) for r in row], limit)
    back = []
    for lit in re.findall(r'\(nat_lit (0x[0-9a-f]+)\)', s):
        back += dec_routes(int(lit, 16))
    assert back == [list(r) for r in row], 'route mirror mismatch'
    conv_routes.n += len(row)
    return s
conv_routes.n = 0


DEF_RE = re.compile(r'^(noncomputable )?def (\w+) : (.*?) := ?(.*)$', re.S)


def convert(src, dst, oldns, newns, limit, minka=False):
    lines = open(src, encoding='utf-8').read().split('\n')
    blocks, cur = [], []
    for l in lines:
        if l and not l[0].isspace() and cur:
            blocks.append(cur); cur = []
        cur.append(l)
    if cur:
        blocks.append(cur)
    out = []
    done = []
    for b in blocks:
        txt = '\n'.join(b).replace(oldns, newns)
        m = DEF_RE.match(txt)
        if not m:
            out.append(('noncomputable ' + txt) if txt.startswith('def ') else txt)
            continue
        name, ty, val = m.group(2), m.group(3).strip(), m.group(4)
        head = 'noncomputable def %s : %s :=' % (name, ty)
        if ty in ('List (List (Nat × CTM))', 'List (List (List (Nat × CTM)))', 'List (List BoxL)',
                  'List (List (List Bool))'):
            tms = []
            v = parse_value(val, tms)
            if ty == 'List (List (Nat × CTM))':
                rows = [conv_outs(r, tms, limit, 2 if minka else 0) for r in v]
            elif ty == 'List (List (List (Nat × CTM)))':
                rows = ['[' + ', '.join(conv_outs(r, tms, limit, 3 if minka else 0) for r in rr) + ']' for rr in v]
            elif ty == 'List (List BoxL)':
                rows = [conv_boxes(r, limit) for r in v]
            else:
                rows = [conv_routes(r, limit) for r in v]
            out.append(head + ' [\n  ' + ',\n  '.join(rows) + ']')
            done.append(name)
        else:
            out.append(('noncomputable ' if not m.group(1) else '') + txt)
    txt = '\n'.join(out)
    ls = txt.split('\n')
    li = max(i for i, l in enumerate(ls) if l.startswith('import '))
    ls[li + 1:li + 1] = (['import MinkAPackV1'] if minka else []) + [
        'import FastEval1.PackTM2', 'set_option profiler true', 'set_option profiler.threshold 200', 'set_option linter.all false']
    txt = '\n'.join(ls)
    open(dst, 'w', encoding='utf-8').write(txt)
    print('converted', done, 'entries', conv_outs.n, 'boxes', conv_boxes.n, 'routes', conv_routes.n,
          'left TM literals', txt.count(': TM)'), 'bytes', len(txt), 'max literal bits',
          max([len(x) * 4 for x in re.findall(r'0x([0-9a-f]+)', txt)] + [0]))


def rint(rng, bits):
    v = rng.getrandbits(bits) if bits else 0
    return -v if rng.random() < 0.5 else v


def rtm(rng, k, bits):
    return (rint(rng, bits), {x: rint(rng, bits) for x in range(k)},
            {(s, x): rint(rng, bits) for s in range(k) for x in range(s, k)}, rint(rng, bits // 2))


def lean_int(v):
    return '(%d : Int)' % v if v >= 0 else '(-%d : Int)' % (-v)


def selftest(dst):
    rng = random.Random(20261214)
    P = 'FastEval1.PackTM2.'
    th = []
    vals = [0, 1, -1, 255, -256, 1 << 64, -(1 << 100) + 7, rint(rng, 2000)]
    th.append('theorem t_int : ' + ' ∧ '.join('%sint1 %s = %s' % (P, lean_lit(enc_int1(v)), lean_int(v)) for v in vals) +
              ' := by decide +kernel')
    for k in (2, 3, 4, 5):
        t = rtm(rng, k, 90)
        n = lean_lit(enc_tm(k, t))
        conj = ['(%stm %d %s).c = %s' % (P, k, n, lean_int(t[0])), '(%stm %d %s).e = %s' % (P, k, n, lean_int(t[3]))]
        conj += ['(%stm %d %s).l %d = %s' % (P, k, n, x, lean_int(t[1].get(x, 0))) for x in range(k + 2)]
        conj += ['(%stm %d %s).Q %d %d = %s' % (P, k, n, s, x, lean_int(t[2].get((s, x), 0)))
                 for s in range(k + 1) for x in range(k + 1)]
        th.append('theorem t_tm%d : %s := by decide +kernel' % (k, ' ∧ '.join(conj)))
    for k in (2, 4):
        ents = [(rng.randrange(1 << 16), (rtm(rng, k, 85), rtm(rng, k, 85))) for _ in range(5)]
        for nm, s in (('', lean_outs(k, ents)), ('C', lean_outs(k, ents, limit=3000))):
            th.append('theorem t_outs%d%s : (%s).map Prod.fst = [%s] ∧ (%s).map (fun e => e.2.2.Q 0 1) = [%s] ∧ '
                      '(%s).map (fun e => e.2.1.l %d) = [%s] := by decide +kernel'
                      % (k, nm, s, ', '.join(str(e[0]) for e in ents), s,
                         ', '.join(lean_int(e[1][1][2].get((0, 1), 0)) for e in ents), s, k - 1,
                         ', '.join(lean_int(e[1][0][1].get(k - 1, 0)) for e in ents)))
        e0 = ents[0]
        n = lean_lit(enc_ent(k, e0[0], e0[1][0], e0[1][1]))
        th.append('theorem t_ent%d : (%sent %d %s).1 = %d ∧ (%sent %d %s).2.2.e = %s := by decide +kernel'
                  % (k, P, k, n, e0[0], P, k, n, lean_int(e0[1][1][3])))
    boxes = [([rint(rng, 80) for _ in range(4)], [rint(rng, 80) for _ in range(4)]) for _ in range(6)] + [([], [])]

    def lbox(b):
        return '([%s], [%s])' % (', '.join(lean_int(v) for v in b[0]), ', '.join(lean_int(v) for v in b[1]))
    for nm, s in (('', lean_boxes(boxes)), ('C', lean_boxes(boxes, limit=1500))):
        th.append('theorem t_boxes%s : %s = [%s] := by decide +kernel' % (nm, s, ', '.join(lbox(b) for b in boxes)))
    th.append('theorem t_box : %sbox %s = %s := by decide +kernel' % (P, lean_lit(enc_box(*boxes[1])), lbox(boxes[1])))
    rs = [[rng.random() < 0.5 for _ in range(rng.randrange(0, 70))] for _ in range(9)] + [[]]

    def lbits(bs):
        return '[%s]' % ', '.join('true' if b else 'false' for b in bs)
    for nm, s in (('', lean_routes(rs)), ('C', lean_routes(rs, limit=200))):
        th.append('theorem t_routes%s : %s = [%s] := by decide +kernel' % (nm, s, ', '.join(lbits(b) for b in rs)))
    th.append('theorem t_bits : %sbits %s = %s := by decide +kernel' % (P, lean_lit(enc_bits(rs[2])), lbits(rs[2])))
    txt = ('import FastEval1.PackTM2\n\nset_option autoImplicit false\nset_option maxRecDepth 100000\n\n'
           '/-! # FastEval1.PT2T (generated by py/packtm_v2.py selftest): Python encoder vs Lean decoder -/\n\n'
           'namespace FastEval1.PT2T\n\n' + '\n'.join(th) + '\n\nend FastEval1.PT2T\n')
    open(dst, 'w', encoding='utf-8').write(txt)
    print('selftest theorems', len(th), 'bytes', len(txt))


def probe(dstdir):
    rng = random.Random(7)
    for kb, cnt in ((16, 32), (64, 8), (256, 2), (1024, 1)):
        name = 'PT2P%d' % kb
        defs = []
        for i in range(cnt):
            n = rng.getrandbits(kb * 1024) | (1 << (kb * 1024 - 1))
            defs.append('noncomputable def a%d : Nat := %s' % (i, lean_lit(n)))
        txt = ('set_option profiler true\nset_option profiler.threshold 10\n\n'
               '/-! # FastEval1.%s (generated by py/packtm_v2.py probe): %d literals of %d kbit -/\n\nnamespace FastEval1.%s\n\n'
               % (name, cnt, kb, name) + '\n'.join(defs) +
               '\n\ntheorem big : 0 < a0 := by decide +kernel\n\nend FastEval1.%s\n' % name)
        open('%s/%s.lean' % (dstdir, name), 'w', encoding='utf-8').write(txt)
        print(name, cnt, 'x', kb, 'kbit bytes', len(txt))


if __name__ == '__main__':
    sys.set_int_max_str_digits(0)
    cmd = sys.argv[1]
    if cmd == 'convert':
        convert(sys.argv[2], sys.argv[3], sys.argv[4], sys.argv[5], int(sys.argv[6]) if len(sys.argv) > 6 else 60000,
                len(sys.argv) > 7 and sys.argv[7] == 'minka')
    elif cmd == 'selftest':
        selftest(sys.argv[2])
    elif cmd == 'probe':
        probe(sys.argv[2])
    else:
        raise SystemExit('usage: convert | selftest | probe')
