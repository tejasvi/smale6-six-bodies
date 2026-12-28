"""records.py: the numbers of a new certificate over a small box as Lean definitions. A record is a list of 2052 whole numbers at 2^-80: centre and half widths of the box (3 + 3), centres of the 11 unknowns (22), radii (22), slopes (22 x 3), an approximate
inverse of the matrix of derivatives (22 x 22) and its three derivatives. engine/records.cpp computes them out of the box and the polynomials of the parent; here they are packed, and turned into affine polynomials in the coordinates of the box."""
import re
SC = 1 << 80; S64 = 1 << 64
NUM = re.compile(r'\(\.(ofNat|negSucc) (\d+)\)'); num = lambda t: [int(b) if a == 'ofNat' else -int(b) - 1 for a, b in NUM.findall(t)]
CP = re.compile(r'⟨\[(.*?)\], \[(.*?)\], (\d+), (\d+)⟩', re.S)
I = lambda n: '(.ofNat %d)' % n if n >= 0 else '(.negSucc %d)' % (-n - 1)
LINE = re.compile(r'^theorem i([SN]\d+_\d+) : (newB \(DofP 3 11 (\d+) \S+\.Fp Pw\S+\) \(DofP 3 11 \d+ \S+\.Fp P\S+\)|affN A\S+) (\S+) \S+ \S+ \(b3 (.*?)\) \(b3 (.*?)\) \(b3 ', re.M)          # the check of a record: name, width of the packed numbers, parent, box in the parent's coordinates


def fields(D):
    J = lambda x: [int(v) for v in x]; return J(D['pc']) + J(D['h']) + J(D['cR']) + J(D['cI']) + J(D['rR']) + J(D['rI']) + [int(x) for a in D['V'] for x in a] + [int(x) for a in D['Y'] for x in a] + [int(x) for y in D['Y1'] for a in y for x in a]


def pack(o, W):
    off = 1 << (W - 1); return int.from_bytes(b''.join(int.to_bytes((o[i] + off) | ((o[i + 1] + off) << W if i + 1 < len(o) else 0), W // 4, 'little') for i in range(0, len(o), 2)), 'little')


def own(o):
    """position and half widths of the box at 2^-64; the affine polynomials of the 11 unknowns with their radii"""
    pc, h = [x // 65536 for x in o[:3]], [x // 65536 for x in o[3:6]]; cp = []; rd = lambda x, d: (2 * x + d) // (2 * d)
    for j in range(11):
        e = []
        for a in (j, 11 + j):
            c, r = o[6 + a], o[28 + a]; V = o[50 + 3 * a:53 + 3 * a]; a0 = rd(c, 65536); b = [rd(v * k, SC) for v, k in zip(V, h)]
            t = abs(c - 65536 * a0) * S64 + sum(abs(v * k - SC * z) for v, k, z in zip(V, h, b)) + r * S64; e.append((a0, *b, -(-t // SC)))
        cp.append(e)
    return pc, h, cp


def lines(k, W, o, w=None, s=None):
    """{kind: definition} of record k: P, Pw (sharp and wide record), pc, h, cp, w (the weights in the check of uniqueness); A in place of P, Pw, w for a box with affine polynomials"""
    d = {}; pc, h, cp = own(o); li = lambda x: '[%s]' % ', '.join(map(str, x))
    d['pc'] = 'noncomputable def pc%s : List ℤ := %s' % (k, li(pc)); d['h'] = 'noncomputable def h%s : List ℤ := %s' % (k, li(h)); d['cp'] = 'noncomputable def cp%s : List KL2.CP := [%s]' % (k, ',\n  '.join('affCP %s %d %d' % (' '.join(I(x) for x in e[0][:4] + e[1][:4]), e[0][4], e[1][4]) for e in cp))
    if w is None: d['A'] = 'noncomputable def A%s : KDataT := affD %s' % (k, ' '.join(li(x) for x in (o[:3], o[3:6], o[6:17], o[17:28], o[28:39], o[39:50], o[50:]))); return d
    P, Q = pack(o, W), pack(w, W); d['P'] = 'noncomputable def P%s : Nat := nat_lit 0x%x' % (k, P); d['Pw'] = 'noncomputable def Pw%s : Nat := Nat.add P%s (nat_lit 0x%x)' % (k, k, Q - P); d['w'] = '0x%x' % sum(x << 128 * b for b, x in enumerate(s)); return d
