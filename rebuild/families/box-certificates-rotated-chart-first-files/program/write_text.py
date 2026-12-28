#!/usr/bin/env python3
"""write_text.py MODULE OUT        writes the Lean text of one module (RWCP.P3F.*, RWCP.ProdR.*, RWCP.ProdR0.*) to OUT/<its path>.lean
write_text.py --all LIST OUT    the same for every module of a list (one name a line)

A module holds the certificates of up to fifty boxes. The numbers of a certificate stand in a table data/tables/<table>.xz
(README.md says in which order); this program packs them into one whole number each and puts them into the frame of the text.
Whole numbers only, Python 3.8 or newer, nothing but its standard library: the same bytes on every machine."""
import lzma
import math
import os
import struct
import sys

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
C = 80            # all numbers of a certificate are whole multiples of 2^-80
NI, NF = 29, 240  # 29 whole numbers and 240 binary fractions a certificate

HELP = """theorem forall_lt_one {P : Nat → Prop} (a : Nat) (h : P a) : ∀ k, a ≤ k → k < a + 1 → P k := by
  intro k h1 h2
  have : k = a := by omega
  subst this
  exact h

theorem forall_lt_split {P : Nat → Prop} (a b c : Nat) (h1 : ∀ k, a ≤ k → k < b → P k)
    (h2 : ∀ k, b ≤ k → k < c → P k) : ∀ k, a ≤ k → k < c → P k := by
  intro k ha hc
  by_cases hb : k < b
  · exact h1 k ha hb
  · exact h2 k (by omega) hc

"""

# the three frames: import, names that are opened, test, statement, theorem that gives it, second test, theorem that gives it, words
NEW = dict(imp='RGC1H4.P3K4V1', opn=' RGC1H4.P3G', test='rgOKPFd', state='XOK', by='rg_all_soundFd', second='kcheckK2', by2='rg_all_kcheckK2Fd',
           words='RGC1H4.P3G.rgOKPFd', short='XOK (existence, uniqueness and both exclusions)', use='RGC1H4.EngRCellXV1.XOK, input of cellR_closedX')
OLD = dict(imp='TM2GK.RGBridgeR', opn='', test='rgOKPR', state='CertOKR', by='rg_all_soundR', second='kcheckK', by2='rg_all_kcheckKR',
           words='TM2GK.RGBridgeR.rgOKPR', short='CertOKR (existence, uniqueness and both exclusions)', use='RGC1H4.EngRCertV1')
ONE = dict(imp='TM2GK.RGBridgeR0', opn='', test='rgOKPR0', state='CertOK0R', by='rg_all_soundR0', second='kcheckK', by2='rg_all_kcheckKR0',
           words='TM2GK.RGBridgeR0.rgOKPR0', short='CertOK0R (existence alone)', use=None)
FRAME = {'P3F': NEW, 'ProdR': OLD, 'ProdR0': ONE}


def index():
    """module -> (table, first certificate, number of certificates)"""
    out = {}
    with lzma.open(os.path.join(HERE, 'data', 'index.tsv.xz'), 'rt') as f:
        for line in f:
            m, t, a, n = line.rstrip('\n').split('\t')
            out[m] = (t, int(a), int(n))
    return out


class Table:
    """one table: n certificates; first the 29 whole numbers as 12 bytes each, then the 240 fractions as IEEE doubles, stored
    column by column and byte by byte: byte b of whole number c of certificate i stands at place (12 c + b) n + i, byte b of
    fraction c at place 348 n + (8 c + b) n + i. Some tables have one byte more, a mask (see __init__)"""

    def __init__(self, name):
        self.name = name
        raw = lzma.open(os.path.join(HERE, 'data', 'tables', name + '.xz')).read()
        self.n, r = divmod(len(raw), 12 * NI + 8 * NF)
        assert r in (0, 1)
        if r:       # one byte more at the end: every byte before it is combined with it (exclusive or)
            raw = raw[:-1].translate(bytes(i ^ raw[-1] for i in range(256)))
        self.raw = raw

    def record(self, i):
        """[kind, centre 2, half widths 2, solution at the centre: real parts 6, imaginary parts 6, radii 6 + 6, slopes 24]
        and [approximate inverse 72, its two derivatives 72 + 72], every matrix by its left half (upper part real, lower part imaginary)"""
        n, raw = self.n, self.raw
        a, b = raw[i:12 * NI * n:n], raw[12 * NI * n + i::n]
        g = [int.from_bytes(a[12 * c:12 * c + 12], 'little', signed=True) for c in range(NI)]
        d = [int(math.ldexp(x, C)) for x in struct.unpack('<%dd' % NF, b)]
        return g + d[:24], d[24:]


def trailing(vals):
    """largest S <= 40 with every number a multiple of 2^S"""
    tz = 40
    for v in vals:
        if v:
            tz = min(tz, (v & -v).bit_length() - 1)
    return tz


def width(vals):
    """bits for the largest number with its sign, a multiple of eight"""
    return (max(abs(v) for v in vals).bit_length() + 2 + 7) // 8 * 8


def pack(g1, g2, W1, W2):
    """all numbers of a certificate side by side in one whole number, each shifted so that it is positive"""
    P = 0
    for i, v in enumerate(g1):
        u = v + (1 << (W1 - 1))
        assert 0 <= u < (1 << W1)
        P |= u << (W1 * i)
    base = W1 * len(g1)
    for j, v in enumerate(g2):
        u = v + (1 << (W2 - 1))
        assert 0 <= u < (1 << W2)
        P |= u << (base + W2 * j)
    return P


def text(module, table, recs):
    q, f, N = module, FRAME[module.split('.')[1]], len(recs)
    sh = trailing([v for r in recs for v in r[1]])
    G = [(g, [v >> sh for v in d]) for g, d in recs]
    W1, W2 = width([v for g in G for v in g[0]]), width([v for g in G for v in g[1]])
    packed = [pack(g1, g2, W1, W2) for g1, g2 in G]
    s = 'import %s\n\nset_option autoImplicit false\nset_option maxRecDepth 100000\n\n' % f['imp']
    s += '/-! # %s: %d certificates of the table %s, compact layout W1 = %d,\n' % (q, N, table, W1)
    if f is ONE:
        s += 'W2 = %d, S = %d; for each one the interval Newton test on the rotated system (%s);\n`sound0`: RGC1H4.EngR.%s. -/\n\n' % (W2, sh, f['words'], f['state'])
    else:
        s += 'W2 = %d, S = %d; for each one the interval Newton test and two exclusion tests on the rotated system (%s); `sound`: RGC1H4.EngR.%s. -/\n\n' % (W2, sh, f['words'], f['state'])
    s += 'namespace %s\n\nopen HA1.GK HA1.GK.TM2 TM2GK.RGB TM2GK.RGR%s\n\n' % (q, f['opn'])
    s += HELP
    s += 'noncomputable def Ds : List Nat := [\n  ' + ',\n  '.join(str(P) for P in packed) + ']\n\n'
    s += '/-- the consumer certificate of record `i` -/\nnoncomputable def Ck (i : Nat) : RG.Eng.Cert := rgCertP %d %d %d (Ds.getD i 0)\n\n' % (W1, W2, sh)
    s += '/-- the KDataT of record `i` (leaf consumers) -/\nnoncomputable def Dk (i : Nat) : KDataT := rgDR (rgHuge %d (Ds.getD i 0)) %d %d %d (Ds.getD i 0)\n\n' % (W1, W1, W2, sh)
    for i in range(N):
        s += 'set_option maxHeartbeats 0 in\nset_option profiler true in\nset_option profiler.threshold 50 in\n'
        s += 'theorem c%d : %s %d %d %d (Ds.getD %d 0) = true := by decide +kernel\n\n' % (i, f['test'], W1, W2, sh, i)

    def tree(a, b):
        if b - a == 1:
            return '(forall_lt_one %d c%d)' % (a, a)
        m = (a + b) // 2
        return '(forall_lt_split %d %d %d %s %s)' % (a, m, b, tree(a, m), tree(m, b))
    s += 'theorem all_ok : ∀ i, 0 ≤ i → i < %d → %s %d %d %d (Ds.getD i 0) = true :=\n  %s\n\n' % (N, f['test'], W1, W2, sh, tree(0, N))
    s += '/-- **%s for every certificate of the module** -/\n' % f['short']
    name = 'sound0' if f is ONE else 'sound'
    s += 'theorem %s : ∀ i < %d, RGC1H4.EngR.%s (Ck i) := %s %d %d %d %d Ds all_ok\n\n' % (name, N, f['state'], f['by'], N, W1, W2, sh)
    s += '/-- the interval Newton part of every certificate -/\n'
    s += 'theorem kok : ∀ i < %d, (Dk i).%s = true := %s %d %d %d %d Ds all_ok\n\n' % (N, f['second'], f['by2'], N, W1, W2, sh)
    if f['use']:
        s += '/-- the form in which it is used (%s) -/\n' % f['use']
        s += 'example : RGC1H4.EngR.%s (Ck 0) := sound 0 (by norm_num)\n\n' % f['state']
    s += 'end %s\n\n#print axioms %s.all_ok\n#print axioms %s.%s\n#print axioms %s.kok\n' % (q, q, q, name, q)
    return s


def main():
    if hasattr(sys, 'set_int_max_str_digits'):
        sys.set_int_max_str_digits(0)
    if sys.argv[1] == '--all':
        names, out = open(sys.argv[2]).read().split(), sys.argv[3]
    else:
        names, out = [sys.argv[1]], sys.argv[2]
    ix, tab = index(), None
    for m in sorted(names, key=lambda m: ix[m]):
        table, first, n = ix[m]
        if tab is None or tab.name != table:
            tab = Table(table)
        p = os.path.join(out, *m.split('.')) + '.lean'
        os.makedirs(os.path.dirname(p), exist_ok=True)
        with open(p, 'w', encoding='utf8', newline='\n') as f:
            f.write(text(m, table, [tab.record(first + i) for i in range(n)]))


if __name__ == '__main__':
    main()
