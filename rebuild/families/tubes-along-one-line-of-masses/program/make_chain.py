"""make_chain.py MODULE OUT : writes the Lean texts of the whole chain to which MODULE belongs (records in tens, the list of the chain, side conditions).
Everything is computed from one line of data/starts.tsv: the zero at the reference mass and the system of coordinates."""
import hashlib
import lzma
import os
import sys
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import interval_kit as G
import chain_search as Z
import charts as C
import lean_texts as T

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TEN = 10
MAX_SECS = 36000.0


def start(base):
    for l in open(os.path.join(HERE, 'data', 'starts.tsv')):
        a = l.rstrip('\n').split('\t')
        if a[0] == base:
            u = np.array([complex(float(x), float(y)) for x, y in (v.split(',') for v in a[3].split())], dtype=complex)
            z = [tuple(int(x) for x in v.split(',')) for v in a[4].split()] if a[4] != '-' else None
            return a[1], a[2], u, z
    raise SystemExit('no chain of the name ' + base)


def search(kind, u, anchor, wide):
    """records of the chain"""
    if kind == 'trivial':
        return Z.triv_chain(Z.Sys('raw'), u)
    if kind == 'raw':
        Z.ANCHOR_LIM = (840, 1000, 50) if wide else (1, 1, 52)
        return Z.chain(Z.Sys('raw'), u, 0.0, Z.C_END, Z.next_bb_c, 0.02, max_secs=MAX_SECS, anchor=anchor)
    if kind == 'A2SChartV1':
        sy = C.CSys(C.a2s_ce('s'))
        v = C.a2s_from_u(u, 1.0, 's')
    elif kind == 'CChartV1':
        sy = C.CSys(C.cch_ce())
        v = C.cch_from_u(u, 1.0)
    else:                                       # FarChartV2_A<h>_<sign>i
        h, di = int(kind[12]), (1 if kind[14] == '+' else -1)
        sy = C.CSys(C.far2_ce(h, di))
        v = C.far2_from_u(u, 1.0, h, di)
    v = sy.newton(v, 1.0)
    low = C.track_down(sy, v, C.S_LO)
    return Z.chain(sy, low, C.S_LO, 1.0, C.next_bb_s, 0.02, max_secs=MAX_SECS)


def texts(base):
    """{module: text} of the chain"""
    kind, rep, u, anchor = start(base)
    recs, info = search(kind.replace(' wide', ''), u, anchor, kind.endswith(' wide'))
    if recs is None or not (info['kcheck_all'] and info['touch'] and info['nest']):
        raise SystemExit('chain %s: %s' % (base, info))
    out = {}
    if kind.split()[0] in ('raw', 'trivial'):
        rows, mk, side = 'Z10RowsV2', 'mkZ', None
    else:
        _, rows, mk, side = T.SYS[kind]
        bad = T.check(recs, side)
        if bad:
            raise SystemExit('chain %s: %s' % (base, bad))
    names = []
    for k in range(0, len(recs), TEN):
        n = '%sC%d' % (base, k // TEN)
        names.append(n)
        out['RefA1C.' + n] = T.chunk_module(base, rows, mk, k // TEN, recs[k:k + TEN], k)
    s = ''.join('import RefA1C.%s\n' % m for m in names) + '\n' + T.HDR
    if side:
        s += '/-! RefA1C.%s (refA1cen1): Z10 leg chain of rep %s in %s (parameter s in [s_lo, 1], last breakpoint 2^80; rows RefA1C.%s, %s) -/\n\n' % (base, rep, kind, rows, mk)
    s += 'namespace RefA1C.%s\n\nopen HA1.GK\n\n' % base
    s += 'noncomputable def chain : List KDataA := [%s]\n\nend RefA1C.%s\n' % (', '.join('R%d' % i for i in range(len(recs))), base)
    out['RefA1C.' + base] = s
    if side:
        t = 'import RefA1C.%s\n\n' % base + T.HDR
        t += '/-! RefA1C.%sSides (refA1cen1): famsPref1 FarRecV3 side conditions of chain %s, R i = chain.getD i R0, m = %d -/\n\n' % (base, base, len(recs) - 1)
        t += 'namespace RefA1C.%sSides\n\nopen HA1.GK\n\n' % base
        t += 'noncomputable def R : ℕ → KDataA := fun i => RefA1C.%s.chain.getD i RefA1C.%s.R0\n\n' % (base, base)
        t += 'def m : ℕ := %d\n\n' % (len(recs) - 1)
        t += 'theorem sides%s : %s := by decide +kernel\n\n' % (side, T.STMT_S if side == 'S' else T.STMT_F)
        out['RefA1C.%sSides' % base] = t + 'end RefA1C.%sSides\n' % base
    return out


def main():
    import re
    m, out = sys.argv[1:3]
    g = re.fullmatch(r'RefA1C\.(Z10(?:[RT]|[KQS]b)\d+?)(?:C\d+|Sides)?', m)
    shared = os.path.join(HERE, 'data', *m.split('.')) + '.lean'
    if m == 'RefA1C.Z10RowsV2':
        t = {m: T.rows_module_v2()}
    elif re.fullmatch(r'RefA1C\.\w+', m) and os.path.exists(shared):
        t = {m: open(shared, encoding='utf-8').read()}
    elif g:
        t = texts(g.group(1))
    else:
        t = {}
    if m not in t:
        raise SystemExit('not a file of this program: ' + m)
    for n, s in t.items():
        p = os.path.join(out, *n.split('.')) + '.lean'
        os.makedirs(os.path.dirname(p), exist_ok=True)
        with open(p, 'w', encoding='utf-8') as f:
            f.write(s)
    with lzma.open(os.path.join(HERE, 'data', 'sums.tsv.xz'), 'rt') as f:
        sums = dict(line.rstrip('\n').split('\t') for line in f if line[0] != '#')
    other = [n for n, s in t.items() if sums.get(n) != hashlib.sha256(s.encode()).hexdigest()]
    if other:
        print('%d of %d files of this chain have other last digits than the published texts. Those come out with numpy 2.5.3 on a processor with AVX2.' % (len(other), len(t)), file=sys.stderr)
        sys.exit(3)


if __name__ == '__main__':
    main()
