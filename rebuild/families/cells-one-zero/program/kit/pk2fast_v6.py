"""pk2fast_v5 with wider stream fields where needed: fields of 96 bits as long as every digit is below 2^95, else 128 bits (cert["wd"])."""
import pk2fast_v5 as _V5
from pk2fast_v5 import *  # noqa: F401,F403
import pk2fast_v3 as _V3

WIDE = 128
NARROW = 96


def dec_stream(x, wd, n):
    """the n digits of a stream with wd-bit fields (LSB first, field = 2 |v| + sign bit), as in PK2.decFields / pk2_xg_twin_v1.decMixGo"""
    m = (1 << wd) - 1
    return [(-(f >> 1) if f & 1 else f >> 1) for f in [(int(x) >> (wd * i)) & m for i in range(n)]]


def cert_streams(cert, ts6, tsY):
    """(stream, ts) for every stream of a pk2fast certificate: cen_st[l] = [[re, im]], Y_st[a][j] = [[re, im]], par_st[l] (empty here)"""
    out = []
    for l in cert['cen_st']:
        for p in l:
            out += [(p[0], ts6), (p[1], ts6)]
    for row in cert['Y_st']:
        for c in row:
            for p in c:
                out += [(p[0], tsY), (p[1], tsY)]
    for l in cert['par_st']:
        for p in l:
            out += [(p[0], ts6), (p[1], ts6)]
    return out


def max_digit(cert, ts6, tsY, wd):
    return max([0] + [abs(v) for s, ts in cert_streams(cert, ts6, tsY) for v in dec_stream(s, wd, len(ts))])


class Kernel(_V5.Kernel):
    def cell(s, p0, H, x0, facs=(1.3, 1.7), certout=False, its=5):
        if not certout:
            return super().cell(p0, H, x0, facs=facs, certout=False, its=its)
        XT = _V3.XT
        enc0 = XT.enc_stream
        XT.enc_stream = lambda wd, ts, coef: enc0(WIDE, ts, coef)
        try:
            r = super().cell(p0, H, x0, facs=facs, certout=True, its=its)
        finally:
            XT.enc_stream = enc0
        q = r.get('cert')
        if q is None:
            return r
        assert q['lam_st'] == [] and all(len(x) == 0 for x in q['par_st']), 'v3 certificate form'
        md = max_digit(q, s.ts6, s.tsY, WIDE)
        r['max_digit_bits'] = md.bit_length()
        if md < 2 ** (NARROW - 1):
            re96 = lambda x, ts: enc0(NARROW, ts, dict(zip(ts, dec_stream(x, WIDE, len(ts)))))
            q['cen_st'] = [[[re96(p[0], s.ts6), re96(p[1], s.ts6)] for p in l] for l in q['cen_st']]
            q['Y_st'] = [[[[re96(p[0], s.tsY), re96(p[1], s.tsY)] for p in c] for c in row] for row in q['Y_st']]
            q['wd'] = q['WD'] = NARROW
        else:
            q['wd'] = q['WD'] = WIDE
        return r
