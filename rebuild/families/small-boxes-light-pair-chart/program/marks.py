"""marks.py: the last digits of the matrix leaves that the numerical library proposed otherwise than cnum.py and matrix.c do, packed for blocks of boxes.
A box = list over its trees with a case tree (kinds a and t, in the order of the shape string) of lists over their matrix leaves; an entry is None or [seven differences of the weights, [[place, difference], ..], None or [k1, k2]]."""
import json, lzma, struct
import numpy as np
F = [dict(id=lzma.FILTER_LZMA2, preset=9 | lzma.PRESET_EXTREME, lc=0, lp=0, pb=0)]
def _z(b): return lzma.compress(b, lzma.FORMAT_RAW, filters=F)
def _u(b): return lzma.decompress(b, lzma.FORMAT_RAW, filters=[dict(id=lzma.FILTER_LZMA2, dict_size=1 << 26)])
def pack(boxes):
    n = [len(b) for b in boxes]; c = [len(t) for b in boxes for t in b]; L = [e for b in boxes for t in b for e in t]; g = [[i, j, v] for i, e in enumerate(L) if e for j, v in enumerate(e[0]) if abs(v) >> 30]          # the few large differences stand by themselves
    w = np.array([[0 if abs(v) >> 30 else v for v in e[0]] if e else [0] * 7 for e in L], np.int64).reshape(-1, 7); z = np.where(w < 0, -2 * w - 1, 2 * w).astype(np.uint32)
    s = [[i, p, d] for i, e in enumerate(L) if e for p, d in e[1]]; k = [[i] + list(e[2]) for i, e in enumerate(L) if e and e[2]]
    for q in reversed(range(1, len(s))): s[q][0] -= s[q - 1][0]
    P = [_z(json.dumps([n, s, k, g], separators=(',', ':')).encode()), _z(np.array(c, '<u2').tobytes()), _z(b''.join(((z >> 8 * q) & 255).astype(np.uint8).T.tobytes() for q in range(4)))]; return struct.pack('<4I', len(L), *map(len, P)) + b''.join(P)
def unpack(B):
    m, *k = struct.unpack_from('<4I', B); o = 16; P = []
    for x in k: P.append(_u(B[o:o + x])); o += x
    n, s, ch, g = json.loads(P[0]); c = np.frombuffer(P[1], '<u2').tolist(); y = np.frombuffer(P[2], np.uint8).reshape(4, 7, m).astype(np.int64); z = (y[0] | y[1] << 8 | y[2] << 16 | y[3] << 24).T; w = np.where(z & 1, -(z + 1) // 2, z // 2).tolist(); S = {}; i = 0; C = {q[0]: q[1:] for q in ch}
    for d, p, v in s: i += d; S.setdefault(i, []).append([p, v])
    for q, j, v in g: w[q][j] = v
    L = [[w[i], S.get(i, []), C.get(i)] if any(w[i]) or i in S or i in C else None for i in range(m)]; R = []; a = b = 0
    for q in n:
        t = []
        for x in c[a:a + q]: t.append(L[b:b + x]); b += x
        R.append(t); a += q
    return R
