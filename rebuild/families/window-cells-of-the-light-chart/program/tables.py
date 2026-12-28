"""tables.py: the table of one cell, data/cells/<cell>.xz: a chain of xz streams (any xz program unpacks them one behind the other). First a line of JSON (its field lengths: the bytes of the parts that follow), then the certificates of the records, the shapes of the cut trees, the cuts, the choices of the leaves (record number plus 1, or 0 for none; solution by solution).
read(path) gives a dictionary: head fields; recs = for each of the 120 solutions the list (module, prefix, kind, line, l, nq); trees = one or two trees (preorder: (axis, cut) | ('l', leaf) | ('o', test)); IX = for each leaf 120 record numbers (65535: none)."""
import json, lzma
KINDS = ['A', 'B', 'Cp', 'Cm', 'D2p', 'D2m', 'D1p', 'D1m', 'N0', 'N1', 'N2', 'N3', 'N4']; NONE = 65535


def put(L):
    """numbers below 2^14 (2^21) as two (three) bytes of seven digits each, the upper digit always 1, so that no byte is a letter or a figure: a byte 130 (131), then all first bytes, then all second bytes .."""
    w = 2 if not L or max(L) < 1 << 14 else 3; return bytes([128 + w]) + b''.join(bytes(v >> 7 * k & 127 | 128 for v in L) for k in range(w - 1, -1, -1))


def get(b):
    w = b[0] - 128; n = len(b) // w; P = [b[1 + k * n:1 + (k + 1) * n] for k in range(w)]
    return [(x & 127) << 7 | y & 127 for x, y in zip(*P)] if w == 2 else [(x & 127) << 14 | (y & 127) << 7 | z & 127 for x, y, z in zip(*P)]


def pack(x):
    F = [{'id': lzma.FILTER_LZMA2, 'preset': 9 | lzma.PRESET_EXTREME, 'dict_size': 1 << 26}]; return lzma.compress(x, format=lzma.FORMAT_XZ, check=lzma.CHECK_CRC32, filters=F)


def write(path, head, recs, trees, IXs):
    mods = head['modules']; mi = {m: i for i, m in enumerate(mods)}; R = [r for l in recs for r in l]; S = [json.dumps(head, separators=(',', ':'), sort_keys=True).encode()]
    assert max(map(len, recs)) < NONE and len(mods) < 1 << 20; pre = -1; dm = []
    for r in R: m = mi[r[0]]; dm.append((m - pre) & 0x1fffff); pre = m
    S += [put(dm), put([int(r[1][1:]) for r in R]), bytes(KINDS.index(r[2]) for r in R), bytes(r[4] | (r[5] // 4) << 2 for r in R)]
    for T, IX in zip(trees, IXs):
        sh = bytes((t[0] if isinstance(t[0], int) else 3 if t[0] == 'l' else 4 + t[1]) for t in T); cu = ' '.join(str(t[1]) for t in T if isinstance(t[0], int)).encode(); j = [t[1] for t in T if t[0] == 'l']; assert j == list(range(len(IX)))
        S += [sh, cu, put([0 if IX[j][z] == NONE else IX[j][z] + 1 for z in range(120) for j in range(len(IX))])]
    S[0] = json.dumps(dict(head, lengths=[len(x) for x in S[1:]]), separators=(',', ':'), sort_keys=True).encode() + b'\n'; P = [pack(s) for s in S]
    with open(path, 'wb') as f: [f.write(p) for p in P]
    return [len(p) for p in P]


def read(path):
    with lzma.open(path) as f: t = json.loads(f.readline()); S = [None] + [f.read(k) for k in t['lengths']]
    mods = t['modules']; dm, pf, kd, fg = get(S[1]), get(S[2]), S[3], S[4]; R = []; m = -1
    for i in range(len(kd)): m = (m + dm[i]) & 0x1fffff; k = KINDS[kd[i]]; R.append((mods[m], 'c%d' % pf[i], 'N' if k[0] == 'N' else k, int(k[1]) if k[0] == 'N' else None, fg[i] & 3, 4 * (fg[i] >> 2)))
    recs = []; a = 0
    for c in t['counts']: recs.append(R[a:a + c]); a += c
    t['recs'] = recs; t['trees'] = []; t['IX'] = []
    for i in range(5, len(S), 3):
        cu = iter(S[i + 1].split()); T = []; j = 0
        for x in S[i]:
            if x < 3: T.append((x, int(next(cu))))
            elif x == 3: T.append(('l', j)); j += 1
            else: T.append(('o', x - 4))
        c = [v - 1 if v else NONE for v in get(S[i + 2])]; n = len(c) // 120; cols = [c[z * n:(z + 1) * n] for z in range(120)]; t['trees'].append(T); t['IX'].append(list(zip(*cols)))
    return t
