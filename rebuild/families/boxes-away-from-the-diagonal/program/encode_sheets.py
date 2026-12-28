#!/usr/bin/env python3
"""The way back: Lean texts -> one table.  Not needed to write the texts."""
import json
import lzma
import os
import re
import sys
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import tile_text as X  # noqa: E402
import sheet_text as W  # noqa: E402

LEVEL = 6                              # packing level of a table; the strongest one gains 1 % and takes half as long again
SYSTEM = re.compile(r'^(AM\dF)_')
FEW = 20                               # so many numbers of a tile may differ from way 1, 2 or 3 and are kept as they are


def zigzag(x):
    return (x << 1) if x >= 0 else ((-x << 1) - 1)


def away(x, q, u):
    """distance of x from q units, or None if x is no multiple of the unit"""
    d = x - (q << u)
    return None if d & ((1 << u) - 1) else d >> u


def encode_tile(system, v, last='1'):
    """numbers of a tile -> (way, columns, exceptions); last = the way of the tile before, it is tried first"""
    if any(v[24 + 21 * k] for k in range(7)):
        return None
    c = [v[k] for k in W.ORDER]
    z, rest = c[4:18], c[18:W.SCALE - 2]
    s = [away(x, *W.scale(z[2 * k], z[2 * k + 1])) for k, x in enumerate(c[W.SCALE:W.SCALE + 7])]
    odd = {str(W.SCALE + k): c[W.SCALE + k] for k, x in enumerate(s) if x is None}
    tail = c[W.SCALE - 2:W.SCALE] + [0 if x is None else x for x in s] + c[W.SCALE + 7:]
    rough = [x >> W.CUT for x in z]
    for way in sorted('132', key=lambda w: w != last):
        if way == '3':
            r = [x << W.CUT for x in rough]
            r = W.exact(system, c[:4], list(zip(r[::2], r[1::2])))
            if r is None or r[:14] != z:
                continue
            r = r[14:]
        else:
            r = W.doubles(c[:4], z, way == '2')
        off = {str(k): x for k, (x, y) in enumerate(zip(rest, r), 18) if x != y}
        if len(off) <= FEW:
            return way, c[:4] + (rough if way == '3' else z) + [0] * 420 + tail, {**odd, **off}
    d = [away(x, q, u) for x, (q, u) in zip(rest, W.nearest(system, c[:4], list(zip(z[::2], z[1::2]))))]
    odd.update((str(k), c[k]) for k, x in enumerate(d, 18) if x is None)
    return '0', c[:18] + [0 if x is None else x for x in d] + tail, odd


def block(rows, cols):
    """columns by whole bytes: the widths, then the lowest bytes of all columns, and so on"""
    z = [[zigzag(r[c]) for r in rows] for c in cols]
    wid = [(max(y).bit_length() + 7) // 8 if y else 0 for y in z]
    b = bytearray(wid)
    for p in range(max(wid)):
        for w, y in zip(wid, z):
            if w > p:
                b += bytes((x >> (8 * p)) & 255 for x in y)
    return b


def make_table(S, items):
    """items: (module, text) in rising order -> bytes of the table"""
    names, systems, tiles, odd, rows, texts, ways, last = [], [], [], {}, {w: [] for w in W.COLUMNS}, [], [], '1'
    for m, s in items:
        assert not any(x in s for x in (X.RECORD, X.PACKED, '@@@')) and s.isascii(), m
        q = SYSTEM.search(m)
        ch = 'X' if q else '-'
        out, n = [], 0
        for x in X.split(s):
            if isinstance(x, str):
                out.append(x)
                continue
            form, v = x
            r = encode_tile(S[ch], v, last) if ch in S else None
            if r is None:
                out.append(X.text(v) if form == X.RECORD else X.packed(v))
                continue
            last = r[0]
            if r[2]:
                odd[str(len(ways))] = r[2]
            ways.append(last)
            rows[last].append(r[1])
            out.append(form)
            n += 1
        names.append(m)
        systems.append(ch)
        tiles.append(n)
        texts.append(''.join(out))
    b = b''.join(block(rows[w], W.COLUMNS[w]) for w in W.COLUMNS)
    head = json.dumps({'names': names, 'systems': systems, 'tiles': tiles, 'ways': ''.join(ways), 'odd': odd}, separators=(',', ':'))
    t = head + '\n' + b.hex() + '\n' + W.NEXT.join(texts)
    return lzma.compress(t.encode('ascii'), format=lzma.FORMAT_XZ, filters=[{'id': lzma.FILTER_LZMA2, 'preset': LEVEL, 'lc': 3, 'lp': 1, 'pb': 1}])
