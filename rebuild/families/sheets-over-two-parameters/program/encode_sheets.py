#!/usr/bin/env python3
"""The way back: Lean texts -> one table.  Not needed to write the texts."""
import json
import lzma
import os
import re
import sys
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import tile_numbers as P  # noqa: E402
import tile_text as X  # noqa: E402
import sheet_text as W  # noqa: E402

SYSTEM = re.compile(r'_(R|Cpm|Cmm|CppS|Cpp)_(?=(?:sh|s|T|M|G)\d)')


def zigzag(x):
    return (x << 1) if x >= 0 else ((-x << 1) - 1)


def encode_tile(system, v):
    if any(v[24 + 21 * k] for k in range(7)):
        return None
    c, odd = [v[k] for k in W.ORDER], {}
    T = P.predict(system, v[0], v[1], v[2], v[3], [(v[4 + 21 * k], v[5 + 21 * k]) for k in range(7)])
    for k, y in enumerate(T, 18):
        u = P.unit(y)
        d = c[k] - (P.near(y, u) << u)
        if d & ((1 << u) - 1):
            odd[k] = c[k]
            c[k] = 0
        else:
            c[k] = d >> u
    return c, odd


def make_table(S, items):
    """items: (module, text) in rising order -> bytes of the table"""
    names, systems, tiles, odd, rows, texts = [], [], [], {}, [], []
    for m, s in items:
        assert W.TILE not in s and '@@@' not in s and s.isascii(), m
        q = SYSTEM.search(m)
        ch = q.group(1) if q else '-'
        out, n = [], 0
        for x in X.split(s):
            if isinstance(x, str):
                out.append(x)
                continue
            r = encode_tile(S[ch], x) if ch in S else None
            if r is None:
                out.append(X.text(x))
                continue
            if r[1]:
                odd[str(len(rows))] = {str(k): z for k, z in r[1].items()}
            rows.append(r[0])
            out.append(W.TILE)
            n += 1
        names.append(m)
        systems.append(ch)
        tiles.append(n)
        texts.append(''.join(out))
    cols = [[zigzag(r[c]) for r in rows] for c in range(W.NCOL)]
    wid = [(max(z).bit_length() + 7) // 8 if z else 0 for z in cols]
    b = bytearray(wid)
    for p in range(max(wid)):
        for c in range(W.NCOL):
            if wid[c] > p:
                b += bytes((z >> (8 * p)) & 255 for z in cols[c])
    head = json.dumps({'names': names, 'systems': systems, 'tiles': tiles, 'odd': odd}, separators=(',', ':'))
    t = head + '\n' + b.hex() + '\n' + W.NEXT.join(texts)
    return lzma.compress(t.encode('ascii'), format=lzma.FORMAT_XZ, filters=[{'id': lzma.FILTER_LZMA2, 'preset': 6 | lzma.PRESET_EXTREME, 'lc': 3, 'lp': 1, 'pb': 1}])
