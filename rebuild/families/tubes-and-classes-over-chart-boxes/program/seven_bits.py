#!/usr/bin/env python3
"""Bytes written with seven bits a byte, the highest bit always set, so that no word can appear by chance in a table of coded numbers.
Seven bytes become eight; the last group is filled up with zeros, and the length has to be known for reading."""


def _join(a, b):
    n = len(a)
    return (int.from_bytes(a, "little") | int.from_bytes(b, "little")).to_bytes(n, "little")


_R = [bytes((x >> (j + 1)) | 0x80 for x in range(256)) for j in range(7)]
_L = [bytes(((x & ((1 << j) - 1)) << (7 - j)) | 0x80 for x in range(256)) for j in range(8)]
_U = [bytes((x << (j + 1)) & 255 for x in range(256)) for j in range(7)]
_V = [bytes((x & 0x7F) >> (6 - j) for x in range(256)) for j in range(7)]


def to_seven(b):
    b = b + b"\0" * (-len(b) % 7)
    r = [b[j::7] for j in range(7)]
    out = bytearray(len(b) // 7 * 8)
    out[0::8] = r[0].translate(_R[0])
    for j in range(1, 7):
        out[j::8] = _join(r[j - 1].translate(_L[j]), r[j].translate(_R[j]))
    out[7::8] = r[6].translate(_L[7])
    return bytes(out)


def from_seven(d, n):
    s = [d[j::8] for j in range(8)]
    out = bytearray(len(d) // 8 * 7)
    for j in range(7):
        out[j::7] = _join(s[j].translate(_U[j]), s[j + 1].translate(_V[j]))
    return bytes(out[:n])
