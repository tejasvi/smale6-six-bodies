#!/usr/bin/env python3
"""Packing of numbers and of sign tables for one_leaf.py."""
import sys, os, json, time
sys.set_int_max_str_digits(0)

K, N = 5, 8
NF = 2 * K + 4 * N + 2 * K * N + 2 * N * N + 2 * N * N * K


def unpack(P, W, m):
    off = 1 << (W - 1)
    mask = (1 << W) - 1
    return [((P >> (W * i)) & mask) - off for i in range(m)]


def pack(fields, W):
    off = 1 << (W - 1)
    P = 0
    for i, v in enumerate(fields):
        u = v + off
        if not (0 <= u < (1 << W)):
            raise ValueError('field %d out of range for W %d' % (i, W))
        P |= u << (W * i)
    return P


def pack_auto(fields, W0):
    W = W0
    while True:
        try:
            return pack(fields, W), W
        except ValueError:
            W += 32


def chain_ok(lo, hi, ps):
    if not ps:
        return False
    c, h = ps[0]
    if not (c - h <= lo):
        return False
    return hi <= c + h or chain_ok(c + h, hi, ps[1:])

