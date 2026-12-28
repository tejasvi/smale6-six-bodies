"""certs.py: worker for the certificates made with numpy.  make.py starts one for each kernel (the kernel has to be chosen before numpy is loaded).
Reads one job a line (JSON): chart, conj, digits of the mantissa of every certificate, boxes [pc, h], starts {place: [bits, twelve numbers]}, given (places whose certificate is not needed),
slow (places to be done without the fast helper); answers a line "W P" a certificate."""
import json
import os
import sys

import mpmath as mp

import certificate as CT
import face_chart as FC

SC = 1 << 80
CHARTS = {}


def start_of(n, bits):
    return [mp.mpc(mp.mpf(n[j]) / (1 << bits), mp.mpf(n[6 + j]) / (1 << bits)) for j in range(6)]


def along(prev, pc):
    x, V, p = prev
    d = [mp.mpf(pc[t] - p[t]) / SC for t in range(3)]
    return [x[j] + mp.mpc(sum(mp.mpf(V[j][t]) * d[t] for t in range(3)) / SC, sum(mp.mpf(V[6 + j][t]) * d[t] for t in range(3)) / SC) for j in range(6)]


def file_of(ch, M, boxes, starts, given, slow=()):
    """given: places whose certificate stands in the table; they are only used as a start for the next one, and when that fails the next one has a start of its own"""
    out, prev = [], None
    for i, (pc, h) in enumerate(boxes):
        mp.mp.dps = 40
        if i in given:
            try:
                D, X = CT.certificate(ch, pc, h, start_of(starts[str(i)][1], starts[str(i)][0]) if str(i) in starts else along(prev, pc), 40)
                prev = (X, D['V'], pc)
            except Exception:
                prev = None
            out.append((0, 0))
            continue
        if str(i) in starts:
            s = start_of(starts[str(i)][1], starts[str(i)][0])
        else:                                                # along the slope of the certificate before
            s = along(prev, pc)
        D, X = CT.certificate(ch, pc, h, s, 40, fast=i not in slow)
        out.append(CT.pack(D, M[i]))
        prev = X, D['V'], pc
    return out


if __name__ == '__main__':
    data = sys.argv[1]
    for l in sys.stdin:
        q = json.loads(l)
        k = q['chart'], q['conj']
        if k not in CHARTS:
            CHARTS[k] = FC.FaceChart('%s/charts/%s.json' % (data, q['chart']), conj=q['conj'])
        for w, p in file_of(CHARTS[k], q['M'], q['boxes'], q['starts'], set(q.get('given', ())), set(q.get('slow', ()))):
            sys.stdout.write('%d %x\n' % (w, p))
        sys.stdout.flush()
