"""hull_parts.py CHAIN OUT PARTS: the same boxes with another number of parts for the rational bounds (hull): PARTS = the number of parts of every box in the order of the files Box0, Box1, .., written as 16*34 or 32,16*6,8*31. Eight parts are the rule; some boxes near a boundary need more until the test on the bounds passes. A minus sign at the end: only the first boxes, as many as numbers, are written."""
import json, os, sys
sys.set_int_max_str_digits(0)
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import fxlean as FL
CHAIN, OUT = sys.argv[1:3]
cut = sys.argv[3].endswith('-'); parts = [int(a) for w in sys.argv[3].rstrip(',-').split(',') for a in [w.split('*')[0]] * int(w.split('*')[1] if '*' in w else 1)]
boxes = [json.loads(l) for l in open(os.path.join(CHAIN, 'boxes.jsonl'))]
if cut: boxes = boxes[:len(parts)]          # only the first boxes of this leg are used
if len(parts) != len(boxes): sys.exit('%d boxes, %d numbers of parts' % (len(boxes), len(parts)))


def horner(coeffs, D):
    acc = FL.ZERO
    for c in reversed(coeffs): acc = FL.iadd(FL.pt(c), FL.imul(D, acc))
    return acc


os.makedirs(OUT)
with open(os.path.join(OUT, 'boxes.jsonl'), 'w') as o:
    for b, ns in zip(boxes, parts):
        h = b['hN']; w = 2 * h // ns; H = []
        assert w * ns == 2 * h
        for s in range(ns):
            D = (s * w - h, (s + 1) * w - h, h); row = []
            for l, P in enumerate(b['Pg']):
                E = horner(P, D); assert E[2] <= FL.AMAX
                lo, hi = E[0] - b['K'][l], E[1] + b['K'][l]; cen = (lo + hi) // 2; row.append([cen, max(cen - lo, hi - cen) + 2])
            H.append(row)
        b['H'] = H; o.write(json.dumps(b) + '\n')
open(os.path.join(OUT, 'meta.json'), 'w').write(open(os.path.join(CHAIN, 'meta.json')).read())
