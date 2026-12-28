import json, sys
from fractions import Fraction as F
D = int(sys.argv[1]); K = lambda p: tuple((int(a), bool(h)) for a, h in p['path']); n = 0
for l in sys.stdin:
    d = json.loads(l); A = {K(p)[:D] for p in d['open'] if len(p['path']) > D}; under = lambda k: any(k[:i] in A for i in range(1, len(k) + 1))
    if A:
        P = [p for p in d['parts'] if not under(K(p))]; O = [p for p in d['open'] if not under(K(p))] + [dict(path=[[a, h] for a, h in k], rec=None, lab='coarser') for k in sorted(A)]
        ks = sorted(map(K, P + O)); assert sum((F(1, 2 ** len(k)) for k in ks), F(0)) == 1 and not any(b[:len(a)] == a for a, b in zip(ks, ks[1:])), d['cert_id']
        d['parts'], d['open'] = P, O
    print(json.dumps(d)); n += 1
sys.stderr.write('lines %d\n' % n)
