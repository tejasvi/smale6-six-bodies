"""program_lines.py: the straight-line programs of a file .. Kinds (equations and their derivatives), written as lines for ptm_numbers."""
import re
ARG = r'(?:\((?:[^()]|\([^()]*\))*\)|\d+)'; NODE = re.compile(r'\.(pv|fv|cst|add|sub|neg|mul|smul) (%s(?: %s)?)' % (ARG, ARG))
def whole(s):
    if s[0] != '(': return int(s)
    q = re.fullmatch(r'\(Int\.(ofNat|negSucc) \((?:nathex% "([0-9a-f]+)"|nat_lit (\d+))\)\)', s); v = int(q.group(2), 16) if q.group(2) else int(q.group(3)); return v if q.group(1) == 'ofNat' else -v - 1
def nodes(s): return [(q.group(1),) + tuple(whole(x) for x in re.findall(ARG, q.group(2))) for q in NODE.finditer(s)]
def kinds(t):
    D = dict(re.findall(r'(?m)^(?:noncomputable )?def (\w+) : [^:=]+ := (.*)$', t)); o = {}
    def lst(n): s = D[n]; return s if s.startswith('[') else '[' + ', '.join(D[x][1:-1] for x in re.split(r'\s*\+\+\s*', s)) + ']'
    ints = lambda z: [int(v) for v in re.findall(r'\d+', z)]
    for k, s in D.items():
        if k.startswith('K_'): q = re.fullmatch(r'⟨(\d+), (\w+), (\w+), (\w+), (\w+), (\w+), (\w+), (\w+), (\w+), \[(.*)\]⟩', s).groups(); o[k[2:]] = dict(m=int(q[0]), FP=nodes(lst(q[1])), FO=ints(lst(q[2])), JP=nodes(lst(q[3])), JO=[ints(z) for z in re.findall(r'\[([\d, ]*)\]', lst(q[4])[1:-1])])
    return o
def lines(t):
    """text of the file .. Kinds -> (name of its kind, lines); an operand x of the text means: the value x steps back"""
    o = []; K = kinds(t)
    def pr(L):
        z = []
        for n, t in enumerate(L):
            a = lambda x: n - (x if x >= 1 else 1); k = t[0]
            z.append('v %d 0' % t[1] if k == 'pv' else 'f %d 0' % t[1] if k == 'fv' else 'c %d %d' % t[1:] if k == 'cst' else 'n %d 0' % a(t[1]) if k == 'neg' else 's %d %d' % (t[1], a(t[2])) if k == 'smul' else '%s %d %d' % ({'add': '+', 'sub': '-', 'mul': '*'}[k], a(t[1]), a(t[2])))
        return z
    for k, d in K.items(): o += ['K %s %d %d %d' % (k, d['m'], len(d['FP']), len(d['JP']))] + pr(d['FP']) + ['FO ' + ' '.join(map(str, d['FO']))] + pr(d['JP']) + ['JO ' + ' '.join(str(x) for r in d['JO'] for x in r)]
    return list(K)[0], '\n'.join(o) + '\n'
