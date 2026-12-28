"""read_tubes.py: a line with a tube in a text -> its numbers"""
import re
NUM = re.compile(r'nathex% "([0-9a-f]+)"|nat_lit (\d+)')
def num(s):
    m = NUM.search(s); return int(m.group(1), 16) if m.group(1) else int(m.group(2))
TUBE = re.compile(r'^(.*: (?:PTMCore1\.)?TubeC := ⟨)(\d+), (.*)⟩$')
def split_top(s):
    """parts of a list at depth 0"""
    o, d, a = [], 0, 0
    for i, c in enumerate(s):
        if c in '([': d += 1
        elif c in ')]': d -= 1
        elif c == ',' and d == 0: o.append(s[a:i].strip()); a = i + 1
    if s[a:].strip(): o.append(s[a:].strip())
    return o
def fields(s):
    """the six bracketed lists after the kind"""
    o, d, a = [], 0, None
    for m in re.finditer(r'[\[\]]', s):
        if m.group() == '[':
            if d == 0: a = m.start()
            d += 1
        else:
            d -= 1
            if d == 0: o.append(s[a + 1:m.start()])
    return o
def tube(line):
    m = TUBE.match(line)
    if not m: return None
    f = fields(m.group(3))
    if len(f) != 6: return None
    H = lambda s: [int(a, 16) if a else int(b) for a, b in NUM.findall(s)]
    cen = H(f[0]); rad = [int(x) for x in re.findall(r'\d+', re.sub(r'nat_lit', '', f[1]))]; Y = [H(r) for r in re.findall(r'\[([^\[\]]*)\]', f[2])]; seed = H(f[3]); K = H(f[5])
    return dict(head=m.group(1), kind=int(m.group(2)), cen=[cen[i:i + 2] for i in range(0, len(cen), 2)], rad=rad, Y=[[r[i:i + 2] for i in range(0, len(r), 2)] for r in Y], seed=[seed[i:i + 2] for i in range(0, len(seed), 2)], atoms=f[4], keys=[K[i:i + 4] for i in range(0, len(K), 4)], raw=m.group(3))
I1 = re.compile(r'Int\.(ofNat|negSucc) \(nat_lit (\d+)\)'); 
def ints(s): return [int(b) if a == 'ofNat' else -int(b) - 1 for a, b in I1.findall(s)]
def pins(line):
    """box of the tube out of its theorem: centre, half widths, frame"""
    m = re.search(r'pinsP \S+ \[(.*?)\] \[(.*?)\] (.*?)\)\) \S+ = true', line)
    if m: return ints(m.group(1)), [int(x) for x in re.findall(r'\(nat_lit (\d+)\)', m.group(2))], ints(m.group(3) + ')')
    m = re.search(r'\(pins \S+ \[(.*?)\] \[(.*?)\]\)', line)
    if m: return ints(m.group(1)), [int(x) for x in re.findall(r'\(nat_lit (\d+)\)', m.group(2))], None
    return None
