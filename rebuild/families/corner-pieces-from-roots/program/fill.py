"""fill.py DATA_FOLDER MODULE OUT | fill.py DATA_FOLDER all OUT [LAYER ..]: writes the Lean text of MODULE (or every text) from its template and its row of the table.

A data file <layer>.xz holds blocks. One block = one template and the files that are written from it:
  line 1   T <number of files> <number of columns of the table>
  line 2   the template as a JSON string. Places in it: \\u0001<spec>\\u0002, where <spec> is
             d<k>                    the value in column k of the table
             n<i>,<c>,<pre>,<suf>    pre + (part i of the module name, counted from the end, without its last c letters) + suf
             c<k>                    the same value as place k of this template (places are counted from 0)
  line 3   the last parts of the module names, separated by blanks (all other parts are in the name of the block, line 4)
  line 4   the first parts of the module names, one for each file, or one for all
  then one line for each column, the values separated by blanks."""
import sys, os, json, lzma, re
PLACE = re.compile('\x01([^\x02]*)\x02')
def fill(parts, module, row):
    """parts: the template split at its places (text, spec, text, ..)"""
    p = module.split('.'); out = [parts[0]]; got = []
    for k in range(1, len(parts), 2):
        s = parts[k]
        if s[0] == 'd': v = row[int(s[1:])]
        elif s[0] == 'c': v = got[int(s[1:])]
        else: i, c, pre, suf = s[1:].split(',', 3); w = p[-int(i)]; v = pre + (w[:-int(c)] if int(c) else w) + suf
        got.append(v); out.append(v); out.append(parts[k + 1])
    return ''.join(out)
def blocks(path):
    with lzma.open(path, 'rt', encoding='utf-8', newline='\n') as f:
        while True:
            h = f.readline()
            if not h: return
            _, n, c = h.split(); t = json.loads(f.readline()); last = f.readline().split(); first = f.readline().split(); first = first * len(last) if len(first) == 1 else first
            cols = [f.readline().split(' ') for _ in range(int(c))]
            for q in cols: q[-1] = q[-1].rstrip('\n')
            assert len(last) == int(n) == len(first) and all(len(q) == int(n) for q in cols), path; yield t, last, first, cols
def layer(module): return '.'.join(module.split('.')[:2])
def write(out, module, text):
    p = os.path.join(out, module.replace('.', '/') + '.lean'); os.makedirs(os.path.dirname(p), exist_ok=True); open(p, 'w', encoding='utf-8', newline='\n').write(text)
def text(data, module):
    """the text of one module"""
    f = json.load(open(data + '/index.json')).get(layer(module)); last = module.split('.')[-1]; first = module[:-len(last) - 1]
    if f:
        for t, L, H, C in blocks(data + '/' + f):
            for i, l in enumerate(L):
                if l == last and H[i] == first: return fill(PLACE.split(t), module, [q[i] for q in C])
    sys.exit('no such module: ' + module)
def main():
    data, module, out = sys.argv[1:4]; idx = json.load(open(data + '/index.json')); n = 0
    if module != 'all':
        f = idx.get(layer(module)); last = module.split('.')[-1]; first = module[:-len(last) - 1]
        if f:
            for t, L, H, C in blocks(data + '/' + f):
                for i, l in enumerate(L):
                    if l == last and H[i] == first: write(out, module, fill(PLACE.split(t), module, [q[i] for q in C])); return
        sys.exit('no such module: ' + module)
    want = set(sys.argv[4:])
    for f in sorted(set(v for k, v in idx.items() if not want or k in want)):
        for t, L, H, C in blocks(data + '/' + f):
            parts = PLACE.split(t)
            for i, l in enumerate(L): write(out, H[i] + '.' + l, fill(parts, H[i] + '.' + l, [q[i] for q in C])); n += 1
    print(n, 'files written')
if __name__ == '__main__': main()
