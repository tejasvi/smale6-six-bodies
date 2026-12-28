"""write_texts.py DATA MODULE OUT | write_texts.py DATA all OUT [FILE ..]: writes the Lean text of MODULE (or every text) from its template and its row of the table.

DATA/index.json gives for every package (the module name without its last part) the data file that holds it.
A data file <name>.xz holds blocks. One block = one template and the files that are written from it:
  line 1   T <number of files> <number of columns>
  line 2   the template as a JSON string. Places in it: \\u0001<spec>\\u0002, where <spec> is
             d<k>                    the value in column k of the table
             n<i>,<c>,<pre>,<suf>    pre + (part i of the module name, counted from the end, without its last c letters) + suf
             c<k>                    the same value as place k of this template (places are counted from 0)
  line 3   the module names, separated by blanks
  then one line for each column: the values, separated by TAB, each written as the inside of a JSON string.
A value is one word, one number or one whole list of numbers."""
import sys, os, json, lzma, re
PLACE = re.compile('\x01([^\x02]*)\x02')
def fill(parts, module, row):
    """parts: the template split at its places (text, spec, text, ..); row: the values of the columns"""
    p = module.split('.'); out = [parts[0]]; got = []
    for k in range(1, len(parts), 2):
        s = parts[k]
        if s[0] == 'd': v = row[int(s[1:])]
        elif s[0] == 'c': v = got[int(s[1:])]
        else: i, c, pre, suf = s[1:].split(',', 3); w = p[-int(i)]; v = pre + (w[:-int(c)] if int(c) else w) + suf
        got.append(v); out.append(v); out.append(parts[k + 1])
    return ''.join(out)
def blocks(path, only=None):
    """the blocks of one data file: template, module names, columns; only: a module, blocks without it are passed over unread"""
    with lzma.open(path, 'rt', encoding='utf-8', newline='\n') as f:
        while True:
            h = f.readline()
            if not h: return
            _, n, c = h.split(); t = f.readline(); names = f.readline().split(); raw = [f.readline() for _ in range(int(c))]
            assert len(names) == int(n), path
            if only and only not in names: continue
            cols = [[json.loads('"' + v + '"') if '\\' in v else v for v in q.rstrip('\n').split('\t')] for q in raw]
            assert all(len(q) == int(n) for q in cols), path; yield json.loads(t), names, cols
def package(module): return module.rpartition('.')[0]
def write(out, module, text):
    p = os.path.join(out, module.replace('.', '/') + '.lean'); os.makedirs(os.path.dirname(p), exist_ok=True); open(p, 'w', encoding='utf-8', newline='\n').write(text)
def main():
    data, module, out = sys.argv[1:4]; idx = json.load(open(data + '/index.json')); n = 0
    if module != 'all':
        f = idx.get(package(module))
        if f:
            for t, names, C in blocks(data + '/' + f, module):
                i = names.index(module); write(out, module, fill(PLACE.split(t), module, [q[i] for q in C])); return
        sys.exit('no such module: ' + module)
    for f in sorted(set(idx.values()) & (set(sys.argv[4:]) or set(idx.values()))):
        for t, names, C in blocks(data + '/' + f):
            parts = PLACE.split(t)
            for i, m in enumerate(names): write(out, m, fill(parts, m, [q[i] for q in C])); n += 1
    print(n, 'files written')
if __name__ == '__main__': main()
