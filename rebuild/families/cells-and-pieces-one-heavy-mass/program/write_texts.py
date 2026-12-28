"""write_texts.py DATA MODULE OUT | write_texts.py DATA all OUT [LANES]: writes the Lean text of MODULE (or every text) from its template, its row of the table and, for a file with certified cells, the numbers of its cells.

DATA/texts/index.json gives for every package (the module name without its last part) the data file that holds it.
A data file <name>.xz holds blocks. One block = one template and the files that are written from it:
  line 1   T <number of files> <number of columns>
  line 2   the template as a JSON string. Places in it: \\u0001<spec>\\u0002, where <spec> is
             d<k>                    the value in column k of the table
             n<i>,<c>,<pre>,<suf>    pre + (part i of the module name, counted from the end, without its last c letters) + suf
             c<k>                    the same value as place k of this template (places are counted from 0)
  line 3   the module names, separated by blanks
  then one line for each column: the values, separated by TAB, each written as the inside of a JSON string.
A value is one word, one number or one whole list of numbers.
A mark ⟦field form number⟧ in a finished line stands for one long list of numbers of cell <number> of the file: cells.py computes the cell, cell_text.py prints the list."""
import sys, os, json, lzma, re
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); sys.set_int_max_str_digits(0) if hasattr(sys, 'set_int_max_str_digits') else None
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
class Texts:
    def __init__(s, data): s.data = data; s.C = s.S = None
    def finish(s, module, t):
        if '⟦' not in t: return t
        import cell_text
        if s.C is None: import cells; s.C = cells.Cells(s.data + '/cells'); s.S = json.load(open(s.data + '/cells/forms.json', encoding='utf-8'))
        return cell_text.expand(t, s.C.of(module), s.S)
def lane(a):
    """every CHUNK files in a row go to one lane"""
    data, files, out, k, lanes = a; T = Texts(data); n = i = 0; CHUNK = 32
    for f in files:
        for t, names, C in blocks(data + '/texts/' + f):
            parts = PLACE.split(t)
            for j, m in enumerate(names):
                i += 1
                if (i // CHUNK) % lanes == k: write(out, m, T.finish(m, fill(parts, m, [q[j] for q in C]))); n += 1
    return n
def main():
    data, module, out = sys.argv[1:4]; idx = json.load(open(data + '/texts/index.json'))
    if module != 'all':
        f = idx.get(package(module))
        if f:
            for t, names, C in blocks(data + '/texts/' + f, module):
                i = names.index(module); write(out, module, Texts(data).finish(module, fill(PLACE.split(t), module, [q[i] for q in C]))); return
        sys.exit('no such module: ' + module)
    L = int(sys.argv[4]) if len(sys.argv) > 4 else 1; files = sorted(set(idx.values()))
    if L == 1: n = lane((data, files, out, 0, 1))
    else:
        import multiprocessing as mp
        with mp.Pool(L) as P: n = sum(P.imap_unordered(lane, [(data, files, out, k, L) for k in range(L)], 1))
    print(n, 'files written')
if __name__ == '__main__': main()
