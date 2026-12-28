"""make.py FOLDER MODULE OUT [only]: finds the box of a module in data/index.tsv, makes its records again and writes the Lean files. A file that stands in OUT already is not made again."""
import os, re, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))


def main():
    home, module, out = sys.argv[1:4]; only = sys.argv[4:] == ['only']; q = re.fullmatch(r'(NSF1[LM]|QMM1[LM])\.(.+?)(Base|Rec|Ch\d+|Sep\d+)?V1', module)
    if not q: sys.exit('not a module of this folder: ' + module)
    path = lambda m: os.path.join(out, *m.split('.')) + '.lean'
    if os.path.exists(path(module)): return
    one = os.path.join(home, 'data', module + '.lean')      # a file of its own that no table holds
    if os.path.exists(one):
        os.makedirs(os.path.dirname(path(module)), exist_ok=True); open(path(module), 'w', encoding='utf-8', newline='\n').write(open(one, encoding='utf-8').read()); return
    row = None
    with open(os.path.join(home, 'data', 'index.tsv')) as f:
        for l in f:
            r = l.rstrip('\n').split('\t')
            if r[0] == q.group(1) and r[1] == q.group(2): row = r; break
    if row is None: sys.exit('no box of this name: ' + module)
    import boxes, texts
    with open(os.path.join(home, 'data', row[2]), 'rb') as f: f.seek(int(row[3])); b = f.read(int(row[4]))
    head, streams = boxes.unpack(b); box = boxes.restore(boxes.charts(home)[head['chart']], head, streams); done = False
    for name, text in (texts.form_m if row[0][-1] == 'M' else texts.form_l)(box):
        name = '%s.%s' % (row[0], name); p = path(name); done |= name == module
        if (only and name != module) or os.path.exists(p): continue
        os.makedirs(os.path.dirname(p), exist_ok=True)
        with open(p + '.part', 'w', encoding='utf-8', newline='\n') as f: f.write(text)
        os.replace(p + '.part', p)
    if not done: sys.exit('the box has no file ' + module)


main()
