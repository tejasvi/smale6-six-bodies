"""make_file.py MODULE OUT

Writes the Lean text of MODULE (a tree of tiles, one file of its tiles, or a file that holds several trees one behind the other) to
OUT/<path>.lean. Reads data/<family>.tsv.zst, data/several.tsv.zst and data/forms.json beside this folder. Needs only Python 3 (3.13 or
later is much faster than older ones); the tables are unpacked by Python itself (3.14) or by the program zstd. The numbers are computed
by sheets.py. Ends with code 3 if the text is not the published one (it compares the first 16 digits of the SHA-256).
"""
import hashlib
import json
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, '..', 'data')
sys.path.insert(0, HERE)
sys.dont_write_bytecode = True
import sheets  # noqa: E402


def lines_of(path):
    """the lines of a packed table"""
    try:
        from compression import zstd
    except ImportError:
        p = subprocess.Popen(['zstd', '-dcq', path], stdout=subprocess.PIPE, text=True)
        yield from p.stdout
    else:
        with zstd.open(path, 'rt') as f: yield from f


def several_trees(module, lines, forms):
    """the text of a file that holds the trees of these lines one behind the other: a common head, then for each tree its files of tiles
    and its cuts, each from its line `namespace` on under a line that names it"""
    box = module.rsplit('.', 1)[1]
    labels = ','.join(line.split('\t', 1)[0][len(module) + 1:] for line in lines)
    out = [forms['several trees in one file']['head'].replace('@M@', module).replace('@BOX@', box).replace('@LABELS@', labels)]
    for line in lines:
        tree = sheets.Tree(line, forms)
        for last in [f for f in tree.files() if f != 'Tree'] + ['Tree']:
            text = tree.text(last)
            out.append('/-! part %s.%s -/\n%s\n' % (tree.name, last, text[text.index('\nnamespace ') + 1:]))
    return ''.join(out)


def main():
    module, out = sys.argv[1:3]
    name, last = module.rsplit('.', 1)
    with open(os.path.join(DATA, 'forms.json'), encoding='utf8') as f: forms = json.load(f)
    table = os.path.join(DATA, name.split('.')[0] + '.tsv.zst')
    several = [line.rstrip('\n').split('\t') for line in lines_of(os.path.join(DATA, 'several.tsv.zst')) if line[0] != '#']
    row = next((r for r in several if r[0] == module), None)
    inside = next((r[0] for r in several if name in (r[0] + 'k' + k for k in r[1].split(','))), None)
    if row:
        trees = [module + 'k' + k for k in row[1].split(',')]
        found = {line.split('\t', 1)[0]: line for line in lines_of(table) if line.startswith(module + 'k')}
        text, want = several_trees(module, [found[t] for t in trees], forms).encode('utf8'), row[2]
    elif inside: raise SystemExit('%s is not a file of its own, it stands in the file %s' % (module, inside))
    else:
        line = next((l for l in lines_of(table) if l.startswith(name + '\t')), None) if os.path.exists(table) else None
        if line is None or not re.fullmatch(r'Tree|Chart|S\d\d\d+', last): raise SystemExit('no such module: ' + module)
        tree = sheets.Tree(line, forms)
        if last not in tree.files(): raise SystemExit('no such module: ' + module)
        text, want = tree.text(last).encode('utf8'), tree.sum_of(last)
    path = os.path.join(out, *module.split('.')) + '.lean'
    os.makedirs(os.path.dirname(path), exist_ok=True)
    part = '%s.%d.part' % (path, os.getpid())   # finished files only, also when several calls write side by side
    with open(part, 'wb') as o: o.write(text)
    os.replace(part, path)
    if hashlib.sha256(text).hexdigest()[:16] != want:
        print(module + ': other digits than the published text', file=sys.stderr)
        sys.exit(3)


if __name__ == '__main__':
    main()
