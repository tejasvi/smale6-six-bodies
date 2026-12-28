"""make_texts.py: the Lean texts of the slab modules  MPC1.Gen.Prod*  out of the tables in data/.

  make_texts.py MODULE OUT            one text, at OUT/<path of the module>.lean
  make_texts.py list FILE OUT LANES   the modules named in FILE, one a line
  make_texts.py all OUT LANES         every module of the table

A module is one or more sections; every section is a tube cell, a box in it and a slab, one row of data/sections.tsv.zst:
  module TAB section TAB tube TAB slab TAB exact slab TAB box TAB tree TAB labels TAB marks
  section      the end of its name (empty: the module is the section)
  tube         the theorem that encloses the zeros of the cell; its numbers stand in data/tubes.jsonl.zst, the strip it belongs to in data/strips.jsonl.zst
  slab         s from .. to .., as the head of the text prints it
  exact slab   middle and half width in units of 2^-80, or - when they are the rounded values of the slab
  box          middle and half width in both directions of the cell, in units of 2^-80
  tree         how the box is cut, read from the front: 0 or 1 = halve this direction, first half, second half; x = a piece that stays
  labels       the sign cases that the section excludes, bit c of a hexadecimal number for case c
  marks        N partner side, O older form of the second test, A / B proofs packed over all pieces / one by one, L statement for the listed cases only,
               Z the piece near zeta = 1, F the piece away from it, S slow pieces halved up to three times, R two kinds of theorems by the faster check, Dn depth
The order of the sections is the order in the module. An empty first field means: the module of the row above.
"""
import json
import os
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__)) + '/'
DATA = HERE + '../data/'
SC = 2 ** 80
CODE = None
TUBES, STRIPS, ROWS, ORDER = {}, {}, {}, []


def lines(name):
    p = subprocess.Popen(['zstd', '-dcq', DATA + name], stdout=subprocess.PIPE)
    for x in p.stdout:
        yield x.decode().rstrip('\n')
    if p.wait():
        sys.exit('cannot read ' + name)


def load(want=None):
    """the rows (of the wanted modules, or all) with their tubes and strips"""
    global CODE
    CODE = compile(open(HERE + 'slab_writer.py').read(), 'slab_writer.py', 'exec')
    m = ''
    for x in lines('sections.tsv.zst'):
        c = x.split('\t')
        if c[0]:
            m = c[0]
        if want is not None and m not in want:
            continue
        if m not in ROWS:
            ROWS[m] = []
            ORDER.append(m)
        ROWS[m].append(c[1:])
    need = set(c[1] for r in ROWS.values() for c in r)
    for x in lines('tubes.jsonl.zst'):
        t = x.split('"theorem": "', 1)[1].split('"', 1)[0]
        if t in need:
            TUBES[t] = x
    need = set(strip_of(x) for x in TUBES.values())
    for x in lines('strips.jsonl.zst'):
        k, v = x.split('\t', 1)
        if k in need:
            STRIPS[k] = v


def strip_of(tube):
    return tube.split('"cert": "(', 1)[1].split(')', 1)[0]


def tree_of(code):
    it = iter(code)

    def read():
        x = next(it)
        return None if x == 'x' else [int(x), read(), read()]
    return read()


def write_section(name, row, out):
    """one section: slab_writer.py in a process of its own, then the faster form of two kinds of proofs"""
    sec, tube, slab, exact, box, tree, labels, marks = row
    raw = TUBES[tube]
    strip = strip_of(raw)
    t = json.loads(raw)
    lo, hi = slab.split(' ')
    if exact == '-':
        exact = exact_slab(lo, hi)
    depth = marks.split('D')[1] if 'D' in marks else '12'
    argv = ['slab_writer.py', raw, str(t['line']), str(t['sub'][0]), str(t['sub'][1]), STRIPS[strip], 'R5hfV1', 'RCF3.CLConsT.atqR5hfV1', lo, hi, '1', '10', depth, out, name + sec, '1024',
            '--split', '--compact', '--labels=' + ','.join(str(c) for c in range(48) if int(labels, 16) >> c & 1), '--sbox=' + box.replace(' ', ','), '--scsr=' + exact.replace(' ', ','), '--t1json=' + out + '.tree']
    argv += [o for k, o in (('N', '--partner'), ('O', '--older-tail'), ('A', '--packall'), ('B', '--packmid'), ('L', '--labe1'), ('Z', '--tz'), ('F', '--far'), ('S', '--fastsplit=3')) if k in marks]
    if '_trim200_v2_' in strip:
        argv.append('--trimmed')
    json.dump(tree_of(tree), open(out + '.tree', 'w'))
    sys.stdout.flush()
    sys.stderr.flush()
    pid = os.fork()
    if pid == 0:
        code = 1
        try:
            null = os.open(os.devnull, os.O_WRONLY)
            os.dup2(null, 1)
            sys.argv = argv
            exec(CODE, {'__name__': '__main__', '__file__': HERE + 'slab_writer.py'})
            code = 0
        except SystemExit as e:
            code = 0 if not e.code else 2
            if isinstance(e.code, str):
                os.write(2, (e.code + '\n').encode())
        except BaseException as e:
            os.write(2, ('%s%s: %r\n' % (name, sec, e)).encode())
        os._exit(code)
    if os.waitpid(pid, 0)[1] or not os.path.exists(out):
        raise RuntimeError('no text for ' + name + sec)
    text = open(out, encoding='utf-8').read()
    os.unlink(out)
    os.unlink(out + '.tree')
    return fast_proofs(text) if 'R' in marks else text


def exact_slab(lo, hi):
    import math
    a, b = float(lo), float(hi)
    return '%d %d' % (int(round((a + b) / 2 * SC)), int(math.ceil((b - a) / 2 * SC)) + 1)


def fast_proofs(text):
    """the theorems om_i_j and pA_i_j are proved by a faster evaluation of the same check; no statement changes"""
    out, wait, done = [], None, 0
    rule = {'om': '  exact FastEval1.S2F3.stage2P_of_fast (by decide +kernel)', 'pA': '  exact FastEval1.S2F3.stage2A_of_fast (by decide +kernel)'}
    L = text.split('\n')
    last = max(i for i, x in enumerate(L) if x.startswith('import '))
    for i, x in enumerate(L):
        if wait and x == '  decide +kernel':
            x, wait, done = rule[wait], None, done + 1
        elif x.startswith('theorem om_') and 'stage2P 3 ' in x:
            wait = 'om'
        elif x.startswith('theorem pA_') and 'stage2A ' in x:
            wait = 'pA'
        out.append(x)
        if i == last:
            out.append('import FastEval1.S2X3Eq')
    return '\n'.join(out) if done else text


def join_sections(texts):
    """one module: the imports of all sections, each once, the options once, then the sections"""
    imports, options, bodies = [], [], []
    for t in texts:
        L = t.split('\n')
        i = 0
        while L[i].startswith('import ') or not L[i].strip():
            if L[i] and L[i] not in imports:
                imports.append(L[i])
            i += 1
        while L[i].startswith('set_option ') or not L[i].strip():
            if L[i] and L[i] not in options:
                options.append(L[i])
            i += 1
        bodies.append('\n'.join(L[i:]).rstrip('\n'))
    return '\n'.join(imports) + '\n\n' + '\n'.join(options) + '\n\n' + '\n\n'.join(bodies) + '\n'


def write_module(name, out):
    path = os.path.join(out, name.replace('.', '/') + '.lean')
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with tempfile.TemporaryDirectory(dir=out) as d:
        text = join_sections([write_section(name, r, d + '/s') for r in ROWS[name]])
    with open(path + '.part', 'w', encoding='utf-8') as f:
        f.write(text)
    os.replace(path + '.part', path)


def try_module(name, out):
    try:
        write_module(name, out)
        return ''
    except Exception as e:
        return 'NO TEXT %s: %s' % (name, e)


def main():
    a = sys.argv[1:]
    if len(a) == 2:
        load({a[0]})
        if a[0] not in ROWS:
            sys.exit('not in the table: ' + a[0])
        os.makedirs(a[1], exist_ok=True)
        write_module(a[0], a[1])
        return
    if a and a[0] == 'list' and len(a) == 4:
        load(set(x.strip() for x in open(a[1]) if x.strip()))
        out, lanes = a[2], int(a[3])
    elif a and a[0] == 'all' and len(a) == 3:
        load()
        out, lanes = a[1], int(a[2])
    else:
        sys.exit(__doc__)
    import functools
    import multiprocessing
    os.makedirs(out, exist_ok=True)
    with multiprocessing.get_context('fork').Pool(lanes) as p:
        bad = [x for x in p.imap_unordered(functools.partial(try_module, out=out), ORDER) if x]
    print('written', len(ORDER) - len(bad), 'texts')
    if bad:
        sys.exit('\n'.join(bad))


if __name__ == '__main__':
    main()
