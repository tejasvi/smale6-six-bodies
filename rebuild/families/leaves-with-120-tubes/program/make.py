"""make.py MODULE OUT          writes the Lean text of MODULE to OUT/<its path>.lean
make.py all OUT LANES        writes all texts
make.py check SUMS LANES     writes nothing: every text is made and its SHA-256 held against the table SUMS (module TAB SHA-256)
make.py names                prints the names of all texts

A leaf is a set of files with one stem.  The file <stem>RecV1 holds the numbers: it comes out of its block in data/records-*.zip.  All other files
of the leaf depend only on names and on the number of tubes: one of the four writers prints them from a record without numbers.
The short texts (closing files of a leaf, tables, joins) stand as they are in data/short_texts.xz."""
import hashlib
import lzma
import multiprocessing
import os
import re
import sys
import zipfile

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(os.path.dirname(HERE), 'data')
sys.path.insert(0, HERE)
import leaf_texts_band
import leaf_texts_crossing_a
import leaf_texts_crossing_b
import leaf_texts_regular
import long_numbers

LAYOUT = 'LAY_n3d8s184'
FILE = re.compile(r'(SPSP[23]\.(?:B[MQT]+m\w+?R[12]b?|D3PTM[AV][A-Z][a-z]\d+R1))(Rec|Ch\d+|Sep\d+|X\d+|J|)V1')


def read_index():
    """stem -> (writer, record name, far root, table, partner, kinds, data file)"""
    out = {}
    with lzma.open(os.path.join(DATA, 'index.tsv.xz'), 'rt') as f:
        for line in f:
            if not line.startswith('#'):
                a = line.rstrip('\n').split('\t')
                out[a[0]] = a[1:8]
    return out


def read_short():
    out = {}
    with lzma.open(os.path.join(DATA, 'short_texts.xz'), 'rb') as f:
        while head := f.readline():
            name, size = head.decode().split()
            out[name] = f.read(int(size)).decode()
    return out


def empty_record(kinds, root):
    """a record with the right kinds of tubes and without numbers"""
    ks = [int(k) for part in kinds.split() for n, k in [part.split('x')] for _ in range(int(n))]
    tube = lambda k: dict(kind=k, cen=[], rad=[], Y=[], seed=[], atoms=[], keys=[])
    n = len(ks)
    pairs = [[i, j, 0] for i in range(n) for j in range(i + 1, n)]
    return dict(box=dict(cs=[1, 1, 1], hs=[1, 1, 1]), roots={root: dict(utube=tube(10), tubes=[dict(rec=tube(k)) for k in ks], pairs=pairs, quads=[])})


def leaf(stem, row):
    """all files of a leaf but its record: file name -> text"""
    writer, record, root, table, partner, kinds = row[:6]
    prefix, name = stem.split('.')
    out = {}

    def write(path, text):
        out[prefix + '.' + path[:-5]] = text
    if writer == 'band':
        t = 'SPSP3.D3PTMBL.' + table
        kind = 'band4' if 'T19' in table else 'band'            # 20 kinds of tubes, or five
        leaf_texts_band.texts([record, root, name, kind, t + '.tab_n3d8', 'SPSP3.' + table, t + '.KT', LAYOUT, 'PTMCore1.LayV1', '10', '0', '-', '600'],
                              {}, empty_record(kinds, root), write)
    elif writer == 'regular':
        t = 'SPSP1.D3PTML.D3PTMTabA%sV1' % table
        leaf_texts_regular.texts([record, root, name, 'an', t + '.tab_n3d8', 'SPSP1.D3PTMTabA%sV1' % table, t + '.KT', LAYOUT, 'PTMCore1.LayV1', '10', '1', '-', '600'],
                                 dict(EMIT_PFX='SPSP2', EMIT_KINDS='0,1,2', SEPC='1', SEPG='1800'), empty_record(kinds, root), write)
    else:
        chart, edition = table.split('/')
        t = 'SPSP2.D3PTMVL.D3PTMTabVX3' + chart + edition
        made = leaf_texts_crossing_a if writer == 'crossing_a' else leaf_texts_crossing_b
        made.texts([record, root, name, 'SPSP2.' + partner, 'SPSP2.D3PTMT.' + partner, 'SPSP1.D3PTML.D3PTMTabA%sV1.tab_n3d8' % chart, t + '.tab_n3d8',
                    'SPSP2.D3PTMTabVX3' + chart + edition, t + '.KT', LAYOUT, '2', '2'], {}, empty_record(kinds, root), write)
    del out[stem + 'RecV1']
    return out


def record(stem, row):
    path = os.path.join(DATA, row[6])
    if not os.path.exists(path):
        sys.exit('the numbers of this leaf stand in data/%s; that file is not here, DATA.tsv has its size and sum' % row[6])
    with zipfile.ZipFile(path) as z:
        return long_numbers.unpack(z.read(stem + 'RecV1'))


def store(out, name, text):
    path = os.path.join(out, name.replace('.', '/') + '.lean')
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, 'w', encoding='utf-8') as f:
        f.write(text)


def one_leaf(job):
    stem, row, out = job
    done = []
    for name, text in [(stem + 'RecV1', record(stem, row))] + sorted(leaf(stem, row).items()):
        if out is None:
            done.append((name, hashlib.sha256(text.encode()).hexdigest()))
        else:
            store(out, name, text)
            done.append((name, ''))
    return done


def told(job):
    """one_leaf(job) for the pool: (its answer, None), or ([], the sentence with which it gave up).  A process of a pool that ends by itself never answers, and the call would wait for it for ever"""
    try:
        return one_leaf(job), None
    except SystemExit as e:
        return [], str(e)


def main():
    if len(sys.argv) < 2:
        sys.exit(__doc__)
    what = sys.argv[1]
    index, short = read_index(), read_short()
    if what == 'names':
        for stem, row in index.items():
            print(stem + 'RecV1', *leaf(stem, row), sep='\n')
        print(*short, sep='\n')
        return
    if what in ('all', 'check'):
        out = sys.argv[2] if what == 'all' else None
        want = dict(line.rstrip('\n').split('\t')[:2] for line in open(sys.argv[2])) if what == 'check' else {}
        right, wrong, made, said = 0, [], set(), set()
        with multiprocessing.Pool(int(sys.argv[3]) if len(sys.argv) > 3 else 1) as pool:
            for done, sentence in pool.imap_unordered(told, [(s, r, out) for s, r in index.items()], chunksize=1):
                if sentence:
                    said.add(sentence)
                for name, digest in done:
                    made.add(name)
                    if what == 'check' and want.get(name) != digest:
                        wrong.append(name)
                    else:
                        right += 1
        for name, text in short.items():
            made.add(name)
            if out is not None:
                store(out, name, text)
                right += 1
            elif want.get(name) != hashlib.sha256(text.encode()).hexdigest():
                wrong.append(name)
            else:
                right += 1
        missing = [n for n in want if n not in made]
        print('texts right %d, wrong %d, names of the table without a text %d' % (right, len(wrong), len(missing)))
        print(*(['wrong: ' + n for n in wrong[:20]] + ['no text: ' + n for n in missing[:20]]), sep='\n')
        if said:
            sys.exit('\n'.join(sorted(said)[:3] + (['and %d more such sentences' % (len(said) - 3)] if len(said) > 3 else [])))
        sys.exit(1 if wrong else 0)
    if what in short:
        store(sys.argv[2], what, short[what])
        return
    m = FILE.fullmatch(what)
    if not m or m.group(1) not in index:
        sys.exit('no such module here: ' + what)
    row = index[m.group(1)]
    store(sys.argv[2], what, record(m.group(1), row) if m.group(2) == 'Rec' else leaf(m.group(1), row)[what])


if __name__ == '__main__':
    main()
