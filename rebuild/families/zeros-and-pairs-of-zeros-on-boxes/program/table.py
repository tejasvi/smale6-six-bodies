"""The tables: data/trees.tsv has one line a tree, data/tables_<n>.zst one packed block a tree (each block can be unpacked by itself)."""
import os, subprocess
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def unpack(b):
    try: from compression import zstd
    except ImportError: return subprocess.run(['zstd', '-dcq'], input=b, stdout=subprocess.PIPE, check=True).stdout
    return zstd.decompress(b)


def trees(path=None):
    """tree -> (file, first byte, bytes, letters of the zeros, form of the zeros, letters of the pairs, form of the pairs)"""
    T = {}
    for l in open(path or HERE + '/data/trees.tsv'):
        if l[0] != '#': r = l.rstrip('\n').split('\t'); T[r[0]] = (r[1], int(r[2]), int(r[3])) + tuple(r[4:])
    return T


def read(line, folder=None):
    """chart (nine powers, three numbers), files of zeros {(zero, k): (vanishing unknowns, [(node, box, start values, letters)])}, pairs {node: (names, component, box, start values, letters)}
    The letters are those of the tree, but behind a line 'with <letters>' (until the next one)."""
    with open((folder or HERE + '/data') + '/' + line[0], 'rb') as f: f.seek(line[1]); s = unpack(f.read(line[2])).decode()
    zeros, pairs, chart, q, other = {}, {}, None, None, None
    for l in s.split('\n'):
        w = l.split(' ')
        if w[0] == 'chart': chart = ([int(t) for t in w[1:10]], [int(t) for t in w[10:13]])
        elif w[0] == 'with': other = w[1]
        elif w[0] == 'zero': q = []; zeros[w[1], int(w[2])] = (int(w[3]), q)
        elif w[0] == 'pair': pairs[int(w[1])] = (w[2], int(w[3]), [int(t) for t in w[4:10]], [float(t) for t in w[10:]], other or line[5])
        elif l: q.append((int(w[0]), [int(t) for t in w[1:7]], [float(t) for t in w[7:]], other or line[3]))
    return chart, zeros, pairs
