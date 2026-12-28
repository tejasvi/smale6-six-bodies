# tables.py: reads the index and one block of a table.
# data/index.tsv.zst has one line a text: module, table, first byte and length of its block in the table, first byte and length of the text in the opened block, SHA-256 of the full text.
import os, subprocess
DATA = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'data')


def unzstd(b):
    try:
        from compression import zstd  # Python 3.14 and later
        return zstd.decompress(b)
    except ImportError:
        return subprocess.run(['zstd', '-dcq', '--long=27'], input=b, stdout=subprocess.PIPE, check=True).stdout


def index():
    for l in unzstd(open(os.path.join(DATA, 'index.tsv.zst'), 'rb').read()).decode().splitlines():
        m, t, a, n, s, k, h = l.split('\t')
        yield m, t, int(a), int(n), int(s), int(k), h


def block(t, a, n):
    with open(os.path.join(DATA, t), 'rb') as f:
        f.seek(a); return unzstd(f.read(n))
