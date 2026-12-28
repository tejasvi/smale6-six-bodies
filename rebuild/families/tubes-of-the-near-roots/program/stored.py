"""stored.py FILE.lean.xz OUT MODULE: a text that lies in data/stored is written as it is, whole, by one step."""
import lzma, os, sys
p = os.path.join(sys.argv[2], *sys.argv[3].split('.')) + '.lean'; os.makedirs(os.path.dirname(p), exist_ok=True); q = p + '.%d' % os.getpid()
with lzma.open(sys.argv[1]) as f, open(q, 'wb') as o:
    for b in iter(lambda: f.read(1 << 20), b''): o.write(b)
os.replace(q, p)
