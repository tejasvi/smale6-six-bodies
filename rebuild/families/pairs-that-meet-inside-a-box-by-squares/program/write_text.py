"""write_text.py DATA MODULE OUT: writes the Lean text of one module to OUT/<its path>.lean and compares its SHA-256 with the index."""
import hashlib
import itertools
import os
import sys

import lean_text
import tables as T

if __name__ == '__main__':
    data, module, out = sys.argv[1:4]
    found = [(b, h) for m, b, h in T.index(data) if m == module]
    if not found:
        raise SystemExit('no such module: ' + module)
    b, h = found[0]
    box = lean_text.Box(T.boxes(data)[b], next(itertools.islice(T.numbers(data), b, None)), T.shapes(data))
    t = box.text(module[len(box.full):]).encode()
    if hashlib.sha256(t).hexdigest() != h:
        raise SystemExit('another text came out for ' + module)
    p = os.path.join(out, module.replace('.', '/') + '.lean')
    os.makedirs(os.path.dirname(p), exist_ok=True)
    with open(p + '.%d' % os.getpid(), 'wb') as f:
        f.write(t)
    os.replace(p + '.%d' % os.getpid(), p)
