"""write_text.py DATA MODULE OUT: writes the Lean text of one module to OUT/<its path>.lean and compares its SHA-256 with the index."""
import hashlib
import itertools
import os
import sys

import tables as T

if __name__ == '__main__':
    data, module, out = sys.argv[1:4]
    found = [r for r in T.index(data) if r[0] == module]
    if not found:
        raise SystemExit('no such module: ' + module)
    _, table, n, h = found[0]
    if n == '-':
        t = T.whole(data, module)
    else:
        T.N.trial_or_stop()
        t = T.Texts(data).bundle(next(itertools.islice(T.lines(data, table), int(n), None)))
    t = t.encode()
    if hashlib.sha256(t).hexdigest() != h:
        raise SystemExit('another text came out for ' + module)
    p = os.path.join(out, module.replace('.', '/') + '.lean')
    os.makedirs(os.path.dirname(p), exist_ok=True)
    with open(p + '.%d' % os.getpid(), 'wb') as f:
        f.write(t)
    os.replace(p + '.%d' % os.getpid(), p)
