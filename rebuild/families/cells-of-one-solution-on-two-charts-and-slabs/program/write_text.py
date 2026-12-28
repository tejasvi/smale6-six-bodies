"""write_text.py DATA MODULE OUT: writes the Lean text of MODULE to OUT/<its path>.lean and compares its SHA-256 with the index."""
import hashlib
import os
import sys

import tables as T


def main(data, module, out):
    for l in T.lines(data + '/index.tsv.zst'):
        a = l.decode().split('\t')
        if a[0] == module:
            break
    else:
        raise SystemExit('no such module in the index: ' + module)
    t = T.texts(data, [(module, next(T.lines('%s/text_%s.zst' % (data, a[1]), int(a[2]))), next(T.lines('%s/cells_%s.zst' % (data, a[1]), int(a[2]))))])[0]
    if hashlib.sha256(t).hexdigest() != a[3]:
        raise SystemExit('the text of %s came out differently: see README.md' % module)
    p = os.path.join(out, module.replace('.', '/') + '.lean')
    os.makedirs(os.path.dirname(p), exist_ok=True)
    open(p, 'wb').write(t)


if __name__ == '__main__':
    main(*sys.argv[1:4])
