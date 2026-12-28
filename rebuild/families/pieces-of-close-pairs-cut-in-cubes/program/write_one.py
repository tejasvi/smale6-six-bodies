#!/usr/bin/env python3
"""write_one.py MODULE FILE : writes the Lean text of one module H17UV.<name> to FILE

data/index.tsv.xz: name, first 16 digits of the SHA-256 of the text, pack, first byte, length.  data/t/<pack>.xz: the stored texts, one after the other.
A stored text is the Lean text with marks in the places of numbers that are computed again, see fill.py.  Nothing is written if the checksum is not the published one."""
import hashlib
import lzma
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
DATA = os.path.join(os.path.dirname(HERE), 'data')


def stored(names):
    """the stored texts of some modules: name -> (first digits of the checksum, text)"""
    out = {}
    with lzma.open(os.path.join(DATA, 'index.tsv.xz'), 'rt') as f:
        for l in f:
            n, h, p, a, k = l.rstrip('\n').split('\t')
            if n in names:
                with lzma.open(os.path.join(DATA, 't', p + '.xz')) as g:
                    g.seek(int(a))
                    out[n] = h, g.read(int(k)).decode()
    return out


def main(module, path):
    pack, name = module.split('.', 1)
    got = stored({name}) if pack == 'H17UV' else {}
    if name not in got:
        raise SystemExit('no such module: ' + module)
    want, text = got[name]
    if '«' in text:
        import fill
        need = {x.rsplit('.', 1)[0].split('.', 1)[1] for x in re.findall(r'H17LP\.cubeKS? K5 \d+ (\S+) ', text) if '.' in x} - {name}
        text = fill.fill(text, '\n'.join(t for h, t in stored(need).values()) if need else '')
    b = text.encode()
    if hashlib.sha256(b).hexdigest()[:16] != want:
        raise SystemExit('%s: the text has not the published checksum; nothing is written' % module)
    os.makedirs(os.path.dirname(os.path.abspath(path)), exist_ok=True)
    with open('%s.%d' % (path, os.getpid()), 'wb') as f:
        f.write(b)
    os.replace('%s.%d' % (path, os.getpid()), path)


if __name__ == '__main__':
    if len(sys.argv) != 3:
        raise SystemExit(__doc__)
    main(*sys.argv[1:])
