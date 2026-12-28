#!/usr/bin/env python3
"""make.py MODULE OUT           writes the Lean text of one module of this folder to OUT/<path>.lean
make.py --part NAME OUT       writes all parts of one cell or excluded quarter: NAME is the module without its last part _S1, _S2, _Z, _S2X or _XL
make.py --list                all modules of the folder, one name a line

Plain Python is enough, and every machine gives the same digits."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); sys.dont_write_bytecode = True
if hasattr(sys, 'set_int_max_str_digits'): sys.set_int_max_str_digits(0)
from slab import Slab


def write(out, module, lines):
    p = os.path.join(out, *module.split('.')) + '.lean'; os.makedirs(os.path.dirname(p), exist_ok=True); q = '%s.%d' % (p, os.getpid())
    with open(q, 'w', encoding='utf-8', newline='') as f: f.write('\n'.join(lines) + '\n')
    os.replace(q, p)


def main():
    a = sys.argv[1:]
    if a == ['--list']:
        for n, parts in Slab().names():
            for e in parts: print(n + e)
        return
    whole = a[:1] == ['--part']
    if len(a) != 2 + whole: sys.exit(__doc__)
    name, out = a[-2:]
    try: t = Slab().write(name)
    except (KeyError, AttributeError): sys.exit('%s is not a module of this folder' % name)
    if not whole and list(t) != [name]: sys.exit('%s is not a module of this folder' % name)
    for n, l in t.items(): write(out, n, l)


if __name__ == '__main__': main()
