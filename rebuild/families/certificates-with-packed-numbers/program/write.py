"""write.py MODULE OUT: the Lean text of one certificate file, OUT/<path>.lean.

data/<TABLE>.xz holds for every file of a package its text with a mark  @L <root>@  in the place of each long list of numbers, and for every
root the records of its certificates.  The lists are computed anew (packed.py, integer arithmetic) and put in."""
import json
import lzma
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import packed  # noqa: E402


def table(module):
    """every package has a table of its own, but the packages PCJCq49ax0001x, PCJCq49ax0002x, .. lie together in PCJCq49ax"""
    p = module.split('.')[0]
    return p[:9] if re.match('PC[HJ]Cq', p) else p


def text(D, module):
    t = D['texts'][module]
    for root in re.findall(r'(?m)^@L (\S+)@\]$', t):
        L = packed.lean(packed.numbers([D['records'][i] for i in D['roots'][root]]))
        t = t.replace('@L %s@]\n' % root, L + ']\n')
    return t


def main():
    module, out = sys.argv[1:3]
    path = os.path.join(HERE, '..', 'data', table(module) + '.xz')
    D = {'texts': {}}
    if os.path.exists(path):
        with lzma.open(path, 'rt', encoding='utf-8') as f:
            D = json.load(f)
    if module not in D['texts']:
        sys.exit('no such module in this folder: ' + module)
    t = text(D, module)
    p = os.path.join(out, *module.split('.')) + '.lean'
    os.makedirs(os.path.dirname(p), exist_ok=True)
    with open(p, 'w', encoding='utf-8', newline='\n') as f:
        f.write(t)


if __name__ == '__main__':
    main()
