"""chart.py: reads the six equations of a chart out of its Lean file (definitions of type CE, `noncomputable def F : Nat → CE`).

An equation is a tree of tuples ('cst', re, im) (scale 2^80), ('var', i), ('add' | 'sub' | 'mul', a, b), ('neg' | 'conj', a).
Equal subtrees are one object, so that every subtree is worked out once.
"""
import os
import re
import subprocess

TOK = re.compile(r'\(|\)|\.[a-z]+|-?\d+|[A-Za-z_][A-Za-z0-9_\'.]*')
ARITY = {'add': 2, 'sub': 2, 'mul': 2, 'neg': 1, 'conj': 1}


def share(e, table):
    return table.setdefault(e, e)


def parse(text, defs, table):
    """one expression; an iterative reader, the trees are deep"""
    st = []                                            # stack of [head, arguments]
    done = None
    for t in TOK.findall('(' + text + ')'):
        if t == '(':
            st.append([None, []])
            continue
        if t == ')':
            h, a = st.pop()
            if h is None:
                x = a[0]
            elif h == 'cst':
                x = share(('cst', a[0], a[1]), table)
            elif h == 'var':
                x = share(('var', a[0]), table)
            else:
                assert len(a) == ARITY[h], (h, len(a))
                x = share((h, *a), table)
        elif t[0] == '.':
            st[-1][0] = t[1:]
            continue
        elif t[0] == '-' or t[0].isdigit():
            x = int(t)
        else:
            x = defs[t]
        if st:
            st[-1][1].append(x)
        else:
            assert done is None
            done = x
    assert done is not None and not st
    return done


def read_chart(path):
    """rows F 0 .. F 5"""
    if os.path.exists(path):
        t = open(path, encoding='utf-8').read()
    else:
        t = subprocess.run(['zstd', '-dcq', path + '.zst'], stdout=subprocess.PIPE, check=True).stdout.decode()
    t = re.sub(r'/-.*?-/', '', t, flags=re.S)
    defs, table = {}, {}
    parts = re.split(r'\n(?=(?:noncomputable )?def )', t)
    rows = None
    for p in parts[1:]:
        m = re.match(r'(?:noncomputable )?def ([A-Za-z0-9_\']+) : (Nat → )?CE\b', p)
        if not m:
            continue
        if m.group(2):
            if m.group(1) == 'F':
                rows = [x.split('=>')[1].strip() for x in p.split('\n') if x.strip().startswith('|')]
        else:
            body = p[p.index(':=') + 2:]
            body = re.split(r'\n\s*\n|\nend |\ntheorem |\n@\[', body)[0]
            defs[m.group(1)] = parse(body, defs, table)
    return [defs[r] if r in defs else parse(r, defs, table) for r in rows]
