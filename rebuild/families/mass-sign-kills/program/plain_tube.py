# plain_tube_v1.py TUBE.lean OUT.lean ROOT.. : the text of a tube file with all its number lists written in place, in decimal digits, as the first edition of these files had them.
# A later edition writes large numbers as  nat_lit 0x..  or keeps the lists in a module of its own (  := C7L.<tube>.ts6  ); that module is looked for below ROOT.
import os, re, sys
sys.set_int_max_str_digits(0)
LIST = r'^(?:noncomputable )?def (\w+) : [^\n]*?:= (.*?)(?=\n\n|\n(?:noncomputable )?def |\ntheorem |\nend )'
def dec(s): return re.sub(r'(?:nat_lit )?0x([0-9a-fA-F]+)|nat_lit (\d+)', lambda m: str(int(m.group(1), 16)) if m.group(1) else m.group(2), s)
def with_chart(t):
    """The search reads the name of the chart in the comment before each tube. If the comment does not name it, it is taken from the line  open <package>.<chart>  of the tube."""
    out, end = [], 0
    for m in re.finditer(r'^namespace (\S+)\n(.*?)^end \1$', t, re.M | re.S):
        c = re.search(r'^open [A-Za-z]\w*\.(Ch\w+)$', m.group(2), re.M)
        if '\ndef wd ' in m.group(2) and c and 'on chart PK2.' not in t[max(end, m.start() - 600):m.start()]:
            out += [t[end:m.start()], '-- on chart PK2.%s\n' % c.group(1)]
            end = m.start()
    return ''.join(out) + t[end:]
def plain(t, find):
    D = {}; seen = set(); t = with_chart(t)
    def load(mod):
        if mod in seen: return
        seen.add(mod); x = find(mod)
        if x is None: return
        for m in re.finditer(r'^namespace (\S+)\n(.*?)^end \1$', x, re.M | re.S):
            for y in re.finditer(LIST, m.group(2), re.M | re.S): D[m.group(1) + '.' + y.group(1)] = y.group(2)
    own = set(re.findall(r'^namespace (\S+)$', t, re.M)); need = {a for a in re.findall(r':= ([A-Za-z]\w*(?:\.\w+)+)\.(?:ts6|tsY|radN|pcs|parSt|cenSt)$', t, re.M) if a not in own}
    if need:
        for mod in re.findall(r'^import (\S+)$', t, re.M):
            if mod.split('.')[0] in {a.split('.')[0] for a in need}: load(mod)
    t = re.sub(r':= ([A-Za-z]\w*(?:\.\w+)+)$', lambda m: ':= ' + D[m.group(1)] if m.group(1) in D else m.group(0), t, flags=re.M)
    left = [a for a in re.findall(r':= ([A-Za-z]\w*(?:\.\w+)+)\.(?:ts6|radN|pcs|cenSt)$', t, re.M)]
    return re.sub(r'^((?:noncomputable )?def (?:ts6|tsY|radN|rinN|pcs|parSt|lamSt|cenSt) : [^\n]*?:= )(.*?)(?=\n\n|\n(?:noncomputable )?def |\ntheorem )', lambda m: m.group(1) + dec(m.group(2)), t, flags=re.M | re.S), left
def finder(roots):
    def f(mod):
        for r in roots:
            p = os.path.join(r, mod.replace('.', '/') + '.lean')
            if os.path.exists(p): return open(p, encoding='utf-8').read()
    return f
if __name__ == '__main__':
    x, left = plain(open(sys.argv[1], encoding='utf-8').read(), finder(sys.argv[3:])); os.makedirs(os.path.dirname(os.path.abspath(sys.argv[2])), exist_ok=True); open(sys.argv[2], 'w', encoding='utf-8').write(x)
    if left: print('MISSING', sorted(set(left))[:2]); sys.exit(3)
