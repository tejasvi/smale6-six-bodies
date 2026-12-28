import re
import sys

def parse_btree(s):
    tokens = re.findall('\\(|\\)|\\.leaf|\\.cut|\\.split|-?\\d+', s)
    pos = [0]

    def _parse():
        tok = tokens[pos[0]]
        if tok == '.leaf':
            pos[0] += 1
            return ('leaf',)
        assert tok == '(', f"expected '(' at {pos[0]}: {tokens[pos[0]:pos[0] + 5]}"
        pos[0] += 1
        op = tokens[pos[0]]
        pos[0] += 1
        if op == '.cut':
            tag = int(tokens[pos[0]])
            pos[0] += 1
            assert tokens[pos[0]] == ')'
            pos[0] += 1
            return ('cut', tag)
        elif op == '.split':
            ax = int(tokens[pos[0]])
            pos[0] += 1
            if tokens[pos[0]] == '(':
                pos[0] += 1
                mid = int(tokens[pos[0]])
                pos[0] += 1
                assert tokens[pos[0]] == ')'
                pos[0] += 1
            else:
                mid = int(tokens[pos[0]])
                pos[0] += 1
            l = _parse()
            r = _parse()
            assert tokens[pos[0]] == ')'
            pos[0] += 1
            return ('split', ax, mid, l, r)
        else:
            raise ValueError(f'unknown op {op}')
    sys.setrecursionlimit(max(sys.getrecursionlimit(), 4000))
    return _parse()

def outline_btree(nd, max_nodes=120):
    defs = []

    def _rec(node):
        if node[0] == 'leaf':
            return ('.leaf', 1)
        elif node[0] == 'cut':
            return (f'(.cut {node[1]})', 1)
        else:
            _, ax, mid, l, r = node
            le, ln = _rec(l)
            re_, rn = _rec(r)
            m = f'({mid})' if mid < 0 else str(mid)
            tot = 1 + ln + rn
            if tot > max_nodes:
                if ln >= rn and ln > 1:
                    nm = f't_{len(defs)}'
                    defs.append(f'def {nm} : BTree := {le}')
                    le, ln = (nm, 1)
                elif rn > 1:
                    nm = f't_{len(defs)}'
                    defs.append(f'def {nm} : BTree := {re_}')
                    re_, rn = (nm, 1)
                tot = 1 + ln + rn
                if tot > max_nodes:
                    if ln > 1:
                        nm = f't_{len(defs)}'
                        defs.append(f'def {nm} : BTree := {le}')
                        le, ln = (nm, 1)
                    if rn > 1:
                        nm = f't_{len(defs)}'
                        defs.append(f'def {nm} : BTree := {re_}')
                        re_, rn = (nm, 1)
                    tot = 1 + ln + rn
            return (f'(.split {ax} {m} {le} {re_})', tot)
    top_expr, _ = _rec(nd)
    return (defs, top_expr)

def bal_append(names):
    if len(names) == 1:
        return names[0]
    mid = len(names) // 2
    return f'({bal_append(names[:mid])} ++ {bal_append(names[mid:])})'

def reformat_file(path):
    txt = open(path).read()
    if 'def sb_0 :' in txt:
        print(f'SKIP (already chunked): {path}')
        return
    box_lines = re.findall('^\\s*(\\{ a0 := [^\\n]+?\\}),?\\s*$', txt, flags=re.M)
    if len(box_lines) <= 300:
        print(f'SKIP (small, {len(box_lines)} boxes): {path}')
        return
    m_ns = re.search('^namespace ([^\\n]+)$', txt, flags=re.M)
    m_tree = re.search('^def topTree : BTree := ([^\\n]+)$', txt, flags=re.M)
    m_root = re.search('^def chartRoot : Box4I := ([^\\n]+)$', txt, flags=re.M)
    m_thm = re.search('^theorem top_cover_ok : ([^\\n]+)$', txt, flags=re.M)
    assert m_ns and m_tree and m_thm, f'unexpected format in {path}'
    ns = m_ns.group(1)
    nd = parse_btree(m_tree.group(1))
    tree_defs, top_expr = outline_btree(nd, max_nodes=120)
    out = ['import CaseIpB2SheetWGlobalTree_v1', '', 'set_option Elab.async false', 'set_option autoImplicit false', '', f'namespace {ns}', '', 'open Smale6AllMasses.CaseIpB2.SheetWGlobalTree', '']
    sb_names = []
    for g in range(0, len(box_lines), 100):
        sub = box_lines[g:g + 100]
        nm = f'sb_{len(sb_names)}'
        sb_names.append(nm)
        out.append(f'def {nm} : List Box4I := [')
        for i, bl in enumerate(sub):
            sep = ',' if i + 1 < len(sub) else ''
            out.append(f'  {bl}{sep}')
        out.append(']')
    out.append(f'def shardBoxes : List Box4I := {bal_append(sb_names)}')
    out.append('')
    out.extend(tree_defs)
    out.append(f'def topTree : BTree := {top_expr}')
    if m_root:
        out.append(f'def chartRoot : Box4I := {m_root.group(1)}')
    out.append(f'theorem top_cover_ok : {m_thm.group(1)}')
    out.append('')
    out.append(f'end {ns}')
    res = '\n'.join(out) + '\n'
    assert all((ord(c) < 128 for c in res))
    open(path, 'w').write(res)
    print(f'CHUNKED {path}: {len(box_lines)} boxes ({len(sb_names)} chunks), {len(tree_defs)} tree defs')
if __name__ == '__main__':
    for p in sys.argv[1:]:
        reformat_file(p)
