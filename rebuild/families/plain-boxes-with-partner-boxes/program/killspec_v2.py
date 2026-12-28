"""the tests that keep a tube away from the walls, also two tests together"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import killspec_v1 as K1

lo_bound = K1.lo_bound


def _split_top(s):
    parts, depth, cur = [], 0, []
    for ch in s:
        if ch == '(':
            depth += 1
        elif ch == ')':
            depth -= 1
        if ch in ',;' and depth == 0:
            parts.append(''.join(cur))
            cur = []
        else:
            cur.append(ch)
    parts.append(''.join(cur))
    if depth != 0:
        raise ValueError('unbalanced parentheses in %r' % s)
    return [p.strip() for p in parts if p.strip()]


def parse(s):
    st = s.strip()
    if st.startswith('['):
        depth, end = 0, -1
        for i, ch in enumerate(st):
            if ch == '[':
                depth += 1
            elif ch == ']':
                depth -= 1
                if depth == 0:
                    end = i
                    break
        if end < 0:
            raise ValueError('unbalanced [ in %r' % s)
        out = []
        for part in _split_top(st[1:end]):
            got = K1.parse(part)
            if len(got) != 1:
                raise ValueError('list element is not one atom: %r -> %r' % (part, got))
            out.extend(got)
    else:
        out = K1.parse(s)
    if not out:
        raise ValueError('empty kill template (vacuous kill refused): %r' % s)
    return out


def instantiate(ly, outs, templates):
    if not templates:
        return None, 'empty template (vacuous kill refused)'
    return K1.instantiate(ly, outs, templates)


def outs_used(templates):
    got = set()

    def walk(e):
        if isinstance(e, tuple):
            if len(e) == 2 and e[0] == 'out' and isinstance(e[1], int):
                got.add(e[1])
                return
            for x in e[1:]:
                walk(x)
    for a in templates:
        for x in a[1:]:
            walk(x)
    return got


if __name__ == '__main__':
    import json
    for p in sys.argv[1:]:
        S = json.load(open(p))
        for nm, s in (S.get('kill_menu') or {}).items():
            t = parse(s)
            print(p.rsplit('/', 1)[-1], nm, len(t), [a[0] for a in t], sorted(outs_used(t)))
