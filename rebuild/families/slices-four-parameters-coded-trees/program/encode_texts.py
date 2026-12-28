"""The way from texts to a table:  python3 -I -B encode_texts.py K LIST TEXTS   (LIST: module names, one a line; TEXTS: folder with <module>.lean).
Every tree is taken apart and written again; a tree that does not come out digit for digit stays in the text as it is.  Prints what was found."""
import json
import lzma
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.setrecursionlimit(20000)
import write_text as T  # noqa: E402

CODE = re.compile(r'BoxClosed_\w+ ([-()0-9 ]+?) :=\s*Exists\.intro \([\w.]*decodeTree 0x([0-9a-f]+)\)')


def take_apart(C, reader, box, n):
    """best chart for a tree: the one whose start values fit"""
    best = None
    for k, c in enumerate(C):
        r = reader()
        try:
            r.tree(c, box, n)
        except Exception:
            continue
        if best is None or len(r.odd) < len(best[1].odd):
            best = k, r
        if not r.odd and r.count:
            break
    return best


def encode(k, names, folder):
    C, (reader, writer) = T.charts()
    head, S, texts = {'names': names, 'program': [], 'counts': [], 'odd': {}}, [[], [], [], []], []
    N = {'files': len(names), 'bytes': 0, 'trees': 0, 'start values': 0, 'other start values': 0, 'trees left as they are': 0}
    for i, m in enumerate(names):
        t = open(os.path.join(folder, m + '.lean'), encoding='utf-8', newline='').read()
        if '@T@' in t or T.NEXT in t or '\r' in t:
            raise SystemExit('a mark stands in the text of ' + m)
        N['bytes'] += len(t.encode())
        chart, odd, count, part, last, own = None, [], 0, [], 0, [[], [], [], []]
        found = list(CODE.finditer(t))
        for f in found:                                                # which chart: the first tree with start values that fit
            x = take_apart(C, reader, [int(v.strip('()')) for v in f.group(1).split()], int(f.group(2), 16))
            if x and x[1].count and len(x[1].odd) * 3 < x[1].count + 1:
                chart = x[0]
                break
        for f in found:
            b, n = [int(v.strip('()')) for v in f.group(1).split()], int(f.group(2), 16)
            r = reader()
            try:
                r.tree(C[chart or 0], b, n)
                w = writer(iter(r.tags), iter(r.axes), iter(r.kinds), iter(r.numbers), r.odd)
                good = w.tree(C[chart or 0], b) == n and hex(n)[2:] == f.group(2)
            except Exception:
                good = False
            N['trees'] += 1
            if not good:
                N['trees left as they are'] += 1
                continue
            part += [t[last:f.start(2) - 2], '@T@']
            last = f.end(2)
            for a, v in zip(own, (r.tags, r.axes, r.kinds, r.numbers)):
                a.extend(v)
            odd += [[count + j, *d] for j, d in r.odd.items()]
            count += r.count
        texts.append(''.join(part) + t[last:])
        head['program'].append(chart or 0)
        head['counts'].append([len(a) for a in own])
        if odd:
            head['odd'][str(i)] = odd
        N['start values'] += count
        N['other start values'] += len(odd)
        for a, v in zip(S, own):
            a.extend(v)
    body = '\n'.join([json.dumps(head, separators=(',', ':'))] + [''.join(map(str, a)) for a in S[:3]] + [' '.join(map(str, S[3])), T.NEXT.join(texts)])
    p = os.path.join(T.ROOT, 'data', 'tables', '%04d.xz' % k)
    with lzma.open(p + '.part', 'wb', preset=9 | lzma.PRESET_EXTREME) as f:
        f.write(body.encode())
    os.replace(p + '.part', p)
    N['bytes of the table'] = os.path.getsize(p)
    return N


if __name__ == '__main__':
    print(json.dumps(encode(int(sys.argv[1]), open(sys.argv[2]).read().split(), sys.argv[3])))
