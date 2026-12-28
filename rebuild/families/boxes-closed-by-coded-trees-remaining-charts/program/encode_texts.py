"""The way from texts to a table:  python3 -I -B encode_texts.py K LIST TEXTS   (LIST: module names, one a line; TEXTS: folder with <module>.lean).
Every tree is taken apart and written again; a tree that does not come out digit for digit, or whose chart is not among the programs, stays in the
text as it is.  Prints what was found."""
import json
import lzma
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.setrecursionlimit(20000)
import write_text as T  # noqa: E402

CODED = re.compile(T.CODE + r'(?:0x([0-9a-f]+)(?=[ )])|(\(STree\.[^\n]*?\))(?= \(by ))')


def read(chart, box, n):
    """tags, axes, kinds, numbers and the start values that are not the computed ones; None where the number is no tree of this chart's layout"""
    r = chart[1]()
    try:
        r.tree(chart[0], box, n)
    except (ValueError, IndexError, ZeroDivisionError, OverflowError, TypeError, AttributeError):
        return None
    return r


def chart_of(C, order, trees):
    """the chart of a file, last found first: the one whose computed start values are those of the first trees (300 values are looked at); None: no chart fits"""
    best = None
    for k in order:
        n = odd = 0
        for box, x in trees:
            r = read(C[k], box, x)
            if r is None:
                break
            n += r.count
            odd += len(r.odd)
            if n >= 300 or odd > 30 and odd * 3 > n:
                break
        if n and (best is None or odd / n < best[0]):
            best = odd / n, k
        if n and odd * 200 <= n:
            break
    if best is None or best[0] >= .34:
        return None
    order.remove(best[1])
    order.insert(0, best[1])
    return best[1]


def encode(k, names, folder):
    C = T.charts()
    head, S, texts = {'names': names, 'program': [], 'counts': [], 'odd': {}}, [[], [], [], []], []
    N = {'files': len(names), 'bytes': 0, 'trees': 0, 'start values': 0, 'other start values': 0, 'trees left as they are': 0, 'files of no chart': 0}
    order = list(range(len(C)))
    for i, m in enumerate(names):
        t = open(os.path.join(folder, m + '.lean'), encoding='utf-8', newline='').read()
        if '@T@' in t or T.NEXT in t or '\r' in t:
            raise SystemExit('a mark stands in the text of ' + m)
        N['bytes'] += len(t.encode())
        whole, odd, count, part, last, own = T.whole_boxes(t), [], 0, [], 0, [[], [], [], []]
        found = [(f, T.box_of(f, whole), int(f.group(4), 16) if f.group(4) else f.group(5)) for f in CODED.finditer(t)]
        chart = chart_of(C, order, [x[1:] for x in found])
        for f, b, n in found:
            c = C[order[0] if chart is None else chart]
            r = read(c, b, n)
            good = r is not None and not (chart is None and r.count)
            if good:
                w = c[2](iter(r.tags), iter(r.axes), iter(r.kinds), iter(r.numbers), r.odd)
                good = w.tree(c[0], b) == n and (f.group(5) or hex(n)[2:] == f.group(4))
            N['trees'] += 1
            if not good:
                N['trees left as they are'] += 1
                continue
            part += [t[last:f.start(5) if f.group(5) else f.start(4) - 2], '@T@']
            last = f.end(5) if f.group(5) else f.end(4)
            for a, v in zip(own, (r.tags, r.axes, r.kinds, r.numbers)):
                a.extend(v)
            odd += [[count + j, *d] for j, d in r.odd.items()]
            count += r.count
        N['files of no chart'] += bool(found) and chart is None
        texts.append(''.join(part) + t[last:])
        head['program'].append(order[0] if chart is None else chart)
        head['counts'].append([len(a) for a in own])
        if odd:
            head['odd'][str(i)] = odd
        N['start values'] += count
        N['other start values'] += len(odd)
        for a, v in zip(S, own):
            a.extend(v)
    body = '\n'.join([json.dumps(head, separators=(',', ':'))] + [''.join('%x' % v for v in a) for a in S[:3]] + [' '.join(map(str, S[3])), T.NEXT.join(texts)])
    p = os.path.join(T.ROOT, 'data', 'tables', '%04d.xz' % k)
    with lzma.open(p + '.part', 'wb', preset=9 | lzma.PRESET_EXTREME) as f:
        f.write(body.encode())
    os.replace(p + '.part', p)
    N['bytes of the table'] = os.path.getsize(p)
    return N


if __name__ == '__main__':
    print(json.dumps(encode(int(sys.argv[1]), open(sys.argv[2]).read().split(), sys.argv[3])))
