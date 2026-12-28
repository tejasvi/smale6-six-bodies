"""table.py: the tables, how they are built, and how a text is put together again.

data/index.tsv has a line for every table: its number, how many files it holds, the first and the last module.  data/tables/<number>.tab.xz holds one
block of lines for every file:

  1  module, chart, width W of a field in bits, number of certificates
  2  the text of the file without its long lines (a JSON string).  Marks: \\x01 the name of the module, \\x02 number \\x02 the next certificates, so many
     (before the mark stands how a number begins, 0x or nat_lit 0x), \\x03 number \\x03 the next boxes.  The rectangles (RsL) stand in it as they are.
  3  the boxes, column by column: lower ends of the three parameters, upper ends of the three parameters.  Each column: its different numbers, a bar,
     then which of them each certificate has (place, or place*how often one after the other)
  4  where Newton's method begins: certificate/order/2 N whole numbers with 24 binary places.  A certificate that is not named goes on from the one
     before it, along its slopes.  order: 0 or 1, the order of the operations of the matrix library (with or without AVX-512) in which the numbers were first made
  5  certificate/call/side: at this call the library that first made the numbers gave the neighbour of the rounded power
  6  certificates that are kept whole: certificate/hexadecimal digits
  7  the radii, sizes: for every certificate that is not kept whole 2 N numbers; r - 1 has b binary digits.  One letter a number: b less the b of the
     same place in the certificate before, a = -12, m = 0, y = 12; other steps in brackets.  A sign ! before it: more than 53 of the digits count
  8  the radii, digits: of r - 1 the first 53 binary digits at most (with the sign ! all of them), without the leading one, in hexadecimal digits;
     whatever follows them is zero"""
import ctypes, json, lzma, re


def runs(column):      # the third line, one column
    values, out, last, count = {}, [], None, 0
    for v in column:
        k = values.setdefault(v, len(values))
        if k == last:
            count += 1
        else:
            if last is not None:
                out.append('%d*%d' % (last, count) if count > 1 else '%d' % last)
            last, count = k, 1
    out.append('%d*%d' % (last, count) if count > 1 else '%d' % last)
    return ' '.join(map(str, values)) + ' | ' + ' '.join(out)


def column(s):
    values, places = s.split(' | ')
    values, out = values.split(), []
    for x in places.split():
        k, _, n = x.partition('*')
        out += [int(values[int(k)])] * int(n or 1)
    return out


def sizes(rows):      # lines 7 and 8
    last, a, b = [0] * (len(rows[0]) if rows else 0), [], []
    for r in rows:
        for i, v in enumerate(r):
            v -= 1
            n = v.bit_length()
            d = n - last[i]
            k = max(0, n - 53)
            assert v >= 0
            if v >> k << k != v:
                a.append('!')
                k = 0
            a.append(chr(109 + d) if -12 <= d <= 12 else '(%d)' % d)
            last[i] = n
            if n > 1:
                w = n - k - 1
                b.append('%0*x' % ((w + 3) // 4, (v >> k) - (1 << w)))
    return ''.join(a), ''.join(b)


def radii(a, b, width):
    last, out, i, j, p = [0] * width, [], 0, 0, 0
    while i < len(a):
        most = 53
        if a[i] == '!':
            most, i = 1000, i + 1
        if a[i] == '(':
            e = a.index(')', i)
            d, i = int(a[i + 1:e]), e + 1
        else:
            d, i = ord(a[i]) - 109, i + 1
        n = last[j] = last[j] + d
        v = n
        if n > 1:
            w = min(n, most) - 1
            c = (w + 3) // 4
            v = ((1 << w) + int(b[p:p + c], 16)) << (n - 1 - w)
            p += c
        out.append(v + 1)
        j = (j + 1) % width
    return out


def bytes16(v):
    return b''.join([x.to_bytes(16, 'little', signed=True) for x in v])


def blocks(path):
    """the blocks of a table: module -> its eight lines"""
    d, l = {}, lzma.open(path, 'rt', encoding='utf-8').read().split('\n')
    for i in range(0, len(l) - 8, 8):
        d[l[i].split(' ', 1)[0]] = l[i:i + 8]
    return d


def certificates(lib, chart, state, W, n, box, rad, how, starts, fix):
    """one call of numbers.c; the certificates as lines of hexadecimal digits"""
    D, cnt = 2 * n, len(how) // 4
    size = (6 + 10 * n + 4 * D * D) * W // 4 + 3
    out = ctypes.create_string_buffer(cnt * size)
    k = lib.certificates(chart, state, cnt, W, bytes16(box), bytes16(rad), (ctypes.c_int * len(how))(*how), (ctypes.c_double * max(1, len(starts)))(*starts),
                         (ctypes.c_int * max(1, len(fix)))(*fix), out)
    if k < 0:
        raise SystemExit('certificate %d of this part does not come out' % -k)
    return out.raw[:k - 1].decode().split('\n')


def text(lib, charts, block):
    """the text of a file out of its eight lines; charts(name) gives (N, chart of numbers.c)"""
    module, chart, W, cnt = block[0].split(' ')
    W, cnt = int(W), int(cnt)
    n, h = charts(chart)
    D = 2 * n
    C = [column(x) for x in block[2].split('; ')]
    begin = {int(a): (int(f), [int(x) / 2 ** 24 for x in v.split(' ')]) for a, f, v in (x.split('/') for x in block[3].split('; ') if x)}
    fixes = {}
    for x in block[4].split('; '):
        if x:
            g, c, s = x.split('/')
            fixes.setdefault(int(g), []).extend((int(c), int(s)))
    kept = {int(g): v for g, v in (x.split('/') for x in block[5].split('; ') if x)}
    R = radii(block[6], block[7], D)
    lib.certificates.restype = ctypes.c_long
    state, words, order, g, q = ctypes.create_string_buffer(lib.state_size()), [], 0, 0, 0
    while g < cnt:
        if g in kept:
            words.append(kept[g])
            g += 1
            continue
        box, how, starts, fix, q0 = [], [], [], [], q
        while g < cnt and g not in kept and len(how) < 800:      # at most 200 certificates in one call
            if g in begin:
                order = begin[g][0]
                starts += begin[g][1]
            f = fixes.get(g, [])
            how += [len(starts) // D if g in begin else 0, order, len(fix) // 2, len(f) // 2]
            fix += f
            for i in range(3):
                box.append((C[i][g] + C[3 + i][g]) // 2)
            for i in range(3):
                box.append((C[3 + i][g] - C[i][g] + 1) // 2)
            g += 1
            q += D
        words += certificates(lib, h, state, W, n, box, R[q0:q], how, starts, fix)
    parts, out, g = re.split('\x02([0-9]+)\x02', json.loads(block[1]).replace('\x01', module)), [], 0
    for i in range(0, len(parts) - 1, 2):
        k = parts[i].rindex('[') + 1
        begins, m = parts[i][k:], int(parts[i + 1])
        out += [parts[i][:k], ', '.join([begins + w for w in words[g:g + m]])]
        g += m
    parts, g = re.split('\x03([0-9]+)\x03', parts[-1]), 0
    for i in range(0, len(parts) - 1, 2):
        m = int(parts[i + 1])
        out += [parts[i], ', '.join(['[' + ', '.join(['(%d)' % c[q] for c in C]) + ']' for q in range(g, g + m)])]
        g += m
    return ''.join(out) + parts[-1]
