"""rows.py: one root of the families WDL1.F, WDL1.Q97b, WT1L.FQ in one line of a table, and back.

A line has eleven fields with TAB between them (an empty field means the usual case):
   0  <cell>_<class>_<number>                                                      1  end of the name of the tree file Rt
   2  F | Q (WDL1.Q97b) | S (WT1L.FQ), then the chart, then the branch (Ap Am Pp Pm), blanks between; for S also K, sign, number of the branch
   3  edition of Rt and rare marks:  ed=..  big  nl  each  dh=..  old=..  dir=..  abc=..  cb=..  mods=..  fam=..  cp=..  split=..    (';' between; split = largest number of leaves in a file of a tree that is written in many files, split.py)
   4  tree in Polish order:  0 1 2 = cut in the middle of the axis,  a b c + number + '.' = cut at this number,  * = leaf with a certificate,  - = dropped box
   5  numbers of the leaves from left to right, when they are not 0, 1, 2, ..
   6  files of the leaves, ';' between:  end of LK , end of L , edition of LK , edition of L , mantissa , order , number of leaves or list of leaves
      mantissa: 0 (642 numbers of full width), 12, 16, 24 or one letter a leaf (a = 12, b = 16, c = 24, z = 0); order: empty (3), w (wide) or one digit a leaf
   7  boxes that do not follow from the tree:  leaf:six numbers , ';' between
   8  end of the name of RS , twenty numbers of the rectangles (base 36) , 'p' when the definition is plain
   9  kill files, ';' between:  end of the name , variant of the chart , edition , letters of the set side , letters of the partner side , theorems of the set side , of the partner side , modules
      (letters: runs written as letter + length)
  10  certificates of the files of field 6, ';' between:
      H or S     certificate.py with the kernel Haswell or SkylakeX;   M   certificate.py with both, see below;   C + rule   facecert.cpp with this rule for the radii;   - no certificate in this table
      then, after '/', the starts, ',' between: place in the file : bits : twelve whole numbers at 2^-bits (real parts, then imaginary parts), blanks between; a leaf without a start takes it from the leaf before
      then, for H, S and M, after a second '/', boxes that do not follow from the tree: place : pc pc pc h h h, ',' between boxes
      then, for C, after a second '/', the corrections, ',' between certificates: 24 letters, 0 = none, a .. z = +1 .. +26, A .. Z = -1 .. -26, (n) = any other; then !number:value for slopes (0 .. 35, correction), entries of the inverse (from 36, packed value), radii (from 612) and centre (from 624, the whole number itself)
      then, for C, after a third '/', boxes of certificates that were made for a larger box than the leaf, in (sig, w, s): place : lo lo lo hi hi hi, ',' between boxes
      then, after one more '/' (the third for H, S and M, the fourth for C), single certificates that stand here as they are: place : W : P in hexadecimal digits, ',' between
      then, for M, after the fourth '/', one letter a leaf (runs written as letter + length): H, S = kernel; h, s = the same, but all matrices with 40 digits and not with the fast helper; - = stands under the third '/'
      (M: files put together from the work of two processors)
Boxes of the certificates on a leaf: see boxes.py (H, S: driver_box; C: made by facecert.cpp itself)."""
import re

DIG = '0123456789abcdefghijklmnopqrstuvwxyz'
NS = {'F': 'WDL1.F', 'Q': 'WDL1.Q97b', 'S': 'WT1L.FQ'}


def b36(n):
    s, a = '', abs(n)
    while True:
        a, r = divmod(a, 36)
        s = DIG[r] + s
        if not a:
            return ('-' if n < 0 else '') + s


def runs(s):
    return ''.join(m.group(1) + (str(len(m.group(0))) if len(m.group(0)) > 1 else '') for m in re.finditer(r'(.)\1*', s))


def unruns(s):
    return ''.join(m.group(1) * int(m.group(2) or 1) for m in re.finditer(r'([^0-9])(\d*)', s))


def tree_out(t, lo, hi):
    """tree -> (text, numbers of the leaves)"""
    o, order, st = [], [], [(t, tuple(lo), tuple(hi))]
    while st:
        t, a, b = st.pop()
        if t[0] == 'cert':
            o.append('*')
            order.append(t[1])
        elif t[0] == 'drop':
            assert t[1] == 0
            o.append('-')
        else:
            d, m = t[1], t[2]
            o.append(str(d) if m == (a[d] + b[d]) // 2 else 'abc'[d] + str(m) + '.')
            st.append((t[4], a[:d] + (m,) + a[d + 1:], b))
            st.append((t[3], a, b[:d] + (m,) + b[d + 1:]))
    return ''.join(o), order


def tree_in(s, order, lo, hi):
    tok = re.findall(r'[012*\-]|[abc]-?\d+\.', s)
    pos, k = 0, 0
    st = []                                      # frames [axis, cut, first son]
    boxes = [(tuple(lo), tuple(hi))]
    while True:
        x = tok[pos]
        pos += 1
        a, b = boxes.pop()
        if x == '*':
            v = ('cert', order[k] if order else k)
            k += 1
        elif x == '-':
            v = ('drop', 0)
        else:
            d = 'abc'.index(x[0]) if x[0] in 'abc' else int(x)
            m = int(x[1:-1]) if x[0] in 'abc' else (a[d] + b[d]) // 2
            st.append([d, m, None])
            boxes.append((a[:d] + (m,) + a[d + 1:], b))
            boxes.append((a, b[:d] + (m,) + b[d + 1:]))
            continue
        while st and st[-1][2] is not None:
            d, m, l = st.pop()
            v = ('node', d, m, l, v)
        if not st:
            assert pos == len(tok) and not boxes
            return v
        st[-1][2] = v


def nums(s):
    return [int(x) for x in s.split()]


def line_in(l, cell_box):
    """line of the table -> dict: names, record of the tree, files of the leaves, rectangles, kills; cell_box: name of the module with the box of the cell -> (lo, hi)"""
    f = l.rstrip('\n').split('\t')
    cell, cls, idx = f[0].split('_')
    w = f[2].split(' ')
    ns, tag, inst = NS[w[0]], w[1], w[2]
    nm = 'c%s_k%s_%s_' % (cell, cls, idx)
    mark = dict((x.split('=', 1) + [''])[:2] for x in f[3].split(';') if x)
    lo, hi = cell_box(mark.get('cb', 'WDL1.F.CB.c' + cell))
    r = dict(cns='WDL1.PC', tag=tag, T=inst[0], sg=inst[1], ed=mark.get('ed', ''), abc=mark['abc'].split(',') if 'abc' in mark else ['12', '60', '12'], cb=mark.get('cb', 'WDL1.F.CB.c' + cell),
             rs='%s.RS.%s' % (ns, nm + f[8].split(',')[0]))
    for k in ('big', 'nl', 'each'):
        if k in mark:
            r[k] = 1
    for k in ('old', 'dir'):
        if k in mark:
            r[k] = nums(mark[k])
    if 'dh' in mark:
        r['dh'] = mark['dh']
    if 'mods' in mark:
        r['mods'] = mark['mods'].split('|')
    if 'split' in mark:
        r['split'] = int(mark['split'])
    r['tree'] = tree_in(f[4], nums(f[5]), lo, hi)
    n = f[4].count('*')
    files, lv, at = [], {}, 0
    for x in f[6].split(';'):
        lk, l_, elk, el, M, o, c = x.split(',')
        ks = nums(c[1:]) if c[:1] == '=' else list(range(at, at + int(c)))
        at += len(ks)
        M = [int(M)] * len(ks) if M.isdigit() else [{'a': 12, 'b': 16, 'c': 24, 'z': 0}[q] for q in unruns(M)]
        wide = o == 'w'
        o = [3] * len(ks) if o in ('', 'w') else [int(q) for q in o]
        q = dict(wide=wide, lk='%s.LK.%s' % (ns, nm + lk), l='%s.L.%s' % (ns, nm + l_), elk=elk, el=el, M=M, order=o, leaves=ks)
        files.append(q)
        for j, k in enumerate(ks):
            lv[k] = (q['lk'], q['l'], j, 't2' if o[j] == 2 else 'pf' if any(M) else 'q3' if wide else 'p')
    r['leaves'] = [lv[i] for i in range(len(lv))]
    box = {int(x.split(':')[0]): [int(v) for v in x.split(':')[1].split(',')] for x in f[7].split(';') if x}
    g = f[8].split(',')
    v = [int(x, 36) for x in g[1:21]]
    kills = []
    for x in f[9].split(';'):
        if x:
            q = x.split(',')
            k = dict(mod='%s.Kt.%s' % (ns, nm + q[0]), rt='%s.Rt.%s' % (ns, nm + f[1]), vt=tag + q[1], ed=q[2], S=unruns(q[3]), N=unruns(q[4]))
            for a, b in (('ptS', 5), ('ptN', 6), ('mods', 7)):
                if q[b]:
                    k[a] = q[b].split('|')
            kills.append(k)
    if len(f) > 10:
        for q, x in zip(files, f[10].split(';')):
            q['cert'] = certs_in(x)
    out = dict(ns=ns, name='%s.Rt.%s' % (ns, nm + f[1]), r=r, files=files, box=box, rs=r['rs'], rect=[v[i:i + 4] for i in range(0, 20, 4)], plain=len(g) > 21, kills=kills, cell=(lo, hi), n=n)
    if w[0] == 'S':
        r.update(K=int(w[3]), sgn=w[4], br=int(w[5]), ch='WDL1.PC.Ch.' + tag, inst='WDL1.PC.ChI.%s.chart%s' % (tag, inst), cp=mark.get('cp', 'WT1L.CP.%s_k%s_%s' % (tag, w[3], w[4])),
                 fam=mark.get('fam', '(WT1L.brS %d (fun _ _ _ => (1 / 2 ^ (%s:ℕ) : ℝ)))' % (('mix2', 'mix1', 'mix3').index(tag[:4]), w[3])))
        for k in kills:
            k['cp'] = r['cp']
        out['S'] = 1
    return out


def letters(v):
    """corrections as letters"""
    return ''.join('0' if x == 0 else chr(96 + x) if 0 < x < 27 else chr(64 - x) if -27 < x < 0 else '(%d)' % x for x in v)


def unletters(s):
    out = []
    for m in re.finditer(r'0|[a-z]|[A-Z]|\((-?\d+)\)', s):
        c = m.group(0)
        out.append(0 if c == '0' else int(m.group(1)) if c[0] == '(' else ord(c) - 96 if c >= 'a' else 64 - ord(c))
    return out


def certs_in(s):
    """one entry of field 10 -> dict"""
    if s == '-':
        return None
    p = s.split('/')
    q = dict(engine=p[0][0], rule=int(p[0][1:] or 0), starts={}, boxes={}, cor=[], given={})
    for x in p[1].split(','):
        if x:
            j, b, n = x.split(':')
            q['starts'][int(j)] = int(b), [int(v) for v in n.split()]
    if q['engine'] == 'C':
        for x in p[2].split(','):
            y = x.split('!')
            q['cor'].append((unletters(y[0]), [tuple(int(v) for v in z.split(':')) for z in y[1:]]))
    k = 3 if q['engine'] == 'C' else 2
    if len(p) > k:
        for x in p[k].split(','):
            if x:
                j, b = x.split(':')
                q['boxes'][int(j)] = [int(v) for v in b.split()]
    if len(p) > k + 1:
        for x in p[k + 1].split(','):
            if x:
                j, w, n = x.split(':')
                q['given'][int(j)] = int(w), int(n, 16)
    if q['engine'] == 'M':
        q['kernels'] = unruns(p[4])
    return q
