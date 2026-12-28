"""conv3_v1.py (maker03, 2026-12-24): a block of a joint kill text (one certificate) whose tree never uses tq, in the form with the cheap head (ZLK.HeadB3): the digits of the certificate become those of q0 (degree 3, 96 bits a digit, radius of q0), the head and the comparison follow from one equality of numbers a list; the statements c_h, c_j are the same words.
conv(block, x) -> (block, x) with x['Y'] = the new digits; a block with tq, or one that does not have the expected form, comes back unchanged"""
import re
M6 = [(a, b, c) for a in range(7) for b in range(7 - a) for c in range(7 - a - b)]; M3 = [(a, b, c) for a in range(4) for b in range(4 - a) for c in range(4 - a - b)]; POS = [M6.index(m) for m in M3]; B71 = 1 << 71; MK = (1 << 72) - 1; HX = r'0x[0-9a-f]+'
Z3 = {w: sum(1 << (w * j + w - 1) for j in range(84)) - sum(1 << (w * j + w - 1) for j in POS) for w in (96, 160)}
def up(w, n): h = (1 << (w - 1)) - B71; return Z3[w] + sum((((n >> (72 * k)) & MK) + h) << (w * j) for k, j in enumerate(POS))
def down(w, n):
    """72-bit packing of a w-bit one; None if a digit is too large or stands at another monomial"""
    h = (1 << (w - 1)) - B71; m = (1 << w) - 1; r = 0
    for k, j in enumerate(POS):
        d = ((n >> (w * j)) & m) - h
        if not 0 <= d < 1 << 72: return None
        r += d << (72 * k)
    return r if up(w, r) == n else None
def conv(b, x):
    c = x['c']
    if 'tqB ' in b or '.tq ' in b: return b, x
    pd = re.search(r'^def %s_pd : PD := ⟨(.*?), unpY \[(.*)\]⟩$' % c, b, re.M); d = re.search(r'^def %s_d : QX := (d\w+) \(unp 160 mon6 (%s)\) \(unp 160 mon6 (%s)\)$' % (c, HX, HX), b, re.M); h = re.search(r'^fchk %s_h : (.*)$' % c, b, re.M); q = re.search(r'^def %s_q0 : YL := \[(.*)\]$' % c, b, re.M); j = re.search(r'^kjoin %s_j : (.*?) := treeC_of %s_h \(show (goC .*?) none = true from (.*)\)$' % (c, c), b, re.M); t = re.search(r'^def %s_t : TC := (.*)$' % c, b, re.M)
    if not all((pd, d, h, q, j, t)): return b, x
    Q = [(int(u, 16), int(v, 16), int(r)) for u, v, r in re.findall(r'\((%s), (%s), (\d+)\)' % (HX, HX), q.group(1))]; W, V = down(160, int(d.group(2), 16)), down(160, int(d.group(3), 16))
    if len(Q) != 7 or W is None or V is None: return b, x
    Y = [['0x%x' % up(96, u), '0x%x' % up(96, v), r] for u, v, r in Q]; first = b[:pd.start()]; rest = [l for l in b[pd.end():].split('\n')[1:]]
    drop = {d.group(0), h.group(0), q.group(0)}; rest = [l for l in rest if l not in drop]; out = [first.rstrip('\n'), 'def %s_L : List (ℕ × ℕ × ℕ) := [%s]' % (c, ', '.join('(%s, %s, %d)' % tuple(y) for y in Y)), 'def %s_pd : PD := ⟨%s, unpY %s_L⟩' % (c, pd.group(1), c), 'def %s_A : ℕ := %s' % (c, d.group(2)), 'def %s_B : ℕ := %s' % (c, d.group(3)), 'def %s_d : QX := %s (unp 160 mon6 %s_A) (unp 160 mon6 %s_B)' % (c, d.group(1), c, c), q.group(0), 'def %s_W : ℕ := 0x%x' % (c, W), 'def %s_V : ℕ := 0x%x' % (c, V),
         'fchk %s_e : eqY %s_L %s_q0' % (c, c, c), 'fchk %s_f : eqW %s_A %s_B %s_W %s_V' % (c, c, c, c, c), 'kjoin %s_h : %s := head_of %s_e %s_f rfl rfl' % (c, h.group(1), c, c)]
    one = re.search(r'^def %s_t0 : TC := \.th %s_q0 \((.*)\)$' % (c, c), b, re.M)
    if one and t.group(1) == '%s_t0' % c and j.group(3) == '%s_g0' % c:
        hd = j.group(2)[:-len(' %s_t S3.root S3.root' % c)]; assert j.group(2).endswith(' %s_t S3.root S3.root' % c)
        rep = {one.group(0): 'def %s_t0 : TC := %s' % (c, one.group(1)), 'fchk %s_g0 : %s %s_t0 S3.root S3.root none' % (c, hd, c): 'fchk %s_g0 : %s %s_t0 S3.root S3.root (some %s_q0)' % (c, hd, c, c), t.group(0): 'def %s_t : TC := .th %s_q0 %s_t0' % (c, c, c), j.group(0): 'kjoin %s_j : %s := treeC_of %s_h (show %s none = true from goC_th (thin_of %s_e) %s_g0)' % (c, j.group(1), c, j.group(2), c, c)}
        if not all(k in rest for k in rep): return b, x
        rest = [rep.get(l, l) for l in rest]
    else:
        k = 'fchk %s_g0 : thinB %s_pd %s_q0' % (c, c, c)
        if k not in rest: return b, x
        rest = ['kjoin %s_g0 : thinB %s_pd %s_q0 := thin_of %s_e' % (c, c, c, c) if l == k else l for l in rest]
    return '\n'.join(out + rest), dict(x, Y=Y)
if __name__ == '__main__':
    import sys, json, os
    n = 0; a = 0
    for f in sys.argv[2:]:
        t = open(f).read(); I = json.load(open(f[:-5] + '.json')); i = t.index('/-- certificate GCPL.'); P = ['/-- certificate GCPL.' + y for y in t[i:].split('/-- certificate GCPL.')[1:]]; e = t.rindex('\nend E1FLK.'); tail = t[e:]; P[-1] = P[-1][:-len(tail)]; o = [conv(b, x) for b, x in zip(P, I)]; n += sum(u != b for (u, _), b in zip(o, P)); a += len(P)
        os.makedirs(sys.argv[1] + '/E1FLK', exist_ok=True); open(sys.argv[1] + '/E1FLK/' + os.path.basename(f), 'w').write(t[:i].replace('import ZLK.FastB2\n', 'import ZLK.FastB2\nimport ZLK.HeadB3\n') + ''.join(u if u.endswith('\n') else u + '\n' for u, _ in o) + tail)
    print('converted', n, 'of', a)
