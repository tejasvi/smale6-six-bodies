#!/usr/bin/env python3
"""Form h of the chunk files: the shared test with checks computed once a chunk, statements unchanged."""
import os
import sys
IMP = 'import FastEval1.S2AG'
HAR = 'FastEval1.S2AG.stage2A_of_HAR %s (by decide +kernel)'

def die(msg):
    print(msg)
    sys.exit(2)

def split_args(s):
    out, depth, cur = ([], 0, '')
    for ch in s:
        if ch in '([{':
            depth += 1
        elif ch in ')]}':
            depth -= 1
        if ch == ' ' and depth == 0:
            if cur:
                out.append(cur)
            cur = ''
        else:
            cur += ch
    if cur:
        out.append(cur)
    return out

def head_stmt(L, i):
    j, buf = (i, [L[i]])
    while ' :=' not in L[j] and (not L[j].rstrip().endswith(':=')):
        j += 1
        if j >= len(L):
            die('UNTERMINATED %s' % L[i][:60])
        buf.append(L[j])
    text = ' '.join((x.strip() for x in buf))
    st = text.split(' : ', 1)[1]
    st = st[:st.index(' :=')].strip() if ' :=' in st else st[:st.rindex(':=')].strip()
    return (j, st)

def statements(L, skip_prefix='fe1preA_'):
    res = []
    for i, ln in enumerate(L):
        if ln.startswith('theorem ') and (not ln.split()[1].startswith(skip_prefix)):
            res.append((ln.split()[1], head_stmt(L, i)[1]))
    return res

def ss_args(st):
    if not st.endswith(' = true'):
        return None
    a = split_args(st[:-len(' = true')])
    if len(a) == 8 and a[0] in ('stage2A', 'MinkALeaf.stage2A'):
        return a
    return None

def rewrite(L, fname):
    out, n, skipped, npre = ([], 0, 0, 0)
    keys = {}
    i = 0
    while i < len(L):
        ln = L[i]
        if not ln.startswith('theorem '):
            out.append(ln)
            i += 1
            continue
        j, st = head_stmt(L, i)
        a = ss_args(st)
        if a is None:
            out += L[i:j + 1]
            i = j + 1
            continue
        last = L[j]
        tail = last[last.index(' :=') + 3:].strip() if ' :=' in last else ''
        nxt = L[j + 1].strip() if j + 1 < len(L) else ''
        consumed = j + 1
        if 'stage2A_of_HAR' in tail or 'stage2A_of_HAR' in nxt:
            out += L[i:j + 1]
            skipped += 1
            i = j + 1
            continue
        if tail in ('by decide +kernel',) or ('stage2A_of_fast' in tail and tail.endswith('(by decide +kernel)')):
            consumed = j + 1
        elif tail in ('by', '') and (nxt == 'decide +kernel' or ('stage2A_of_fast' in nxt and nxt.endswith('(by decide +kernel)'))):
            consumed = j + 2
        else:
            die('SS_PROOF_FORM_UNKNOWN %s %s: %r / %r' % (fname, ln.split()[1], tail[:70], nxt[:70]))
        so = []
        k = len(out) - 1
        while k >= 0 and out[k].startswith('set_option ') and out[k].rstrip().endswith(' in'):
            so.insert(0, out[k])
            k -= 1
        key = (a[2], a[3], a[5], a[6])
        if key not in keys:
            stem = ''.join((ch if ch.isalnum() else '_' for ch in os.path.splitext(os.path.basename(fname))[0]))
            pn = 'fe1preA_%s_%d' % (stem, len(keys))
            keys[key] = pn
            pre = so + ['theorem %s : FastEval1.S2AG.preA %s %s %s %s = true := by decide +kernel' % (pn, a[2], a[3], a[5], a[6])]
            out[k + 1:k + 1] = pre
            npre += 1
        head = L[i:j] + [last[:last.index(' :=') + 3] if ' :=' in last else last.rstrip()]
        out += head + ['  ' + HAR % keys[key]]
        n += 1
        i = consumed
    if n:
        nimp = max((k for k, x in enumerate(out) if x.startswith('import ')), default=-1)
        if nimp < 0:
            die('NO_IMPORTS %s' % fname)
        if IMP not in out:
            out.insert(nimp + 1, IMP)
    if sorted(statements(L)) != sorted(statements(out)):
        die('STATEMENTS_CHANGED %s' % fname)
    return (out, n, skipped, npre)

def do_file(src, dst):
    L = open(src, encoding='utf-8').read().split('\n')
    out, n, sk, npre = rewrite(L, src)
    tmp = dst + '.fe1tmp'
    with open(tmp, 'w', encoding='utf-8') as fo:
        fo.write('\n'.join(out))
    os.replace(tmp, dst)
    return (n, sk, npre)

def main():
    a = sys.argv[1:]
    if len(a) == 3 and a[0] == '--dir' or (len(a) == 2 and a[0] == '--inplace'):
        ind = a[1]
        outd = a[2] if a[0] == '--dir' else a[1]
        os.makedirs(outd, exist_ok=True)
        tot = files = changed = sk = npre = 0
        for f in sorted(os.listdir(ind)):
            if not f.endswith('.lean'):
                continue
            n, s, p = do_file(os.path.join(ind, f), os.path.join(outd, f))
            files += 1
            changed += n > 0
            tot += n
            sk += s
            npre += p
        print('fastify_ss_har_v1 %s %s -> %s: %d files, %d with sS rewritten, %d sS rewritten, %d prechecks added, %d already HAR, statements unchanged' % (a[0], ind, outd, files, changed, tot, npre, sk))
        return
    if len(a) != 2:
        print(__doc__)
        sys.exit(1)
    n, sk, npre = do_file(a[0], a[1])
    print('fastify_ss_har_v1 %s -> %s: %d sS rewritten, %d prechecks added, %d already HAR, statements unchanged, import %s' % (a[0], a[1], n, npre, sk, IMP))
    if n == 0:
        sys.exit(2)
if __name__ == '__main__':
    main()
