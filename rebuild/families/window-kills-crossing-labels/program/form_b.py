#!/usr/bin/env python3
"""Form b of the chunk files: the test of one T-leaf by its fast twin, statements unchanged."""
import os
import sys
TW = 'FastEval1.S4F.stage2Bq_of_L _ _ _ _ _ _ _ _ (by decide +kernel)'
IMP = 'import FastEval1.S4LN'

def die(msg):
    print(msg)
    sys.exit(2)

def is_sr(stmt):
    return (stmt.startswith('stage2Bq ') or stmt.startswith('MinkALeaf.stage2Bq ')) and stmt.endswith(' = true')

def statements(L):
    res = []
    for i, ln in enumerate(L):
        if ln.startswith('theorem '):
            j, buf = (i, [ln])
            while ' :=' not in L[j] and (not L[j].rstrip().endswith(':=')):
                j += 1
                if j >= len(L):
                    die('UNTERMINATED %s' % ln[:60])
                buf.append(L[j])
            text = ' '.join((x.strip() for x in buf))
            st = text.split(' : ', 1)[1]
            res.append((ln.split()[1], st[:st.index(' :=')].strip() if ' :=' in st else st[:st.rindex(':=')].strip()))
    return res

def rewrite(L, fname):
    out, n, skipped = ([], 0, 0)
    i = 0
    while i < len(L):
        ln = L[i]
        if not ln.startswith('theorem '):
            out.append(ln)
            i += 1
            continue
        j, buf = (i, [ln])
        while ' :=' not in L[j] and (not L[j].rstrip().endswith(':=')):
            j += 1
            buf.append(L[j])
        text = ' '.join((x.strip() for x in buf))
        st = text.split(' : ', 1)[1]
        st = st[:st.index(' :=')].strip() if ' :=' in st else st[:st.rindex(':=')].strip()
        if not is_sr(st):
            out += L[i:j + 1]
            i = j + 1
            continue
        last = L[j]
        tail = last[last.index(' :=') + 3:] if ' :=' in last else ''
        if tail.strip() == 'by decide +kernel':
            out += L[i:j] + [last[:last.index(' :=') + 3] + ' by exact ' + TW]
            n += 1
            i = j + 1
            continue
        if tail.strip() == 'by' and j + 1 < len(L) and (L[j + 1].strip() == 'decide +kernel'):
            out += L[i:j + 1] + ['  exact ' + TW]
            n += 1
            i = j + 2
            continue
        nxt = L[j + 1] if j + 1 < len(L) else ''
        if 'S4F.' in tail or 'S4F.' in nxt or '_of_fast' in tail or ('_of_fast' in nxt):
            out += L[i:j + 1]
            skipped += 1
            i = j + 1
            continue
        die('SB_PROOF_FORM_UNKNOWN %s %s: %r / %r' % (fname, ln.split()[1], tail.strip()[:60], nxt.strip()[:60]))
    if n:
        nimp = max((k for k, x in enumerate(out) if x.startswith('import ')), default=-1)
        if nimp < 0:
            die('NO_IMPORTS %s' % fname)
        if IMP not in out:
            out.insert(nimp + 1, IMP)
    if sorted(statements(L)) != sorted(statements(out)):
        die('STATEMENTS_CHANGED %s' % fname)
    return (out, n, skipped)

def do_file(src, dst):
    L = open(src, encoding='utf-8').read().split('\n')
    out, n, sk = rewrite(L, src)
    with open(dst, 'w', encoding='utf-8') as fo:
        fo.write('\n'.join(out))
    return (n, sk)

def main():
    a = sys.argv[1:]
    if len(a) == 3 and a[0] == '--dir':
        ind, outd = (a[1], a[2])
        os.makedirs(outd, exist_ok=True)
        tot = files = changed = sk = 0
        for f in sorted(os.listdir(ind)):
            if not f.endswith('.lean'):
                continue
            n, s = do_file(os.path.join(ind, f), os.path.join(outd, f))
            files += 1
            changed += n > 0
            tot += n
            sk += s
        print('fastify_sb_v1 --dir %s -> %s: %d files, %d with sb rewritten, %d sb rewritten, %d already twin, statements unchanged' % (ind, outd, files, changed, tot, sk))
        return
    if len(a) != 2:
        print(__doc__)
        sys.exit(1)
    n, sk = do_file(a[0], a[1])
    print('fastify_sb_v1 %s -> %s: %d sb rewritten, %d already twin, statements unchanged, import %s' % (a[0], a[1], n, sk, IMP))
    if n == 0:
        sys.exit(2)
if __name__ == '__main__':
    main()
