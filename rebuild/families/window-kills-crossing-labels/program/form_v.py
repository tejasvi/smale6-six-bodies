#!/usr/bin/env python3
"""Form v of the chunk files: packed products with values tightened again, statements unchanged."""
import os
import re
import sys
PAT_HAR = re.compile('\\bFastEval1\\.(?:S2AG\\.stage2A_of_HAR|PK3R\\.stage2A_of_HARK)\\s+([A-Za-z0-9_]+)\\s+\\(by decide \\+kernel\\)')
PAT_F = re.compile('\\bFastEval1\\.(?:S2F3\\.stage2A_of_fast|PK3R\\.stage2A_of_fastK)\\s+\\(by decide \\+kernel\\)')
PAT_A3 = re.compile('\\bFastEval1\\.(?:S2F3\\.stage2A3_of_fast|S2A3G\\.stage2A3_of_(?:G|GR)|PK3R\\.stage2A3_of_GRK)\\s+\\(by decide \\+kernel\\)')
PAT_A3K = re.compile('\\bFastEval1\\.(?:S2A3G\\.stage2A3K_of_(?:G|GR)|PK3G\\.stage2A3K_of_GRK)\\s+\\(by decide \\+kernel\\)')

def die(msg):
    print(msg)
    sys.exit(2)

def stmt_of(L, i):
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

def statements(L):
    return [(L[i].split()[1], stmt_of(L, i)[1]) for i in range(len(L)) if L[i].startswith('theorem ')]

def rewrite(L, fname):
    out, cnt, sk, imps = ([], {'HARP': 0, 'fastP': 0, 'A3': 0, 'A3K': 0}, 0, set())
    i = 0
    while i < len(L):
        ln = L[i]
        if not ln.startswith('theorem '):
            out.append(ln)
            i += 1
            continue
        j, st = stmt_of(L, i)
        if not st.endswith(' = true'):
            out += L[i:j + 1]
            i = j + 1
            continue
        tok0 = st.split()[0]
        is_a = tok0 in ('stage2A', 'MinkALeaf.stage2A')
        is_a3 = tok0 in ('stage2A3', 'E1D.StageG.stage2A3')
        is_a3k = st.startswith('E1D.StageGK2.stage2A3K 2 ') or st.startswith('stage2A3K 2 ')
        if not (is_a or is_a3 or is_a3k):
            out += L[i:j + 1]
            i = j + 1
            continue
        last = L[j]
        tail = last[last.index(' :=') + 3:] if ' :=' in last else ''
        nxt = L[j + 1] if j + 1 < len(L) else ''
        if 'PV3E.' in tail or 'PV3E.' in nxt or 'PV3G.' in tail or ('PV3G.' in nxt):
            out += L[i:j + 1]
            sk += 1
            i = j + 1
            continue
        one = bool(tail.strip()) and tail.strip() != 'by'
        p = tail.strip() if one else nxt.strip()
        need_exact = not one and tail.strip() == 'by' or (one and p.startswith('by '))
        new_term = None
        kind = None
        if is_a:
            m = PAT_HAR.search(p)
            if m:
                new_term = 'FastEval1h1.PV3E.stage2A_of_HARP %s (by decide +kernel)' % m.group(1)
                kind = 'HARP'
                imps.add('import FastEval1h1.PV3E')
            elif PAT_F.search(p):
                new_term = 'FastEval1h1.PV3E.stage2A_of_fastP (by decide +kernel)'
                kind = 'fastP'
                imps.add('import FastEval1h1.PV3E')
        elif is_a3:
            if PAT_A3.search(p) or p in ('decide +kernel', 'by decide +kernel'):
                new_term = 'FastEval1h1.PV3E.stage2A3_of_GRP (by decide +kernel)'
                kind = 'A3'
                imps.add('import FastEval1h1.PV3E')
        elif is_a3k:
            if PAT_A3K.search(p) or p in ('decide +kernel', 'by decide +kernel'):
                new_term = 'FastEval1h1.PV3G.stage2A3K_of_GRP (by decide +kernel)'
                kind = 'A3K'
                imps.add('import FastEval1h1.PV3G')
        if new_term is None:
            out += L[i:j + 1]
            i = j + 1
            continue
        if one:
            pre = last[:last.index(' :=') + 3]
            out += L[i:j] + [pre + (' by exact ' if need_exact else ' ') + new_term]
            i = j + 1
        else:
            out += L[i:j + 1] + [('  exact ' if need_exact else '  ') + new_term]
            i = j + 2
        cnt[kind] += 1
    if imps:
        nimp = max((k for k, x in enumerate(out) if x.startswith('import ')), default=-1)
        if nimp < 0:
            die('NO_IMPORTS %s' % fname)
        for imp in sorted(imps, reverse=True):
            if imp not in out:
                out.insert(nimp + 1, imp)
    if sorted(statements(L)) != sorted(statements(out)):
        die('STATEMENTS_CHANGED %s' % fname)
    return (out, cnt, sk)

def do_file(src, dst):
    L = open(src, encoding='utf-8').read().split('\n')
    out, cnt, sk = rewrite(L, src)
    tmp = dst + '.fe1h1tmp'
    with open(tmp, 'w', encoding='utf-8') as fo:
        fo.write('\n'.join(out))
    os.replace(tmp, dst)
    return (cnt, sk)

def fmt(c):
    return ', '.join(('%d %s' % (v, k) for k, v in c.items() if v)) or 'nothing'

def main():
    a = sys.argv[1:]
    if len(a) == 3 and a[0] == '--dir' or (len(a) == 2 and a[0] == '--inplace'):
        ind = a[1]
        outd = a[2] if a[0] == '--dir' else a[1]
        os.makedirs(outd, exist_ok=True)
        tot = {'HARP': 0, 'fastP': 0, 'A3': 0, 'A3K': 0}
        files = changed = sk = 0
        for f in sorted(os.listdir(ind)):
            if not f.endswith('.lean'):
                continue
            c, s = do_file(os.path.join(ind, f), os.path.join(outd, f))
            files += 1
            changed += sum(c.values()) > 0
            sk += s
            for k in tot:
                tot[k] += c[k]
        print('fastify_pv3_v1 %s %s -> %s: %d files, %d rewritten (%s), %d already PV3, statements unchanged' % (a[0], ind, outd, files, changed, fmt(tot), sk))
        return
    if len(a) != 2:
        print(__doc__)
        sys.exit(1)
    c, sk = do_file(a[0], a[1])
    print('fastify_pv3_v1 %s -> %s: %s, %d already PV3, statements unchanged' % (a[0], a[1], fmt(c), sk))
    if sum(c.values()) == 0:
        sys.exit(2)
if __name__ == '__main__':
    main()
