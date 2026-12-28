import os, re, sys

NS = re.compile(r'^namespace (MMU\.\S+)')
VT = re.compile(r'^theorem (\w+)_c : PTMQ\.(wchk\w*) ')
ST = re.compile(r'PTMQ\.S_tube (⟨[^⟩]*⟩ \S+ \S+ )([\w.]+)_c\b')

def write(p, old, new):
    if new == old:
        return 0
    if not os.path.exists(p + '_old'):
        open(p + '_old.part', 'w').write(old); os.replace(p + '_old.part', p + '_old')
    open(p + '.part', 'w').write(new); os.replace(p + '.part', p)
    return 1

def imp(t, m):
    return t if re.search(r'^import ' + re.escape(m) + r'$', t, re.M) else 'import ' + m + '\n' + t

def main(d, tag):
    names = sorted(f for f in os.listdir(d) if re.fullmatch('MMU_' + re.escape(tag) + r'_[VS]\d+\.lean', f))
    form, nv, ns_, nc, nw = {}, 0, 0, 0, 0
    for f in names:
        if '_V' not in f[len(tag) + 4:]:
            continue
        p = os.path.join(d, f); t = open(p).read()
        if not os.path.exists(p[:-5] + '.ok') and re.search(r'^theorem \w+_c : PTMQ\.wchkS ', t, re.M):
            new = imp(re.sub(r'^(theorem \w+_c : )PTMQ\.wchkS ', r'\1PTMQ.wchkQ ', t, flags=re.M), 'GBC146C1BT.WQdefV1')
            nv += write(p, t, new); t = new
        ns = ''
        for l in t.split('\n'):
            m = NS.match(l)
            if m:
                ns = m.group(1); continue
            m = VT.match(l)
            if m:
                form[ns + '.' + m.group(1)] = m.group(2)
    for f in names:
        if '_S' not in f[len(tag) + 4:]:
            continue
        p = os.path.join(d, f)
        if os.path.exists(p[:-5] + '.ok'):
            continue
        t = open(p).read(); out, ns, k = [], '', 0

        def sub(m):
            nonlocal k
            n = m.group(2)
            if form.get(ns + '.' + n, form.get(n)) != 'wchkQ':
                return m.group(0)
            k += 1
            return 'GBC146C1BT.WQ.S_tubeQ ' + m.group(1) + n + '_c'
        for l in t.split('\n'):
            m = NS.match(l)
            if m:
                ns = m.group(1)
            elif 'PTMQ.S_tube ' in l:
                l = ST.sub(sub, l)
            out.append(l)
        new = '\n'.join(out); w = new.count('GBC146C1BT.WW.S_tubeW ')
        new = new.replace('GBC146C1BT.WW.S_tubeW ', 'GBC146C1BT.WQW.S_tubeQW ')
        if k + w:
            new = imp(new, 'GBC146C1BT.WQuickV1')
        ns_ += write(p, t, new); nc += k; nw += w
    print(f'CONVQ {tag}: V modules changed {nv}, S modules changed {ns_} (classes {nc}, wide {nw})')

if __name__ == '__main__':
    main(sys.argv[1], sys.argv[2])
