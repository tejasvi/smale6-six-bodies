pass
import os, sys

def cut(mods, w, k, rmax):
    packs, cur, n = [], [], 0
    for m in mods:
        if cur and (len(cur) >= k or n + w[m] > rmax): packs.append(cur); cur = []; n = 0
        cur.append(m); n += w[m]
    if cur: packs.append(cur)
    return packs

def main():
    d, cell, k = sys.argv[1], sys.argv[2], int(sys.argv[3]); rmax = int(sys.argv[4]) if len(sys.argv) > 4 else 24
    src = os.path.join(d, 'src'); pk = os.path.join(src, 'PKU5')
    mods = [m.strip() for m in open(os.path.join(src, 'C%s_MODS.txt' % cell)) if m.strip()]
    rows = [l.rstrip('\n').split('\t') for l in open(os.path.join(src, 'C%s_ROWS.tsv' % cell))]
    assert rows[0][22] == 'data_module', rows[0]
    w = {}
    for r in rows[1:]: w[r[22]] = w.get(r[22], 0) + 1
    assert len(set(mods)) == len(mods) and set(w) == set(mods), 'ROWS and MODS name different leaf modules'
    packs = cut(mods, w, k, rmax); assert [m for g in packs for m in g] == mods
    pmap, pnames = {}, []
    for n, grp in enumerate(packs, 1):
        pn = 'PKU5.C%sP%d' % (cell, n); pnames.append(pn); imps, opts, bodies = [], [], []
        for m in grp:
            pmap[m] = pn
            lines = open(os.path.join(pk, m.split('.', 1)[1] + '.lean')).read().split('\n')
            i = 0
            while i < len(lines) and (lines[i].startswith('import ') or not lines[i].strip()):
                if lines[i].startswith('import ') and lines[i] not in imps: imps.append(lines[i])
                i += 1
            while i < len(lines) and (lines[i].startswith('set_option ') or not lines[i].strip()):
                if lines[i].startswith('set_option ') and lines[i] not in opts: opts.append(lines[i])
                i += 1
            body = '\n'.join(lines[i:]).rstrip('\n')
            assert ('namespace %s' % m) in body and body.endswith('end %s' % m), (m, body[-80:])
            bodies.append(body)
        txt = '\n'.join(imps) + '\n\n' + '\n'.join(opts) + '\n\n/-! pack `%s` (c5Farm3, tools/c5p5_pack_v2.py): %d leaf modules of cell %s, each in its own namespace unchanged: %s -/\n\n' % (pn, len(grp), cell, ' '.join(grp)) + '\n\n'.join(bodies) + '\n'
        open(os.path.join(pk, pn.split('.', 1)[1] + '.lean'), 'w').write(txt)
    rec = os.path.join(pk, 'C%sRec.lean' % cell); L = open(rec).read().split('\n'); out, seen = [], set()
    for l in L:
        if l.startswith('import ') and l[7:].strip() in pmap:
            p = pmap[l[7:].strip()]
            if p not in seen: seen.add(p); out.append('import ' + p)
        else: out.append(l)
    open(rec + '.new', 'w').write('\n'.join(out)); os.replace(rec + '.new', rec)
    for r in rows[1:]: r[22] = pmap[r[22]]
    open(os.path.join(src, 'C%s_ROWS.tsv' % cell), 'w').write('\n'.join('\t'.join(r) for r in rows) + '\n')
    open(os.path.join(src, 'C%s_PACKMAP.tsv' % cell), 'w').write(''.join('%s\t%s\n' % (m, pmap[m]) for m in mods))
    os.makedirs(os.path.join(src, 'leafsrc'), exist_ok=True)
    for m in mods: os.replace(os.path.join(pk, m.split('.', 1)[1] + '.lean'), os.path.join(src, 'leafsrc', m.split('.', 1)[1] + '.lean'))
    open(os.path.join(src, 'C%s_PMODS.txt' % cell), 'w').write('\n'.join(pnames) + '\n')
    rec_n = [sum(w[m] for m in g) for g in packs]
    print('PACKED cell %s: %d leaf modules -> %d packs of at most %d leaves / %d records (largest pack %d records)' % (cell, len(mods), len(pnames), k, rmax, max(rec_n)))

if __name__ == '__main__': main()
