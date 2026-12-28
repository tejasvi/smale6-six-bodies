#!/usr/bin/env python3
"""make_records.py LEAF OUT [PROCESSES]: makes the records of the start box of one leaf anew and writes OUT/<box>/: the index mr_<box>.json, the record p_<box>.json of the whole
box and the records c_*.json of the parts of the box where some of the 120 solutions need smaller tubes. LEAF = PMmrB<centre>x<half widths>r<root>
(also MPmr, PMmf, MPmf), or the name of the box, b_<centre>_<half widths>_r<root>, o for /, when it serves one leaf only.
The row of the box in data/records.xz (place and length in data/records.index.tsv) holds the index, the start points and, for each record, the kind tables and two
settings: how the continuation ran (C or numpy) and whether the processor had AVX-512. Records of machines without AVX-512 are repeated on every newer processor;
the others need a processor with AVX-512; on another one the program says so and ends with code 3."""
import concurrent.futures as cf
import hashlib, json, lzma, os, subprocess, sys
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__)); DATA = os.environ.get('RECORD_DATA') or os.path.join(HERE, '..', 'data')
MENU = 'T2v,T3rev,Sv,S2g,T3re,T2,S,T3ab,KillK,KillK2,T3ab2,T3res24,T2s24,Ss24,T3res40,T2s40,Ss40,KlowV,KlowV2,KE,KEr,KH,KHm,KS,KHs,KHsm'
NEW = dict(OPENBLAS_CORETYPE='SkylakeX')   # one kernel by name: the same digits on every processor with AVX-512
OLD = dict(OPENBLAS_CORETYPE='Haswell', NPY_DISABLE_CPU_FEATURES='X86_V4 AVX512_ICL AVX512_SPR')


def avx512():
    """whether this processor has AVX-512 (yes where that can not be read)"""
    try: return ' avx512f ' in open('/proc/cpuinfo').read()
    except OSError: return True


def row(name):
    q = [l.rstrip('\n').split('\t') for l in open(os.path.join(DATA, 'records.index.tsv'))]; q = [x for x in q if name in x[:2]]
    if len(q) != 1: sys.exit('%d rows for %s%s' % (len(q), name, ': ' + ' '.join(x[0] for x in q) if q else ''))
    with open(os.path.join(DATA, 'records.xz'), 'rb') as f:
        f.seek(int(q[0][2])); return q[0][0], q[0][1], json.loads(lzma.decompress(f.read(int(q[0][3]))))


def kind(lab, k):
    return os.path.join(HERE, 'kinds', '%s_%s.json' % (lab, k))


def record(R, name, r, box, folder, processes):
    sp = os.path.join(folder, 'start_' + name[2:]); out = os.path.join(folder, name)
    json.dump(dict(roots={str(R['root']): dict(U2=r['U2'])}, seeds=[dict(fam=f, cls=c, root=R['root'], z=z) for f, c, z in r['z']]), open(sp, 'w'))
    env = dict(os.environ, ROOTS=str(R['root']), KILLMENU=MENU, TRACK=r['track'], OMP_NUM_THREADS='1', OPENBLAS_NUM_THREADS='1', MKL_NUM_THREADS='1', NUMEXPR_NUM_THREADS='1', **(NEW if r['avx512'] else OLD))
    p = subprocess.run([sys.executable, '-I', '-B', os.path.join(HERE, 'run_tubes.py'), kind(R['lab'], 'U'), sp, '3', *box['c'], *box['h'], *map(str, R['degree']), str(R['torus']), str(processes), out]
                       + ['%s:%s:%s' % (k[0], k[0], kind(R['lab'], k)) for k in r['kinds']], env=env, capture_output=True, text=True)
    if p.returncode: sys.exit('%s: %s' % (name, p.stderr[-400:]))
    return name, hashlib.sha256(open(out, 'rb').read()).hexdigest()


def main():
    name, out = sys.argv[1:3]; n = int(sys.argv[3]) if len(sys.argv) > 3 else 2
    leaf, box, R = row(name)
    if any(r['avx512'] for r in R['records'].values()) and not avx512():   # its kernel would end every process here without a word
        print('%s: this leaf needs a processor with AVX-512, and this one has none (README.md: what does not repeat, and why).' % leaf); sys.exit(3)
    I = R['index']; folder = os.path.join(out, box); os.makedirs(folder, exist_ok=True)
    mark = os.path.join(folder, 'leaf.txt')
    if os.path.exists(mark) and open(mark).read().strip() != leaf: sys.exit('%s holds the records of %s already: 60 boxes serve a PM and an MP leaf, take another OUT' % (folder, open(mark).read().strip()))
    open(mark, 'w').write(leaf + '\n'); p = 'p_%s.json' % box; B = {p: I['box']}
    B.update({c['file']: c['box'] for c in I['children']})
    sums = dict([record(R, p, R['records'][p], B[p], folder, n)])
    with cf.ThreadPoolExecutor(n) as ex:
        sums.update(ex.map(lambda q: record(R, q, R['records'][q], B[q], folder, 1), [c['file'] for c in I['children']]))
    I['kinds'] = [dict(name=k[0], fam=k[0], json=kind(R['lab'], k), index='LXBMW'.index(k[0])) for k in R['records'][p]['kinds']] + [dict(name='LP1U', json=kind(R['lab'], 'U'), index=10)]
    I['parent'] = dict(I['parent'], file=p, sha256=sums[p])
    for c in I['children']: c['sha256'] = sums[c['file']]
    json.dump(I, open(os.path.join(folder, 'mr_%s.json' % box), 'w')); print('%s: %d records' % (box, len(sums)))


if __name__ == '__main__':
    main()
