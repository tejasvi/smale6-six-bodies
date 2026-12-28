"""make.py MODULE OUT: writes the Lean text of one leaf below OUT.
The certificate of the tube is read out of the text of its certificate module, which has to stand below OUT (or below data/certificates) already.
data/packages.tsv: package, package of the certificates, form of the text, number of the region, processor setting, largest number of pieces (for the form third: / largest number and depth of the pieces of its own search, 48/8 if not given), leaves. data/regions.tsv: number of the region, its half-spaces p <= q * m1^a m2^b m3^c as [p, q, [a, b, c]]."""
import sys, os, re, json, subprocess, tempfile
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); sys.set_int_max_str_digits(0)
WRITER = {'e1': 'bk_pc8leaf_v1.py', 'e3': 'bk_pc8leaf_v3.py', 'e4': 'bk_pc8leaf_v4.py', 'e5': 'bk_pc8leaf_v6.py', 'e6': 'bk_pc9leaf_v1.py', 'e7': 'bk_pc9leaf_v2.py', 'e9': 'bk_pc9leaf_v4.py', 'e11': 'co_pc9leaf_v2.py', 'e12': 'co_pc9leaf_v3.py'}
NOAVX = 'X86_V4 AVX512_ICL AVX512_SPR'
SETTING = {'x': {}, 'a': {'OPENBLAS_CORETYPE': 'SkylakeX'}, 'b': {'OPENBLAS_CORETYPE': 'SkylakeX', 'OPENBLAS_L2_SIZE': '2048'}, 'c': {'OPENBLAS_CORETYPE': 'Haswell', 'OPENBLAS_L2_SIZE': '512'},
           'd': {'OPENBLAS_CORETYPE': 'Haswell', 'OPENBLAS_L2_SIZE': '512', 'NPY_DISABLE_CPU_FEATURES': NOAVX}}


def certificate(text, name):
    """the lists of `cert` in namespace <name>: every list is one integer with fields of w bits; HPB1NK.unI w o n (nat_lit N): n fields minus o, HPB1NK.unL w n (nat_lit N): n fields"""
    a = text.index('\nnamespace %s\n' % name); b = text.index('\nend %s\n' % name, a); c = {}
    for l in text[a:b].split('\n'):
        m = re.fullmatch(r'  (\w+) := (.*)', l)
        if not m: continue
        k, v = m.groups()
        if v == '[]': c[k] = []; continue
        p = re.fullmatch(r'HPB1NK\.unI (\d+) (\d+) (\d+) \(nat_lit (\w+)\)', v); q = re.fullmatch(r'HPB1NK\.unL (\d+) (\d+) \(nat_lit (\w+)\)', v)
        if p: w, o, n = map(int, p.groups()[:3]); N = int(p.group(4), 0)
        elif q: w, n = map(int, q.groups()[:2]); o = 0; N = int(q.group(3), 0)
        elif re.fullmatch(r'-?\d+', v): c[k] = int(v); continue
        else: raise SystemExit('a line of the certificate that is not understood: %s := %s' % (k, v[:60]))
        c[k] = [((N >> (w * i)) & ((1 << w) - 1)) - o for i in range(n)]
    return c


def leaves(t):
    """L000:0-3,7 W012:5 -> the names L000T0 .. L000T3, L000T7, W012T5"""
    for g in t.split():
        m, r = g.split(':')
        for x in r.split(','):
            a, _, b = x.partition('-')
            for k in range(int(a), int(b or a) + 1): yield '%sT%d' % (m, k)


def wanting(edition, setting):
    """what this machine lacks for the last digits of the published files, or an empty word"""
    if edition == 'e1': return ''
    import numpy
    try:
        from numpy._core._multiarray_umath import __cpu_features__ as has
    except ImportError: has = {}
    w = [] if numpy.__version__ == '2.5.3' else ['numpy %s in place of 2.5.3' % numpy.__version__]
    if setting == 'x' and has and not has.get('AVX512F'): w.append('no AVX-512 on this processor')
    if setting == 'd' and has and not (has.get('AVX2') and has.get('FMA3')): w.append('no AVX2 on this processor')
    return ', '.join(w)


def write(module, cm, k, ver, text, form, region, setting, pieces, out, limit=None):
    """one leaf: the certificate T<k> of the module cm (its text is given, ver = 1 or 2) and the writer of this form, in a process of its own; True when the text was written"""
    ns = '%s.T%s' % (cm, k); c = certificate(text, ns); c.update(zero='-', node=0); os.makedirs(out, exist_ok=True); p = pieces.split('/') + ['48', '8']
    env = dict(os.environ, REGION=region, KINDS='EHPFDT', MAXP=p[0], TMAX='1e9', MAXP9=p[1], DMAX9=p[2], TMAX9='1e9', OMP_NUM_THREADS='1', OPENBLAS_NUM_THREADS='1', MKL_NUM_THREADS='1', **SETTING[setting])
    with tempfile.TemporaryDirectory() as t:
        open(t + '/c.jsonl', 'w').write(json.dumps(c) + '\n'); open(t + '/i.tsv', 'w').write('module\tk\tns\tzero\tnode\tline\tver\n%s\t%s\t%s\t-\t0\t0\t%d\n' % (cm, k, ns, ver)); open(t + '/l.txt', 'w').write(ns + '\n')
        q = subprocess.run([sys.executable, '-B', HERE + '/program/' + WRITER[form], t + '/c.jsonl', t + '/i.tsv', out, module.rpartition('.')[0], t + '/l.txt', t + '/t.tsv'], env=env, timeout=limit)
        return not q.returncode and '\tOK\t' in open(t + '/t.tsv').read()


def main(module, out):
    pack, _, leaf = module.rpartition('.'); m = re.fullmatch(r'([LW])(\d+)T(\d+)', leaf) or sys.exit('not a module of this family: ' + module); kind, num, k = m.groups()
    rows = [l.rstrip('\n').split('\t') for l in open(HERE + '/data/packages.tsv') if l.startswith(pack + '\t')] or sys.exit('no such package in data/packages.tsv: ' + pack)
    row = next((r for r in rows if leaf in set(leaves(r[6]))), None) or sys.exit('no such leaf in data/packages.tsv: ' + module)
    region = next(l.rstrip('\n').split('\t')[1] for l in open(HERE + '/data/regions.tsv') if l.startswith(row[3] + '\t'))
    cm = '%s.%s%s' % (row[1], 'V' if kind == 'W' else 'C', num); path = cm.replace('.', '/') + '.lean'
    src = next((p for p in (os.path.join(out, path), os.path.join(HERE, 'data/certificates', path)) if os.path.exists(p)), None) or sys.exit('the text of the certificate module %s has to stand at %s first' % (cm, os.path.join(out, path)))
    write(module, cm, k, 2 if kind == 'W' else 1, open(src, encoding='utf-8').read(), row[2], region, row[4], row[5], out) or sys.exit('no proof was found for ' + module)
    w = wanting(row[2], row[4])
    if w: print('%s is written, but the last digits of some numbers can differ from the published text: %s' % (module, w)); sys.exit(3)


if __name__ == '__main__': main(sys.argv[1], sys.argv[2])
