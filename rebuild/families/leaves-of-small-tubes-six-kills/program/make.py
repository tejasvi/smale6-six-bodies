"""make.py MODULE OUT: writes the Lean texts of the leaf to which MODULE belongs (its root module ..B, its parts ..Q0, ..Q1, .. and the leaf itself) below OUT.
The certificate of the tube is read out of the text of its certificate module (package with C in place of the last letter, module C<n> or V<n>, namespace T<k>): OUT/<package>/<module>.lean,
or the same path below data/certificates. data/packages.tsv tells for every package which form of the text it has, the degree of its root cubes and the largest number of cells in a part."""
import sys, os, re, json, shutil, subprocess, tempfile
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); sys.set_int_max_str_digits(0)


def number(t):
    return int(t, 16) if t.startswith('0x') else int(t)


def certificate(text, name):
    """the lists of `cert` in namespace <name>: every list is one integer with fields of w bits; HPB1NK.unI w o n (nat_lit N): n fields minus o, HPB1NK.unL w n (nat_lit N): n fields"""
    a = text.index('\nnamespace %s\n' % name); b = text.index('\nend %s\n' % name, a); c = {}
    for l in text[a:b].split('\n'):
        m = re.fullmatch(r'  (\w+) := (.*)', l)
        if not m: continue
        k, v = m.groups()
        if v == '[]': c[k] = []; continue
        p = re.fullmatch(r'HPB1NK\.unI (\d+) (\d+) (\d+) \(nat_lit (\w+)\)', v); q = re.fullmatch(r'HPB1NK\.unL (\d+) (\d+) \(nat_lit (\w+)\)', v)
        if p: w, o, n = map(int, p.groups()[:3]); N = number(p.group(4))
        elif q: w, n = map(int, q.groups()[:2]); o = 0; N = number(q.group(3))
        elif re.fullmatch(r'-?\d+', v): c[k] = int(v); continue
        else: raise SystemExit('a line of the certificate that is not understood: %s := %s' % (k, v[:60]))
        c[k] = [((N >> (w * i)) & ((1 << w) - 1)) - o for i in range(n)]
    return c


def main(module, out):
    m = re.fullmatch(r'(\w+)([YZV])\.([HG])(\d+)T(\d+)(?:B|Q\d+)?', module) or sys.exit('not a module of this family: ' + module)
    pack, letter, kind, num, k = m.groups(); name = pack + letter; cm = '%sC.%s%s' % (pack, 'C' if kind == 'H' else 'V', num); path = cm.replace('.', '/') + '.lean'
    row = next((l.rstrip('\n').split('\t') for l in open(HERE + '/data/packages.tsv') if l.startswith(name + '\t')), None) or sys.exit('no such package in data/packages.tsv: ' + name)
    leaf = '%s%sT%s' % (kind, num, k)
    if leaf not in [x.split(':')[0] for x in row[4].split()]: sys.exit('no such leaf in data/packages.tsv: %s.%s' % (name, leaf))
    src = next((p for p in (os.path.join(out, path), os.path.join(HERE, 'data/certificates', path)) if os.path.exists(p)), None) or sys.exit('the text of the certificate module %s has to stand at %s first' % (cm, os.path.join(out, path)))
    ns = '%s.T%s' % (cm, k); c = certificate(open(src, encoding='utf-8').read(), ns); c['node'] = 0; os.makedirs(out, exist_ok=True)
    env = dict(os.environ, HDEG=row[2], KT=row[2], PART=row[3]); env.setdefault('OMP_NUM_THREADS', '1'); env.setdefault('OPENBLAS_NUM_THREADS', '1')
    env.update(OPENBLAS_CORETYPE='Haswell', NPY_DISABLE_CPU_FEATURES='X86_V4 AVX512_ICL AVX512_SPR')   # the same kernels of the linear algebra library on every processor with AVX2: a last digit can hang on them
    with tempfile.TemporaryDirectory() as t:
        open(t + '/c.jsonl', 'w').write(json.dumps(c) + '\n'); open(t + '/i.tsv', 'w').write('ns\tmodule\tline\tver\tzero\tnode\n%s\t%s\t0\t%d\t-\t0\n' % (ns, cm, 2 if kind == 'G' else 1))
        q = subprocess.run([sys.executable, '-B', HERE + '/program/write_%s.py' % row[1], t + '/c.jsonl', t + '/i.tsv', t + '/out', name, 'ALL', t + '/t.tsv', '14', '16384'], env=env)
        if q.returncode: sys.exit('the writer ended with a fault, see above')
        if '\tOK\t' not in open(t + '/t.tsv').read(): sys.exit('no tree was found for ' + module)
        for d, _, files in os.walk(t + '/out'):
            to = os.path.join(out, os.path.relpath(d, t + '/out')); os.makedirs(to, exist_ok=True)
            for f in files: part = os.path.join(to, '.%s.part%d' % (f, os.getpid())); shutil.copyfile(os.path.join(d, f), part); os.replace(part, os.path.join(to, f))   # in one step: other calls may write or read the same file at this moment
    if not os.path.exists(os.path.join(out, module.replace('.', '/') + '.lean')): sys.exit('%s was not written: the tree has fewer parts' % module)


main(sys.argv[1], sys.argv[2])
