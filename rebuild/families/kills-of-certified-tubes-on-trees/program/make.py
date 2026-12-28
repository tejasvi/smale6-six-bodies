"""make.py MODULE OUT: writes the Lean text of the module of kills MODULE (LBHPT.<tree>.KS<zero>C<k>.B0000) below OUT.   make.py @LIST OUT LANES: the same for every module of a list, each in a process of its own.
The certificates of the tubes are read out of the text of the certificate module LBHPT.<tree>.<zero>C<k>: OUT/LBHPT/<tree>/<zero>C<k>.lean, or the same path below data/certificates.
data/kills.tsv.gz: tree, <zero>C<k>, numbers of the tubes, and the first 16 digits of the SHA-256 of the published text of the module of kills and of the certificate module; a sixth field where a tube may be cut into more than 64 pieces.
Code 0: the published text was written. Code 3: a text was written, but not the published one. Code 1: no text (the certificate module does not stand there)."""
import gzip, hashlib, os, re, sys
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); sys.path.insert(0, HERE + '/program'); sys.dont_write_bytecode = True; sys.set_int_max_str_digits(0)


def table():
    return {'LBHPT.%s.KS%s.B0000' % (l[0], l[1]): ('LBHPT.%s.%s' % (l[0], l[1]), [int(x) for x in l[2].split(',')], l[3], l[4], int(l[5]) if len(l) > 5 else 64) for l in (x.rstrip('\n').split('\t') for x in gzip.open(HERE + '/data/kills.tsv.gz', 'rt')) if len(l) > 4}


def certificates(text):
    """number of the tube -> namespace and fields of its certificate, as they stand in the text"""
    R = {}
    for m in re.finditer(r'\nnamespace (\S+\.n(\d+))\n(.*?)\ntheorem cert_ok', text, re.S):
        c = {}
        for l in m.group(3).split('\n'):
            q = re.fullmatch(r'  (\w+) := (.*)', l)
            if q: v = q.group(2); c[q.group(1)] = [] if v == '[]' else [int(x) for x in v[1:-1].split(',')] if v.startswith('[') else int(v)
        R[int(m.group(2))] = (m.group(1), c)
    return R


def digits(b): return hashlib.sha256(b).hexdigest()[:16]


def one(job):
    """writes one text; gives (code, sentence)"""
    module, (cmod, nodes, published, published_c, most), out = job
    import write_kills as W
    path = cmod.replace('.', '/') + '.lean'; src = next((p for p in (os.path.join(out, path), os.path.join(HERE, 'data/certificates', path)) if os.path.exists(p)), None)
    if src is None: return 1, 'the text of the certificate module %s has to stand at %s first' % (cmod, os.path.join(out, path))
    c = open(src, 'rb').read(); why = '' if digits(c) == published_c else ' (the text of the certificate module %s that stands at %s is not the published one)' % (cmod, src)
    try: s = W.text(module, cmod, nodes, certificates(c.decode('utf-8')), most).encode('utf-8')
    except (SystemExit, AssertionError, KeyError) as e: return 1, '%s: no text%s: %s' % (module, why, e or type(e).__name__)
    p = os.path.join(out, module.replace('.', '/') + '.lean'); os.makedirs(os.path.dirname(p), exist_ok=True); t = '%s.part%d' % (p, os.getpid())
    with open(t, 'wb') as f: f.write(s)
    os.replace(t, p); return (0, '') if digits(s) == published else (3, '%s: another text than the published one%s' % (module, why))      # the file comes whole or not at all


if __name__ == '__main__':
    if len(sys.argv) < 3: sys.exit(__doc__)
    what, out = sys.argv[1], sys.argv[2]; T = table(); os.makedirs(out, exist_ok=True); L = [l.strip() for l in open(what[1:]) if l.strip()] if what.startswith('@') else [what]
    for m in L:
        if m not in T: sys.exit('not a module of this folder: ' + m)
    J = [(m, T[m], out) for m in L]
    if len(J) == 1: R = [one(J[0])]
    else:
        import multiprocessing as mp
        with mp.get_context('fork').Pool(int(sys.argv[3]) if len(sys.argv) > 3 else 1, maxtasksperchild=1) as pool: R = list(pool.imap_unordered(one, J, 1))
    for code, sentence in sorted(R):
        if code: print(sentence, file=sys.stderr)
    codes = {code for code, _ in R}; sys.exit(1 if 1 in codes else 3 if 3 in codes else 0)
