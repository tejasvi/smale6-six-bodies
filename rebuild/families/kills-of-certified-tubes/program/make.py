"""make.py MODULE OUT: writes the Lean text of the module of kills MODULE (LBHCK6.<zero>K<j>) below OUT.   make.py @LIST OUT LANES: the same for every module of a list, each in a process of its own.
The certificates of the tubes are read out of the text of the certificate module LBHCRB.<zero>C<j>: OUT/LBHCRB/<zero>C<j>.lean, or the same path below data/certificates.
data/kills.tsv.gz: module, edition, tag, numbers of the tubes."""
import sys, os, re, gzip
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); sys.path.insert(0, HERE + '/program'); sys.dont_write_bytecode = True; sys.set_int_max_str_digits(0)


def table():
    return {l[0]: (int(l[1]), l[2], [int(x) for x in l[3].split(',')]) for l in (x.rstrip('\n').split('\t') for x in gzip.open(HERE + '/data/kills.tsv.gz', 'rt')) if len(l) == 4}


def certificates(text):
    """number of the tube -> fields of its certificate, as they stand in the text"""
    R = {}
    for m in re.finditer(r'\nnamespace (\S+)\.n(\d+)\n(.*?)\ntheorem cert_ok', text, re.S):
        c = {}
        for l in m.group(3).split('\n'):
            q = re.fullmatch(r'  (\w+) := (.*)', l)
            if q: v = q.group(2); c[q.group(1)] = [] if v == '[]' else [int(x) for x in v[1:-1].split(',')] if v.startswith('[') else int(v)
        R[int(m.group(2))] = c
    return R


def one(job):
    module, (edition, tag, nodes), out = job
    import write_kills as W
    cmod = re.sub(r'^LBHCK6\.(\w+)K(\d+)$', r'LBHCRB.\1C\2', module); path = cmod.replace('.', '/') + '.lean'
    src = next((p for p in (os.path.join(out, path), os.path.join(HERE, 'data/certificates', path)) if os.path.exists(p)), None)
    if src is None: raise SystemExit('the text of the certificate module %s has to stand at %s first' % (cmod, os.path.join(out, path)))
    s = W.text(module, cmod, edition, tag, nodes, certificates(open(src, encoding='utf-8').read())); p = os.path.join(out, module.replace('.', '/') + '.lean'); os.makedirs(os.path.dirname(p), exist_ok=True)
    with open(p + '.part', 'w', encoding='utf-8') as f: f.write(s)
    os.replace(p + '.part', p); return module


def told(job):
    """one(job) in a list: the sentence with which it gives up, or nothing (a process of a pool that ends by itself never answers, and the list would wait for it)"""
    try: one(job)
    except SystemExit as e: return str(e)


if __name__ == '__main__':
    what, out = sys.argv[1], sys.argv[2]; T = table(); os.makedirs(out, exist_ok=True); L = [l.strip() for l in open(what[1:]) if l.strip()] if what.startswith('@') else [what]
    for m in L:
        if m not in T: sys.exit('not a module of this folder: ' + m)
    if len(L) == 1: one((L[0], T[L[0]], out))
    else:
        import multiprocessing as mp
        with mp.get_context('fork').Pool(int(sys.argv[3]) if len(sys.argv) > 3 else 1, maxtasksperchild=1) as pool:
            said = sorted(x for x in pool.imap_unordered(told, [(m, T[m], out) for m in L], 1) if x)
        if said: sys.exit('\n'.join(said))
