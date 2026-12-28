"""make.py MODULE OUT: writes the Lean texts of the leaf to which MODULE belongs (the leaf itself, and where it has more than four pieces its base module ..B and the piece modules ..P0, ..P1, ..) below OUT.
make.py @LIST OUT LANES: the same for every module of a list, every leaf in a process of its own (the arithmetic keeps what it has computed).
The certificate of the tube is read out of the text of its certificate module (package with C in place of the last letter T, module C<n> or V<n>, namespace T<k>): OUT/<package>/<module>.lean, or the same path below data/certificates."""
import sys, os, re
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); sys.path.insert(0, HERE + '/program'); sys.dont_write_bytecode = True; sys.set_int_max_str_digits(0)
import same_digits
import write_tube as W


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
        elif re.fullmatch(r'\[[-\d, ]*\]', v): c[k] = [int(x) for x in v[1:-1].split(',')]; continue
        else: raise SystemExit('a line of the certificate that is not understood: %s := %s' % (k, v[:60]))
        c[k] = [((N >> (w * i)) & ((1 << w) - 1)) - o for i in range(n)]
    return c


def leaf_of(module):
    m = re.fullmatch(r'(BKX[A-Z]\d+P\d+)T\.([HG])(\d+)T(\d+)(?:B|P\d+)?', module) or sys.exit('not a module of this family: ' + module)
    return m.groups()


def one(job):
    (pack, kind, num, k), out = job; second = kind == 'G'; cm = '%sC.%s%s' % (pack, 'V' if second else 'C', num); path = cm.replace('.', '/') + '.lean'
    src = next((p for p in (os.path.join(out, path), os.path.join(HERE, 'data/certificates', path)) if os.path.exists(p)), None) or sys.exit('the text of the certificate module %s has to stand at %s first' % (cm, os.path.join(out, path)))
    ns = '%s.T%s' % (cm, k); W.write_leaf(certificate(open(src, encoding='utf-8').read(), ns), ns, cm, second, k, ns + ('.cert.toNKCert' if second else '.cert'), pack + 'T', out)


def told(job):
    """one(job) in a list: the sentence with which it gives up, or nothing (a process of a pool that ends by itself never answers, and the list would wait for it)"""
    try: one(job)
    except SystemExit as e: return str(e)


if __name__ == '__main__':
    what, out = sys.argv[1], sys.argv[2]; os.makedirs(out, exist_ok=True)
    if what.startswith('@'):
        import multiprocessing as mp
        J = [(x, out) for x in sorted({leaf_of(l.strip()) for l in open(what[1:]) if l.strip()})]
        with mp.get_context('fork').Pool(int(sys.argv[3]) if len(sys.argv) > 3 else 1, maxtasksperchild=1) as pool:
            said = sorted(x for x in pool.imap_unordered(told, J, 1) if x)
        if said: sys.exit('\n'.join(said))
    else:
        one((leaf_of(what), out))
        if not os.path.exists(os.path.join(out, what.replace('.', '/') + '.lean')): sys.exit('%s was not written: the leaf has fewer pieces' % what)
