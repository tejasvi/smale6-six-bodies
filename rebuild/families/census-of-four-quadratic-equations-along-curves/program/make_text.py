"""make_text.py: writes the Lean texts of the package CN1CAP.
  make_text.py MODULE OUT          one text, OUT/<path of the module>.lean
  make_text.py --all OUT [N]       all texts, N processes side by side (else one for each processor)
  make_text.py --sums [N]          writes nothing, prints one line a text: module TAB SHA-256

data/certificates.tsv, one line a certificate, fields separated by TAB:
  name (behind CN1CAP.; its part C.. is the class)   kind of the processor on which it was made (a, b, c: see steps.py)   degree of the series (4 or 6)
  the box in units of 2^-40, three lower ends and three upper ends
data/small_texts.zst: all other texts, each behind one line: module TAB length in bytes."""
import hashlib, os, subprocess, sys
HERE = os.path.dirname(os.path.abspath(__file__)); DATA = os.path.join(os.path.dirname(HERE), 'data'); sys.path.insert(0, HERE)
# switches of the search: which kinds of certificates it may write, no exclusion by the lengths alone, and the factors for the radii (a smaller one for a solution at which g may be zero)
SWITCHES = {'GEN_ALLOW_ESCL': '1', 'GEN_ALLOW_ESCP': '1', 'GEN_ALLOW_ESCK': '1', 'TE_NORKILL': '1', 'TE_RFAC': '4', 'TE_RFAC_ESC': '1.2', 'OPENBLAS_NUM_THREADS': '1', 'OMP_NUM_THREADS': '1'}


def table():
    with open(os.path.join(DATA, 'certificates.tsv')) as f:
        return [l.rstrip('\n').split('\t') for l in f]


def small():
    """(module, text) of every stored text"""
    b = subprocess.run(['zstd', '-dcq', '--long=27', os.path.join(DATA, 'small_texts.zst')], stdout=subprocess.PIPE, check=True).stdout; at = 0
    while at < len(b):
        end = b.index(b'\n', at); name, n = b[at:end].split(b'\t'); at = end + 1 + int(n)
        yield name.decode(), b[end + 1:at]


def certificates(rows):
    """(module, text) of certificates that were all made on one kind of processor"""
    os.environ.update(SWITCHES, CERTIFICATE_SETTING=rows[0][1])       # steps.py reads the kind when it is loaded
    import warnings
    warnings.filterwarnings('ignore')
    import leaf_j
    for name, kind, degree, *ends in rows:
        assert kind == rows[0][1]
        module, box = 'CN1CAP.' + name, [int(x) << 40 for x in ends]
        imports, body, _ = leaf_j.emit_core(module, name.split('.')[1][1:], box[:3], box[3:], int(degree), 2, 0, 3, 3)
        yield module, '\n'.join(imports + [''] + leaf_j.HEADER + body).encode()


def give(module, text, out):
    if out == '-':
        print(module, hashlib.sha256(text).hexdigest(), sep='\t', flush=True)
        return
    f = os.path.join(out, module.replace('.', '/') + '.lean'); os.makedirs(os.path.dirname(f), exist_ok=True)
    with open(f, 'wb') as h:
        h.write(text)


def every(out, n):
    """N processes; each takes certificates of one kind"""
    rows = table(); jobs = []
    for kind in sorted({r[1] for r in rows}):
        m = sum(r[1] == kind for r in rows); parts = max(1, round(4 * n * m / len(rows))); jobs += [(kind, str(k), str(parts)) for k in range(parts)]
    for module, text in small():
        give(module, text, out)
    sys.stdout.flush(); running, bad = [], 0
    while jobs or running:
        while jobs and len(running) < n:
            running.append(subprocess.Popen([sys.executable, '-B', os.path.abspath(__file__), '--part', out, *jobs.pop()]))
        running[0].wait(); bad += running[0].returncode != 0; running.pop(0)
    return 1 if bad else 0


def main(a):
    if a[0] == '--part':
        rows = [r for r in table() if r[1] == a[2]][int(a[3])::int(a[4])]
        for module, text in certificates(rows) if rows else ():
            give(module, text, a[1])
        return 0
    if a[0] in ('--all', '--sums'):
        out = a.pop(1) if a[0] == '--all' else '-'
        return every(out, int(a[1]) if len(a) > 1 else os.cpu_count())
    module, out = a; rows = [r for r in table() if 'CN1CAP.' + r[0] == module]
    for m, text in certificates(rows) if rows else (x for x in small() if x[0] == module):
        give(m, text, out)
        return 0
    print('not a module of this folder:', module, file=sys.stderr)
    return 1


if __name__ == '__main__':
    if len(sys.argv) < 2 or (sys.argv[1][:2] != '--' and len(sys.argv) != 3):
        sys.exit(__doc__)
    sys.exit(main(sys.argv[1:]))
