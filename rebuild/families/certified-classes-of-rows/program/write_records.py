"""write_records.py DATA TUBES NAME OUT: the text of the module S0SP.NAME into OUT/S0SP/<NAME with / for .>.lean.
write_records.py DATA TUBES @FILE OUT LANES: all modules named in FILE, LANES tables side by side.
DATA holds index.tsv (module, table) and the tables classes_<number>.tsv.xz (records.py says what a line is); TUBES is the compiled tubes.cpp, or the word python (then tubes.py does the same work)."""
import lzma, os, sys
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import records as R
def tables(fn, names):
    """the lines of the named modules of one table, module by module"""
    L = []
    with lzma.open(fn, 'rt', encoding='utf-8') as g:
        for l in g:
            if l[0] == 'M':
                if L: yield L; names = names - {L[0][1]}; L = []
                if not names: return
                if l.split('\t')[1] not in names: continue
                L = [l.rstrip('\n').split('\t')]
            elif L: L.append(l.rstrip('\n').split('\t'))
    if L: yield L
def write(a):
    data, exe, table, names, out = a; T = __import__('tubes').Tubes() if exe == 'python' else R.Tubes(exe); n = 0
    for L in tables('%s/%s.tsv.xz' % (data, table), names):
        fn = '%s/S0SP/%s.lean' % (out, L[0][1].replace('.', '/')); os.makedirs(os.path.dirname(fn), exist_ok=True); n += 1
        with open(fn, 'w', encoding='utf-8', newline='\n') as g: g.write(R.join(L, T))
    if n != len(names): raise SystemExit('%s: %d of %d modules found' % (table, n, len(names)))
def main():
    data, exe, name, out = sys.argv[1:5]; at = dict(l.rstrip('\n').split('\t') for l in open(data + '/index.tsv'))
    if name[0] != '@': return write((data, exe, at[name], {name}, out))
    import multiprocessing
    J = {}
    for l in open(name[1:]):
        n = l.strip()[5:] if l.startswith('S0SP.') else l.strip()
        if n: J.setdefault((at[n], hash(n) % 4 if exe == 'python' else 0), set()).add(n)
    with multiprocessing.Pool(int(sys.argv[5])) as p:
        for _ in p.imap_unordered(write, [(data, exe, t, s, out) for (t, _), s in sorted(J.items())]): pass
if __name__ == '__main__': main()
