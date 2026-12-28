"""write_names.py NAMES OUT LANES : the texts of the modules in the file NAMES (one name a line), as write.py writes them.
End code 1 when a name is not here, or when the text of a tube is missing below OUT (INPUTS.tsv); all others are written."""
import multiprocessing, os, sys
sys.dont_write_bytecode = True; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); import write as W


def one(a):
    m, n, out = a
    try: W.save(m, W.write(m, n, out), out)
    except W.Missing as x: return '%s: %s' % (m, x)


def main():
    names, out, lanes = sys.argv[1], sys.argv[2], int(sys.argv[3]); N = {l.split('\t')[0].strip() for l in open(names, encoding='utf-8')} - {''}; I = W.index(); J = [(m, k, out) for m, k in I.items() if m in N]; os.makedirs(out, exist_ok=True); bad = ['%s is not one of the %d modules of this folder' % (m, len(I)) for m in sorted(N - set(I))]
    if J:
        with multiprocessing.Pool(min(lanes, len(J)), W.C.start, (os.environ['NUMBERS'],)) as P: bad += [x for x in P.imap_unordered(one, J) if x]
    print('%d of %d texts' % (len(N) - len(bad), len(N)))
    if bad: sys.exit('%d are missing, for instance %s' % (len(bad), bad[0]))


if __name__ == '__main__': main()
