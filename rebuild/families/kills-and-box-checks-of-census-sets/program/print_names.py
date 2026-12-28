"""print_names.py NAMES OUT : the texts of the modules in the file NAMES (one name a line), as print_files.py writes them, the tables read once.  End code 1 when a name is not here; all others are written."""
import os, sys
sys.dont_write_bytecode = True; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); import print_files as P


def main():
    names, out = sys.argv[1:3]; N = {l.split('\t')[0].strip() for l in open(names, encoding='utf-8')} - {''}; left = set(N); os.makedirs(out, exist_ok=True)
    for k in P.KINDS:
        for a in P.lines(k):
            x = 'HE2EQ.' + P.name_of(k, a)
            if x in left: P.save(x, P.text(k, a), out); left.discard(x)
    print('%d of %d texts' % (len(N) - len(left), len(N)))
    if left: sys.exit('%d names are not here, for instance %s' % (len(left), ' '.join(sorted(left)[:3])))


if __name__ == '__main__': main()
