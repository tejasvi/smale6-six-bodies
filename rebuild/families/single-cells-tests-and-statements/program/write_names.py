"""write_names.py DATA NAMES OUT LANES : the Lean texts of the modules in the file NAMES (one name a line), as write_texts.py writes them; every data file is read once.
End code 1 when a name is not here; all others are written."""
import sys, os, json, collections, multiprocessing
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); import write_texts as W


def one(a):
    """the wanted texts of one data file; which names it wrote"""
    path, want, out = a; want = set(want); done = []
    for t, names, C in W.blocks(path):
        parts = W.PLACE.split(t)
        for i, m in enumerate(names):
            if m in want: W.write(out, m, W.fill(parts, m, [q[i] for q in C])); done.append(m)
    return done


def main():
    data, names, out, lanes = sys.argv[1:5]; N = {l.split('\t')[0].strip() for l in open(names, encoding='utf-8')} - {''}; idx = json.load(open(data + '/index.json')); J = collections.defaultdict(list); os.makedirs(out, exist_ok=True)
    for m in N:
        if W.package(m) in idx: J[idx[W.package(m)]].append(m)
    J = sorted(((data + '/' + f, z, out) for f, z in J.items()), key=lambda a: -os.path.getsize(a[0]))
    if int(lanes) > 1 and len(J) > 1:
        with multiprocessing.Pool(min(int(lanes), len(J))) as P: done = P.map(one, J, chunksize=1)
    else: done = list(map(one, J))
    left = sorted(N.difference(*done)); print('%d of %d files written' % (len(N) - len(left), len(N)))
    if left: sys.exit('%d names are not here, for instance %s' % (len(left), ' '.join(left[:3])))


if __name__ == '__main__': main()
