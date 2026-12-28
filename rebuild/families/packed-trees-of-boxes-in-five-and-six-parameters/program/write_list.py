"""write_list.py NAMES OUT LANES: writes the Lean texts of the modules named in the file NAMES, one a line, to OUT, with LANES processes. Every text is compared with its published sum; the end code is 3 when one differs."""
import collections, os, re, sys
from concurrent.futures import ProcessPoolExecutor
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); import write_files as W


def job(task): out, chart, files = task; return W.put(out, W.Chart(W.CHARTS[chart]), files, True)


def main(names, out, lanes='1'):
    G = collections.defaultdict(set)
    for line in open(names):
        m = line.strip(); q = re.fullmatch(r'(.*)M(0|[1-9][0-9]*)', m)
        if not m: continue
        if not q or q.group(1) not in W.CHARTS or int(q.group(2)) >= int(W.CHARTS[q.group(1)][1]): sys.exit('no module of this folder: ' + m)
        G[q.group(1)].add(int(q.group(2)))
    T = [(out, c, f[i:i + 250]) for c, f in sorted((c, sorted(s)) for c, s in G.items()) for i in range(0, len(f), 250)]
    with ProcessPoolExecutor(max(1, min(int(lanes), len(T) or 1))) as p: bad = sum(p.map(job, T))
    sys.exit(3 if bad else 0)


if __name__ == '__main__': main(*sys.argv[1:])
