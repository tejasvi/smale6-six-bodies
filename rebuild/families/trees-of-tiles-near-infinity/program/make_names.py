"""make_names.py DATA NAMES OUT WORKERS     writes the Lean texts of all modules in the file NAMES (one name a line), as make_file.py writes them; every package is read once.
End code 1 when a name is not here or a text has other last digits than the published sum; all others are written."""
import json
import os
import sys

import make_file as M


def one(job):
    try:
        M.write(job[0], *M.text_of(job[1]))
    except SystemExit as x:
        return str(x)


def main():
    data, names, out, workers = sys.argv[1:5]
    with open(names, encoding='utf-8') as f:
        wanted = {line.split('\t')[0].strip() for line in f} - {''}
    left, jobs = set(wanted), []
    for line in M.lines(os.path.join(data, 'other.xz')):
        module, text = json.loads(line)
        if module in wanted:
            M.write(out, module, text)
            left.discard(module)
    for package in sorted({M.package(m) for m in left}):
        path = os.path.join(data, 'trees', package + '.xz')
        if os.path.exists(path):
            for line in M.lines(path):
                module = line.partition('\t')[0]
                if module in left:
                    left.discard(module)
                    jobs.append((out, line))
    if int(workers) > 1 and len(jobs) > 1:
        import multiprocessing
        with multiprocessing.Pool(min(int(workers), len(jobs))) as pool:
            bad = [x for x in pool.imap_unordered(one, jobs, chunksize=4) if x]
    else:
        bad = [x for x in map(one, jobs) if x]
    bad += ['no such module: ' + m for m in sorted(left)]
    print('%d of %d files written' % (len(wanted) - len(bad), len(wanted)))
    if bad:
        raise SystemExit('%d are missing, for instance %s' % (len(bad), bad[0]))


if __name__ == '__main__':
    main()
