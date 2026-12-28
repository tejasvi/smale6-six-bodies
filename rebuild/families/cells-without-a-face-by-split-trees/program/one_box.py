"""one_box.py TABLE MODULE OUT, or one_box.py TABLE @NAMES OUT: writes the Lean texts of whole boxes into OUT/HE5W/.

MODULE is HE5W.NAME, HE5W.NAME_D or HE5W.NAME_M<k>; its box NAME is written with all its files. NAMES is a file with one module a line:
every box that occurs in it is written, several at a time (LANES=<n>, else all processors). A box whose files stand in OUT is left alone.
TABLE (data/boxes.jsonl) has one line a box:
  name, modules    the box and the number of its files NAME_M000, NAME_M001, ..
  writer, splits   which program writes it: w (e5fb_emitw_v2), w2 (e5fb_emitw2_v1), w2p (e5fb_emitw2p_v1), w2pr (e5fb_emitw2pr_v1),
                   w2x (e5fb_emitw2x_v1); for w2p and w2pr into how many parts x2 and x3 were cut before the search began
  e5ints, cell     the whole numbers of the box and the edges of its cell in x2 and x3 (and rr, rhom, boxrect, src where the writer reads them)
All boxes were written with at most 40 leaves a chunk and 80 leaves a module."""
import json, os, re, shutil, subprocess, sys, tempfile, threading

HERE = os.path.dirname(os.path.abspath(__file__))
WRITER = {'w': 'e5fb_emitw_v2.py', 'w2': 'e5fb_emitw2_v1.py', 'w2p': 'e5fb_emitw2p_v1.py', 'w2pr': 'e5fb_emitw2pr_v1.py',
          'w2x': 'e5fb_emitw2x_v1.py'}


def files_of(r):
    return ['%s_D' % r['name']] + ['%s_M%03d' % (r['name'], k) for k in range(r['modules'])] + [r['name']]


def is_there(r, out):
    return all(os.path.exists(os.path.join(out, 'HE5W', f + '.lean')) for f in files_of(r))


def width(r, lanes):
    """processes for one box: the writers that cut the box first can work on its parts side by side"""
    if r['writer'] not in ('w2p', 'w2pr') or r['modules'] < 150:
        return 1
    return max(1, min(lanes, 16, r['splits'][0] * r['splits'][1]))


def write_box(table, r, out, n):
    os.makedirs(os.path.join(out, 'HE5W'), exist_ok=True)
    tmp = tempfile.mkdtemp(prefix='box_', dir=out)
    try:
        cmd = [sys.executable, '-I', '-B', os.path.join(HERE, WRITER[r['writer']]), table, r['name'], tmp, '40', '80', '1000000000']
        if r['writer'] in ('w2p', 'w2pr'):
            cmd += [str(r['splits'][0]), str(r['splits'][1]), str(n)]
        subprocess.run(cmd, check=True)
        want = files_of(r)
        got = {f[:-5] for f in os.listdir(os.path.join(tmp, 'HE5W')) if f.endswith('.lean')}
        if got != set(want):
            raise SystemExit('the box %s came out with other files: %d in place of %d' % (r['name'], len(got), len(want)))
        for f in want:
            os.replace(os.path.join(tmp, 'HE5W', f + '.lean'), os.path.join(out, 'HE5W', f + '.lean'))
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


def main():
    table, what, out = sys.argv[1], sys.argv[2], os.path.abspath(sys.argv[3])
    rows = {}
    with open(table, encoding='utf-8') as f:
        for l in f:
            r = json.loads(l)
            rows[r['name']] = r
    names = [what]
    if what.startswith('@'):
        with open(what[1:], encoding='utf-8') as f:
            names = [l.split()[0] for l in f if l.strip()]
    todo = {}
    for m in names:
        last = m[len('HE5W.'):] if m.startswith('HE5W.') else ''
        name = last if last in rows else re.sub(r'_(D|M\d+)$', '', last)
        if name not in rows or last not in files_of(rows[name]):
            raise SystemExit('no module of this folder: ' + m)
        if name not in todo and not is_there(rows[name], out):
            todo[name] = rows[name]
    lanes = int(os.environ.get('LANES', '0')) or (os.cpu_count() or 1)
    if not what.startswith('@'):
        lanes = min(lanes, 8)
    free, cv, faults = [lanes], threading.Condition(), []

    def one(r):
        n = width(r, lanes)
        with cv:
            while free[0] < n:
                cv.wait()
            free[0] -= n
        try:
            write_box(table, r, out, n)
        except (Exception, SystemExit) as e:
            faults.append('%s: %s' % (r['name'], e))
        finally:
            with cv:
                free[0] += n
                cv.notify_all()

    queue = sorted(todo.values(), key=lambda r: -r['modules'] / width(r, lanes))
    lock = threading.Lock()

    def worker():
        while True:
            with lock:
                if not queue:
                    return
                r = queue.pop(0)
            one(r)

    th = [threading.Thread(target=worker) for _ in range(min(lanes, len(queue)))]
    for t in th:
        t.start()
    for t in th:
        t.join()
    if faults:
        raise SystemExit('\n'.join(faults))


if __name__ == '__main__':
    main()
