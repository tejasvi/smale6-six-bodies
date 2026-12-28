"""write_texts.py DATA OUT MODULE [MODULE ..]   or   write_texts.py DATA OUT @LIST [LANES]   or   write_texts.py DATA OUT all [LANES]

Writes the Lean text of every named module to OUT/<its path>.lean and compares it with the first 16 digits of its SHA-256 in the index.

DATA/index.tsv.zst has one line a module: module, file, first byte and length of its block in that file, place in the block, setting, 16 digits.
A block is one zstd frame: a line of JSON (n: number of texts, frames: bytes of every frame, rows: records of every text, width, odd) and behind it the
frames one after the other, then the numbers of all records of the block in hexadecimal digits, column by column, byte plane by byte plane (see row()).
A frame is the text with a mark in the place of every number that records.py computes.

The setting names the kind of processor on which the certificate was once searched, because the last digits of an inverse matrix depended on it: 1 with AVX-512,
2 with AVX2, 0 for texts without computed numbers. numbers.c computes in the order of either kind, on every processor."""
import collections, hashlib, json, os, struct, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.dont_write_bytecode = True
TRIAL = '0f7a9d05a566bb168f6873fbdb4eea923e5391e52eae2d32ee4902c1a43d2fa3'


def zstd(args, data):
    return subprocess.run(['zstd', '-q', '-c'] + args, input=data, stdout=subprocess.PIPE, check=True).stdout


def table(data, name):
    """a file of the folder DATA, opened; one sentence if it is not there"""
    try:
        return open(os.path.join(data, name), 'rb')
    except FileNotFoundError:
        raise SystemExit('data/%s is not there. The large tables lie outside of this folder: put the files named in DATA.tsv into data/ first (README.md, Use).' % name)


def row(b, at, n, width, heavy, odd, i):
    """the numbers of record i of n. They stand behind each other column by column, every column byte plane by byte plane: 14 doubles of the root; 14 radii less 1
    as doubles; 14 small differences of `width` bytes, sign in the lowest bit; heavy forms: 14 more integers of 12 bytes; one byte, the rule of the rectangle.
    odd: the few radii that are no doubles"""
    def col(size):
        nonlocal at
        q = b[at + i:at + n * 14 * size:n]
        at += n * 14 * size
        return [q[size * a:size * a + size] for a in range(14)]
    z = struct.unpack('<14d', b''.join(col(8)))
    r = [int(v) + 1 for v in struct.unpack('<14d', b''.join(col(8)))]
    e = [int.from_bytes(v, 'little') for v in col(width)]
    l = [int.from_bytes(v, 'little') for v in col(12)] if heavy else None
    return z, [int(x) for x in odd[str(i)]] if str(i) in odd else r, e, l, b[at + i]


def read_block(data, wanted=None):
    """the bytes of a block -> kind, [(place, frame, rows)]"""
    b = zstd(['-d', '--long=27'], data)
    c = b.index(b'\n') + 1
    h = json.loads(b[:c])
    n, out, i, at = sum(h['rows']), [], 0, c
    numbers = bytes.fromhex(b[c + sum(h['frames']):].decode())
    for k, (size, rows) in enumerate(zip(h['frames'], h['rows'])):
        if wanted is None or k in wanted:
            out.append((k, b[at:at + size].decode(), [row(numbers, 0, n, h['width'], h['kind'] == 'B', h['odd'], j) for j in range(i, i + rows)]))
        at += size
        i += rows
    return h['kind'], out


_SYS = None


def systems(data, module):
    """the equations of the light keys that stand beside a light module: name -> text"""
    global _SYS
    if _SYS is None:
        with open(os.path.join(data, 'systems.json.zst'), 'rb') as f:
            _SYS = json.loads(zstd(['-d'], f.read()))
    return {a: _SYS['rows'][b] for a, b in _SYS['keys'].get(module.rsplit('.', 1)[0], {}).items()}


def made(job):
    """the texts of one job: (module, bytes, first 16 digits of the sum in the index)"""
    data, name, first, length, places, setting = job
    if setting != '0':
        import crec
        crec.FORM = 0 if setting == '1' else 1
    with table(data, name) as f:
        f.seek(first)
        kind, texts = read_block(f.read(length), places)
    for k, t, rows in texts:
        module, total = places[k]
        if kind == 'B' and rows:
            import records
            t = records.fill_heavy(t, rows)
        elif kind == 'L':
            import records
            t = records.fill_light(t, rows, systems(data, module))
        yield module, t.encode(), total


def one_block(job):
    out, right = job[0], 0
    for module, raw, total in made(job[1:]):
        if hashlib.sha256(raw).hexdigest()[:16] != total:
            print('OTHER SUM %s' % module, flush=True)
            continue
        path = os.path.join(out, module.replace('.', '/') + '.lean')
        os.makedirs(os.path.dirname(path), exist_ok=True)
        with open(path, 'wb') as f:
            f.write(raw)
        right += 1
    return right


def main():
    data, out, names = sys.argv[1], sys.argv[2], sys.argv[3:]
    lanes, wanted = 1, set(names)
    if names[0] == 'all' or names[0].startswith('@'):
        lanes = int(names[1]) if len(names) > 1 else 1
        wanted = None if names[0] == 'all' else {l.strip() for l in open(names[0][1:]) if l.strip()}
    jobs, files, found = collections.OrderedDict(), set(), 0
    with open(os.path.join(data, 'index.tsv.zst'), 'rb') as f:
        index = zstd(['-d', '--long=27'], f.read()).decode()
    for line in index.splitlines():
        module, name, first, length, place, setting, total = line.split('\t')
        if wanted is None or module in wanted:
            found += 1
            files.add(name)
            jobs.setdefault((name, int(first), int(length), setting), {})[int(place)] = (module, total)
    if wanted is not None and found != len(wanted):
        raise SystemExit('%d of %d modules stand in the index' % (found, len(wanted)))
    for name in sorted(files):
        table(data, name).close()
    if any(k[3] != '0' for k in jobs):
        import crec
        if crec.trial() != TRIAL:
            print('STOP: the C compiler or the C library of this machine changes the last digits of numbers.c; the texts would not have the published sums', file=sys.stderr)
            raise SystemExit(3)
    jobs, blocks = [], jobs
    for (n, a, b, s), p in blocks.items():
        p, step = sorted(p.items()), 16 if s != '0' else 1 << 30
        jobs += [(out, data, n, a, b, dict(p[i:i + step]), s) for i in range(0, len(p), step)]
    if lanes > 1:
        import multiprocessing
        with multiprocessing.get_context('fork').Pool(lanes) as pool:
            done = sum(pool.imap_unordered(one_block, jobs))
    else:
        done = sum(map(one_block, jobs))
    print('%d of %d texts written, each with the sum of the index' % (done, found))
    if done != found:
        raise SystemExit(1)


if __name__ == '__main__':
    main()
