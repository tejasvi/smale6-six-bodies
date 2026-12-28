"""lay.py NAMES OUT [PROCESSES]

Writes for every module named in NAMES (one a line) its Lean text to OUT/<path of the module>.lean and every file of numbers that Lean reads
while it compiles this text to the place below OUT where the text looks for it. Start Lean inside OUT.

data/files.tsv.zst   module, name of the data file here, name that stood in the text, bytes, SHA-256 of the file, block; "-" where a text reads none
data/texts.tar.zst   the texts
data/slabs-1.tar, data/slabs-2.tar   the data files: plain tars of blocks b02.tar.zst, b03.tar.zst, ..; in a block every file is hexadecimal text
data/slabs_of_the_samples.tar.zst   the same for the samples alone, so that they can be made without the large files
"""
import glob, hashlib, os, subprocess, sys, tarfile
from concurrent.futures import ProcessPoolExecutor
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__))) + "/data/"


def put(path, content):
    """under another name first, then renamed: whoever looks meets a whole file or none"""
    os.makedirs(os.path.dirname(path) or ".", exist_ok=True)
    part = "%s/.%s.part%d" % (os.path.dirname(path) or ".", os.path.basename(path), os.getpid())
    with open(part, "wb") as f: f.write(content)
    os.replace(part, path)


def members(source, offset=0, size=None):
    """the files of a packed tar, one after the other; offset and size: where it lies inside of source"""
    unpack = subprocess.Popen(["zstd", "-dcq", "--long=27"], stdin=subprocess.PIPE if size else open(source, "rb"), stdout=subprocess.PIPE)
    feed = None
    if size:
        import threading
        def run():
            with open(source, "rb") as f:
                f.seek(offset); left = size
                try:
                    while left:
                        b = f.read(min(left, 1 << 20)); left -= len(b); unpack.stdin.write(b)
                except BrokenPipeError: pass
            try: unpack.stdin.close()
            except BrokenPipeError: pass
        feed = threading.Thread(target=run); feed.start()
    try:
        with tarfile.open(fileobj=unpack.stdout, mode="r|", bufsize=1 << 20) as t:
            for m in t:
                t.members = []
                if m.isfile(): yield m.name, t.extractfile(m)
    finally:                                               # also when the caller has found all it wants
        unpack.stdout.close(); unpack.wait()
        if feed: feed.join()


def slabs(job):
    source, offset, size, wanted, out = job
    left = dict(wanted)
    for name, f in members(source, offset, size):
        name = name[:-4]                                   # .hex
        if name in left:
            b = bytes.fromhex(f.read().decode())
            if hashlib.sha256(b).hexdigest() != left.pop(name): sys.exit("wrong slab " + name)
            put(out + "/" + name, b)
            if not left: break
    return left


def main():
    names = {l.strip() for l in open(sys.argv[1]) if l.strip()}; out = sys.argv[2]; processes = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    os.makedirs(out, exist_ok=True); blocks, found = {}, set()
    for l in subprocess.run(["zstd", "-dcq", HERE + "files.tsv.zst"], stdout=subprocess.PIPE, check=True, text=True).stdout.splitlines():
        module, name, _, _, digits, block = l.split("\t")
        if module in names:
            found.add(module)
            if name != "-": blocks.setdefault(block, {})[name] = digits
    if names - found: sys.exit("%d names are not in this folder: %s" % (len(names - found), sorted(names - found)[:3]))
    paths = {m.replace(".", "/") + ".lean" for m in names}
    for name, f in members(HERE + "texts.tar.zst"):
        if name in paths:
            put(out + "/" + name, f.read()); paths.discard(name)
            if not paths: break
    few = {n: d for b in blocks.values() for n, d in b.items()}
    if len(few) <= 40: few = slabs((HERE + "slabs_of_the_samples.tar.zst", 0, None, few, out))
    if few:
        place = {}
        for big in sorted(glob.glob(HERE + "slabs-*.tar")):
            with tarfile.open(big, mode="r:") as t: place.update({m.name[:3]: (big, m.offset_data, m.size) for m in t})
        need = {b: {n: d for n, d in w.items() if n in few} for b, w in sorted(blocks.items())}
        if any(w and b not in place for b, w in need.items()): sys.exit("data/slabs-1.tar or data/slabs-2.tar is missing (DATA.tsv says where they lie)")
        jobs = [(*place[b], w, out) for b, w in need.items() if w]
        with ProcessPoolExecutor(max(1, min(processes, len(jobs)))) as ex: rest = [n for left in ex.map(slabs, jobs) for n in left]
        if rest: sys.exit("%d slabs are not in the blocks: %s" % (len(rest), rest[:3]))


if __name__ == "__main__": main()
