#!/usr/bin/env python3
"""make_text.py MODULE OUT : writes the Lean text of one module to OUT/<its path>.lean

data/recipes.tsv.zst: module, first 16 digits of the SHA-256 of its text, recipes.  A recipe is search/text maker/processor kind/word length,
or only search/text maker where the kind and the length were not noted: then both kinds and both lengths are tried, first the kind in the
fourth field (the one of the machine that made the file, right in about 19 of 20 cases).  The recipes are tried in their order until the text
has the right checksum; a text with another checksum is never written.
An engine is built once, into OUT/.engines (or the folder that TILT_ENGINES names).
"""
import os, sys, subprocess, tempfile, shutil, tarfile
import tilt

HERE = os.path.dirname(os.path.abspath(__file__)); DATA = os.path.join(os.path.dirname(HERE), 'data')


def recipe(module):
    p = subprocess.Popen(['zstd', '-dcq', os.path.join(DATA, 'recipes.tsv.zst')], stdout=subprocess.PIPE, text=True)
    for l in p.stdout:
        if l.startswith(module + '\t'): p.kill(); return l.rstrip('\n').split('\t')[1:]
    sys.exit('no recipe for ' + module)


def engine(name, kind, folder):
    """builds a search program into folder.  engines/asm.tar.xz holds the assembler text that g++ 15.2.0 made of engines/<name> with the options of engines.tsv, and
    engines/fixed_digits.c the library functions whose last digits hang on the version of the libraries: so every version of gcc gives the digits of our files"""
    exe = os.path.join(folder, '%s_%s' % (name, kind))
    if os.path.exists(exe): return
    os.makedirs(folder, exist_ok=True); t = exe + '.%d' % os.getpid(); src = os.path.join(HERE, 'engines')
    with tarfile.open(os.path.join(src, 'asm.tar.xz')) as a, open(t + '.s', 'wb') as f: shutil.copyfileobj(a.extractfile('%s_%s.s' % (name, kind)), f)
    for c in (['gcc', '-O2', '-march=x86-64-v3', '-ffp-contract=off', '-c', '-o', t + '.o', os.path.join(src, 'fixed_digits.c')], ['g++', '-fopenmp', '-o', t, t + '.s', t + '.o', '-lm']):
        r = subprocess.run(c, stderr=subprocess.PIPE, text=True)
        if r.returncode: sys.exit('the engine %s was not built:\n%s' % (name, r.stderr[-2000:]))
    os.replace(t, exe); os.remove(t + '.s'); os.remove(t + '.o')


def main():
    module, out = sys.argv[1], os.path.abspath(sys.argv[2]); want, todo, first = (recipe(module) + ['-'])[:3]; space, name = tilt.certificate(module); eng = os.environ.get('TILT_ENGINES', os.path.join(out, '.engines')); here = tilt.cpu(); left = []
    tries = []; kinds = ['v3', 'v4'] if first == 'v3' else ['v4', 'v3']; one = [r.split('/') for r in todo.split(',')]
    for search in dict.fromkeys(w[0] for w in one):          # the first search with both kinds of processor, then the next search; its text makers one after the other
        for k in kinds:
            tries += [(search, w[1], k, [w[3]] if len(w) > 3 else ['160', '192']) for w in one if w[0] == search and (len(w) < 3 or w[2] == k)]
    wd = tempfile.mkdtemp(prefix='tilt.'); last = None
    try:
        s = tilt.lines_of(name, os.path.join(DATA, 'lines'))[0].split(b' ', 2); open(os.path.join(wd, 'in.txt'), 'wb').write(b' '.join([s[0], b'S', s[2]]) + b' '.join([s[0], b'N', s[2]]))
        for search, tset, kind, words in tries:
            e = tilt.get(search)
            if e[1] != 'tree' and kind == 'v4' and here != 'v4': left.append(search); continue
            if e[1] == 'tree' and last == (search, kinds[0]): continue      # exact numbers: the kind of processor does not matter
            if (search, kind) != last:
                if e[1] != 'tree':
                    engine(e[0], kind, eng)
                    if any(' alt=' in ' ' + o for o, _ in e[3]): engine('foldc', kind, eng)
                last = (search, kind)
                try: closed = tilt.rows(search, name, wd, eng, os.path.join(DATA, 'charts.txt'), kind)
                except RuntimeError as fault: closed = False; print('%s with %s: %s' % (search, kind, fault), file=sys.stderr)      # go on with the next recipe
            if not closed: continue
            for word in words:
                r = tilt.text(tset, space, wd, os.path.join(HERE, 'text'), word)
                if r and r[0] == module and tilt.sha(r[1])[:16] == want:
                    p = os.path.join(out, module.replace('.', '/') + '.lean'); os.makedirs(os.path.dirname(p), exist_ok=True); shutil.copyfile(r[1], p); print(p); return
        if left: print('%s: this file needs a processor with AVX-512, nothing was written' % module, file=sys.stderr); sys.exit(3)
        sys.exit('%s: no recipe gave the text with the checksum %s' % (module, want))
    finally: shutil.rmtree(wd, ignore_errors=True)


if __name__ == '__main__': main()
