#!/usr/bin/env python3
"""make_job.py MODULE OUT KIT DATA CERTS : writes the Lean text of MODULE, and of every other module of the same job, below OUT.

A module is called <package>.<wave>.<batch>_<number>[_s<k> | P<nn> | Q<nn> | S<nn>]; wave, batch and number name one job: a short list of lifts of pair certificates of the batch.
data/jobs.tsv.zst has one line a job: wave.batch_number, edition, processor, steps, keys, lifts, files, order (of the subtrees, see subtrees.py; mostly empty). Edition, steps and keys are numbers of data/settings.json; a lift K1W160_024.c2A is the zero pair c2 of the
certificate MixPairCert.pk<batch>.K1W160_024 with the sign A; files: '.' = the module without an ending, P1-7 = the parts P01 to P07, s2 = the second lift by itself. write_job.py does the work.
data/answers.jsonl.zst holds, for a few jobs, answers of the helpers that were there from an earlier try. A few jobs have the edition 'text': their files are stored as they are, in data/texts.tar.zst.
CERTS = folders with the texts of the certificates, a colon between: <folder>/MixPairCert/pk<batch>/K....lean and beside it K....D.lean, its numbers, or the bundle <folder>/MixPairCert/pk<batch>B/DB_<n>.lean that holds them."""
import sys, os, re, json, subprocess, io, shutil, tarfile
MOD, OUT, KIT, DATA, CERTS = sys.argv[1:6]; sys.path.insert(0, KIT); import write_job


def certificate(c, to):
    """text and numbers of one certificate, copied to the folder of the job"""
    x, y = c.split('.')[1:3]; q = os.path.join('MixPairCert', x, y); z = 'namespace MixPairCert.%s.%s\n' % (x, y); R = CERTS.split(':'); r = next((r for r in R if os.path.exists(os.path.join(r, q + '.lean'))), None)
    if r is None: sys.exit('no text of the certificate %s below %s' % (c, CERTS))
    a = open(os.path.join(r, q + '.lean')).read(); b = open(os.path.join(r, q + 'D.lean')).read() if os.path.exists(os.path.join(r, q + 'D.lean')) else None
    for B in [os.path.join(r, 'MixPairCert', x + 'B') for r in R] if b is None else []:
        for f in sorted(os.listdir(B)) if os.path.isdir(B) else []:
            u = open(os.path.join(B, f)).read() if re.match(r'DB_\d+\.lean$', f) else ''
            if z in u: b = z + u.split(z, 1)[1].split('\nnamespace ', 1)[0]; break
        if b: break
    if b is None: sys.exit('no numbers of the certificate %s: neither in a bundle MixPairCert/%sB/DB_<n>.lean nor in %sD.lean' % (c, x, y))
    os.makedirs(os.path.join(to, 'MixPairCert', x), exist_ok=True)
    for e, u in (('.lean', a), ('D.lean', b)): open(os.path.join(to, q + e), 'w').write(u)


def put(name, text):
    """a file appears under its name only when it is whole"""
    q = os.path.join(OUT, *name.split('.', 2)) + '.lean'; os.makedirs(os.path.dirname(q), exist_ok=True); t = '%s.%d' % (q, os.getpid()); open(t, 'w').write(text); os.replace(t, q)


def as_text(job):
    """a job that was made once more that day with one or two of its parts exchanged: its files lie in data/texts.tar.zst"""
    p = subprocess.Popen(['zstd', '-dcq', '--long=27', os.path.join(DATA, 'texts.tar.zst')], stdout=subprocess.PIPE); done = []
    with tarfile.open(fileobj=p.stdout, mode='r|') as T:
        for f in T:
            m = f.name[:-5].replace('/', '.')
            if m.split('.', 1)[1].startswith(job) and re.fullmatch(r'(?:_s\d+|[PQRS]\d+)?', m.split('.', 1)[1][len(job):]): put(m, T.extractfile(f).read().decode()); done.append(m)
    return done


def main():
    m = re.match(r'^NPKH[2LR]\.([a-z0-9]+)\.([A-Za-z0-9]+)_(\d+)(?:_s\d+|[PQRS]\d+)?$', MOD); sys.set_int_max_str_digits(0)
    if not m: sys.exit('not a module of this program: ' + MOD)
    job = '%s.%s_%s' % m.group(1, 2, 3); p = subprocess.Popen(['zstd', '-dcq', os.path.join(DATA, 'jobs.tsv.zst')], stdout=subprocess.PIPE); line = next((l for l in io.TextIOWrapper(p.stdout) if l.startswith(job + '\t')), None); p.kill()
    if not line: sys.exit('no line for ' + MOD)
    S = json.load(open(os.path.join(DATA, 'settings.json'))); _, e, cpu, st, k, L, files, order = line.rstrip('\n').split('\t')
    if e == 'text': done = as_text(job); print('%s: %d modules, stored as texts' % (job, len(done))); sys.exit(0 if MOD in done else 3)
    work = os.path.join(OUT, '.job', job); certs = os.path.join(OUT, '.job', job + '.certs')
    lifts = [['MixPairCert.pk%s.%s' % (m[2], x[:-1]), x[-1]] if ':' not in x else x.rsplit(':', 1) for x in L.split(' ')]
    for c in dict.fromkeys(c.rsplit('.', 1)[0] for c, _ in lifts): certificate(c, certs)
    old = os.path.join(DATA, 'answers.jsonl.zst'); old = [json.loads(l) for l in subprocess.run(['zstd', '-dcq', old], capture_output=True, text=True, check=True).stdout.splitlines() if l.startswith('{"job": "%s"' % job)] if os.path.exists(old) else []
    R, left = write_job.write(KIT, certs, work, job, lifts, S['keys'][int(k)], S['editions'][e], os.environ.get('CPU', cpu), S['steps'][int(st)], int(os.environ.get('POOL', '0')), [p.split(',') for p in order.split(';')] if order else None, [(q['lift'], q['h'], q['r']) for q in old])
    want = []
    for f in files.split(' '):
        if f == '.': want.append(job)
        elif f[0] == 's': want.append('%s_%s' % (job, f))
        else:
            for r in f[1:].split(','): a, b = (r.split('-') * 2)[:2]; want += ['%s%s%02d' % (job, f[0], i) for i in range(int(a), int(b) + 1)]
    got = {n.split('.', 1)[1]: n for n in R}; done = [w for w in want if w in got]
    for w in done:
        put(got[w], R[got[w]])
    print('%s: %d lifts, %d of %d modules written%s' % (job, len(lifts), len(done), len(want), ''.join('; no text for %s %s: %s' % tuple(x) for x in left)))
    if len(done) == len(want) and not os.environ.get('KEEP'):
        for d in (work, work + '.store', certs): shutil.rmtree(d, ignore_errors=True)
    sys.exit(0 if MOD.split('.', 1)[1] in done else 3)


if __name__ == '__main__': main()
