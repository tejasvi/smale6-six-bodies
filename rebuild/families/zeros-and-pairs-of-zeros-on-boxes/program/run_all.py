"""the test over many modules: every module is made and only its SHA-256 is printed (used by write_certificates.py --sums)
KIND = C zeros only, P pairs only (then SETTING = a, b or d); PARTS = 0,1,2/4 the modules number 0, 1, 2 of every four; DONE names a file of finished lines that are not made again"""
import hashlib, multiprocessing, os, sys, time
import table, text
import write_certificates as W
T = table.trees()


def one(job):
    tree, kind, key = job; t0 = time.time(); line = T[tree]
    if one.__dict__.get('tree') != tree: one.tree, one.t = tree, table.read(line)
    chart, zeros, pairs = one.t; name = 'LBHPT.%s.%s' % (tree, 'P%d' % key if kind == 'P' else '%sC%d' % (text.plain(key[0]), key[1]))
    try: m, x = W.pair_file(tree, line, chart, key, pairs[key]) if kind == 'P' else W.zero_file(tree, line, chart, key[0], key[1], zeros[key])
    except SystemExit as e: W.RUNNING.clear(); return '%s\t%s\t%.1f' % (name, e, time.time() - t0)
    except Exception as e: W.RUNNING.clear(); return '%s\terror %s\t%.1f' % (name, repr(e)[:100], time.time() - t0)
    return '%s\t%s\t%.1f' % (m, hashlib.sha256(x.encode()).hexdigest(), time.time() - t0)


def main(a):
    names = open(a[0]).read().split(); step, first, lanes = int(a[1]), int(a[2]), int(a[3]); parts = os.environ.get('PARTS'); own, step = ({int(x) for x in parts.split('/')[0].split(',')}, int(parts.split('/')[1])) if parts else ({first % step}, step)
    done = {l.split('\t', 1)[0] for l in open(os.environ['DONE'])} if os.path.exists(os.environ.get('DONE', '')) else set(); kind = os.environ.get('KIND', 'C'); setting = os.environ.get('SETTING', 'a'); J = []; n = 0
    if kind == 'P': W.under(setting)
    for t in names:
        chart, zeros, pairs = table.read(T[t])
        for k in [('C', x) for x in zeros] if kind == 'C' else [('P', x) for x, q in pairs.items() if q[4][0] == setting]:
            n += 1
            if n % step in own and 'LBHPT.%s.%s' % (t, 'P%d' % k[1] if k[0] == 'P' else '%sC%d' % (text.plain(k[1][0]), k[1][1])) not in done: J.append((t,) + k)
    with multiprocessing.get_context('fork').Pool(lanes) as p:
        for r in p.imap_unordered(one, J, chunksize=2): print(r, flush=True)
