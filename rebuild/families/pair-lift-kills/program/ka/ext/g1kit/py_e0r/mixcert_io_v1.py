""
import json, os


def lit(v):
    return str(v) if v >= 0 else '(' + str(v) + ')'


def ins_lean(x):
    t = x[0]
    if t == 'v':
        return '.var %d' % x[1]
    if t == 'c':
        return '.cst %s %s' % (lit(x[1]), lit(x[2]))
    if t == 'd':
        return '.cstD %s %s %d' % (lit(x[1]), lit(x[2]), x[3])
    if t == 'a':
        return '.add %d %d' % (x[1], x[2])
    if t == 's':
        return '.sub %d %d' % (x[1], x[2])
    if t == 'm':
        return '.mul %d %d' % (x[1], x[2])
    if t == 'n':
        return '.neg %d' % x[1]
    if t == 'k':
        return '.kmul %d %s %s' % (x[1], lit(x[2]), lit(x[3]))
    if t == 'p':
        return '.pow %d %d' % (x[1], x[2])
    raise ValueError(t)


def load_file(p, S=64, sel=None):
    d = json.load(open(p))
    out = []
    if 'certs' in d:
        idx = sel if sel is not None else range(len(d['certs']))
        for i in idx:
            r = d['certs'][i]
            up = S - r['scale_bits']
            out.append(dict(src='%s#%d' % (os.path.basename(p), i), path=p, prog=[tuple(x) for x in r['program']],
                            out=r['outputs'], cfg=(r['gR'], r['gM'], r['cdeg'], r['ydeg']), pc=[v << up for v in r['pc']],
                            h=[v << up for v in r['h']], x0=[(a << up, b << up) for a, b in r['x0']],
                            y0=[[(a << up, b << up) for a, b in row] for row in r['Y0']],
                            rR=[v << up for v in r['rR']] if 'rR' in r else None,
                            rI=[v << up for v in r['rI']] if 'rI' in r else None, meta={}))
    else:
        s, c = d['seed'], d['cert']
        out.append(dict(src=os.path.basename(p), path=p, prog=[tuple(x) for x in d['rows']], out=d['rows_out'],
                        cfg=(c['gR'], c['gM'], c['cdeg'], c['ydeg']), pc=s['pc'], h=s['h'],
                        x0=[tuple(v) for v in s['x0']], y0=[[tuple(v) for v in row] for row in s['Y0']],
                        rR=c.get('rR'), rI=c.get('rI'), meta=d.get('res', {})))
    return out


def load_list(listfile, S=64):
    certs = []
    for line in open(listfile):
        line = line.strip()
        if line:
            certs += load_file(line, S)
    return certs
