""
import gzip, json
def rows(f):
    for l in (gzip.open(f,'rt') if f.endswith('.gz') else open(f)):
        d=json.loads(l)
        if 'header' in d: continue
        yield d
def parts(d): return [(p.get('path'),p.get('open'),p.get('record'),list((p.get('trees') or {}).keys())) for p in d.get('parts') or []]
if __name__=='__main__':
    import sys
    for i,d in enumerate(rows(sys.argv[1])):
        if i in [int(x) for x in sys.argv[2].split(',')]:
            print(i,d['cert_id'],d['lift'],{k:v for k,v in d.items() if k not in ('parts','root')},'root' in d)
            for p,o,r,t in parts(d): print('   ',p,'open',o,'trees',t,'record',None if r is None else {k:(('%.3g'%(max(v['rR'])/2**64)) if k=='radii' else type(v).__name__) for k,v in r.items()}, None if r is None else ['%.4f'%(x/2**64) for x in r['box']['pc'][:3]]+['%.4f'%(x/2**64) for x in r['box']['h'][:3]])
