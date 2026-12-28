# slab_of_first_file.py: puts the range of the slab of one window into the side file of the common first file
import json
import os
import sys
src, dst, sc, sr, slo, shi = sys.argv[1:7]
if os.path.exists(dst):
    raise SystemExit('refusing to overwrite %s' % dst)
int(sc), int(sr)
d = json.load(open(src))
assert 'stage1' in d and d['stage1'], 'not a stage1 sidecar'

def like(old, new):
    return str(new) if isinstance(old, str) else int(new)

d['sc'] = like(d.get('sc', ''), sc)
d['sr'] = like(d.get('sr', ''), sr)
d['slab'] = [float(slo), float(shi)]
n = 0
for lf in d['stage1']:
    b = lf['box']
    assert len(b[0]) == 4 and len(b[1]) == 4, ('4-dim boxes expected', b)
    b[0][2] = like(b[0][2], sc)
    b[1][2] = like(b[1][2], sr)
    n += 1
d['reslab_note'] = 'regBCLebP1 tools/slab_sidecar_v1.py from %s' % os.path.basename(src)
json.dump(d, open(dst, 'w'))
print('wrote', dst, 'leaves', n, 'sc', sc, 'sr', sr, 'slab', slo, shi)
