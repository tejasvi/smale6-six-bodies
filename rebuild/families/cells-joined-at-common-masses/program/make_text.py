# make_text.py MODULE OUT: writes the Lean text of MODULE to OUT/<its path>.lean and holds it against its SHA-256
import sys, os, hashlib
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from inclusion_lists import fill
from tables import index, block

module, out = sys.argv[1:3]
for m, t, a, n, s, k, h in index():
    if m == module: break
else: sys.exit('this folder has no text of ' + module)
text = fill(block(t, a, n)[s:s + k].decode()).encode()
if hashlib.sha256(text).hexdigest() != h: sys.exit('the text of %s has another sum than the index says' % module)
p = os.path.join(out, module.replace('.', '/') + '.lean'); os.makedirs(os.path.dirname(p), exist_ok=True)
q = '%s.%d.part' % (p, os.getpid())  # renamed into place, so that calls side by side do not disturb each other
with open(q, 'wb') as f: f.write(text)
os.replace(q, p)
