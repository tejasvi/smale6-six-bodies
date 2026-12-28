"""the options at the head of every text, and the writing of a text; with - in place of the folder only its SHA-256 is kept"""
import hashlib, os
HL = ['set_option autoImplicit false', 'set_option linter.all false', 'set_option maxRecDepth 1000000', 'set_option maxHeartbeats 0', '']
SUMS = []


def w(out, mod, lines):
    text = '\n'.join(lines) + '\n'
    if out == '-': SUMS.append((mod, hashlib.sha256(text.encode()).hexdigest())); return
    p = os.path.join(out, mod.replace('.', '/') + '.lean'); os.makedirs(os.path.dirname(p), exist_ok=True)
    with open(p, 'w', encoding='utf-8') as f: f.write(text)
