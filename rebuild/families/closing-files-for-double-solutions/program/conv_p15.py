#!/usr/bin/env python3
"""conv_p15.py < rows > rows : engine rows [prefix with BOX CHUNK TAG <tab>] of the p15z family (side in parts printed as C axis cut .. | P 72 numbers 244 numbers "|" 36 numbers TREE | O TREE in the last column) -> form of prod28 / prod33 (certificate c .. P k TREE | o TREE; last column = entries "Y | shifts slopes | matrix" joined by " ; "). Rows in the other form pass unchanged."""
import sys
for l in sys.stdin:
    w = l.rstrip('\n').split('\t'); z = w[-1].split()
    if not z or z[0] not in ('C', 'P', 'O'): sys.stdout.write(l); continue
    o, td, i = [], [], 0
    while i < len(z):
        if z[i] == 'C': o += ['c', z[i + 1], z[i + 2]]; i += 3
        elif z[i] == 'O': o.append('o'); i += 1
        elif z[i] == 'P':
            assert z[i + 317] == '|', z[i + 317]; o += ['P', str(len(td))]; td.append(' '.join(z[i + 1:i + 73]) + ' | ' + ' '.join(z[i + 73:i + 317]) + ' | ' + ' '.join(z[i + 318:i + 354])); i += 354
        else: o.append(z[i]); i += 1
    print('\t'.join(w[:-1] + [' '.join(o), ' ; '.join(td) or '-']))
