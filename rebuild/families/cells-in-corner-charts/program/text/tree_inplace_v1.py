#!/usr/bin/env python3
"""tree_inplace_v1.py FILE.lean OUT.lean : a cell in the form of light_inplace_v3.py becomes the same cell with the row test whose registers sit in a tree (RegMhR1T.FastT1): only the statement of light_ok and its use change."""
import sys
t = open(sys.argv[1]).read(); n = t.count('PKL.Fast.rowRinF '); assert n == t.count('PKL.Fast.rowRinL_of_F ') and n >= 1 and 'import PKL.Bridge2' in t, 'no light cell'
t = t.replace('PKL.Fast.rowRinF ', 'RegMhR1T.rowRinT ').replace('PKL.Fast.rowRinL_of_F ', 'RegMhR1T.rowRinL_of_T ').replace('import PKL.Bridge2', 'import PKL.Bridge2\nimport RegMhR1T.FastT1', 1); open(sys.argv[2], 'w').write(t)
