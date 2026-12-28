"""The arithmetic of one piece: forms of the twelve functions of a tube on a curved piece, one Newton step for the pair of members, signs and labels of the two members, and their Lean text (names: leaf, start, roots)."""
import os, sys
os.environ['WORDS'] = '2'; _T = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'twin'); sys.path.insert(0, _T); sys.dont_write_bytecode = True; _a = sys.argv; sys.argv = ['x', 't', 'T', 'A', '/nowhere', '1']
exec(compile(open(os.path.join(_T, 'CVWRITE3.py')).read(), 'CVWRITE3', 'exec')); sys.argv = _a
def start(tube, regs): init(tube); REGS[:] = regs
