"""launch.py GROUP/PROGRAM args..: runs one program of this folder; the modules come from its own folder first, then from base.

Two builds of Python differ in one point of their floating point: the length of a complex number is computed with or without a fused multiply-add, and
abs(z), cmath.sqrt, cmath.log and broken powers of a complex number follow it. The texts were written with both kinds. Here the kind is chosen, so that the same digits
come out under every build: TILES_HYP=plain (the default, Python 3.13.5 of Debian 13) or TILES_HYP=fused (the standalone builds). The sum of complex
numbers is taken term by term, as before Python 3.14. Both ways were compared with the two builds on 100,000 numbers each: no difference.
length.py (after the GNU C Library) and complex_functions.py (after CPython) hold these steps, each under its own licence.
CELLS_TABLE = a table of cells: a program sn1 then computes every cell in a process of its own, as cells_apart.py says, WORKERS of them at a time.
C41_AT = the number of the call at which a program changes its root finder; without it the clock decides (C41_PR_LIMIT seconds)."""
import builtins, cmath, multiprocessing, os, runpy, sys
os.environ['MPMATH_NOGMPY'] = '1'          # mpmath would take gmpy2 when it is installed, and in rare cases a last digit is then another one
K = os.path.dirname(os.path.abspath(__file__)); S = os.path.join(K, sys.argv[1]); os.environ['TILES_FIRST'] = K + '/first'; sys.dont_write_bytecode = True; sys.path.insert(0, K)
import length, complex_functions
sys.path.remove(K); _sum = builtins.sum; _old = os.environ.get('TILES_SUM') == 'old'     # Python before 3.12: the sum of real numbers without its correction
def sum(L, start=0):
    L = list(L)
    if type(start) is complex or _old or any(type(x) is complex for x in L):
        for x in L: start = start + x
        return start
    return _sum(L, start)
if __name__ == '__main__':
    builtins.sum = sum; builtins.abs, cmath.sqrt, cmath.log, builtins.cpow = complex_functions.functions(length.fused if os.environ.get('TILES_HYP') == 'fused' else length.plain)
    multiprocessing.set_start_method('fork')          # so that worker processes keep this choice (Python 3.14 starts them in another way)
    if os.environ.get('C41_AT'):      # programs that give up one root finder for another as soon as a call takes longer than so many seconds: here at the call with this number (0: never), whatever the clock says
        import signal; calls = [0]
        def alarm(seconds):
            calls[0] += seconds > 0; signal.setitimer(signal.ITIMER_REAL, .001 if seconds and calls[0] == int(os.environ['C41_AT']) else 0); return 0
        signal.alarm = alarm
    if os.environ.get('CELLS_TABLE') and 'sn1_v' in sys.argv[1]:
        import concurrent.futures; sys.path.insert(0, K); import cells_apart; sys.path.remove(K); P = cells_apart.Pool; P.lanes = int(os.environ.get('WORKERS', '6')); P.one = 1 << int(os.environ.get('TILES_P', '128')); P.table = cells_apart.load(os.environ['CELLS_TABLE']); concurrent.futures.ProcessPoolExecutor = P
    sys.path[:0] = [os.path.dirname(S), K + '/base']; sys.argv = [S] + sys.argv[2:]; runpy.run_path(S, run_name='__main__')
