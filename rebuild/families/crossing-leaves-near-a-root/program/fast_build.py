"""fast_build.py: build(DIR of the C files, DIR for the libraries, degrees) compiles linear.c and exact.c and returns what the search needs in its environment ({} without a compiler: then numpy and python do it as before).
Call by hand:  python3 fast_build.py SOURCES OUT 8 6 4"""
import os, shutil, subprocess, sys
def build(src, out, degrees=(8,)):
    for cc in (os.environ.get('CC'), 'cc', 'gcc', 'clang'):
        for own in (['-march=native'], []):
            if not cc or not shutil.which(cc): continue
            one = lambda name, c, *o: subprocess.run([cc, '-O3', '-ffp-contract=off', *own, *o, '-shared', '-fPIC', '-o', os.path.join(out, name), os.path.join(src, c), '-lm'], capture_output=True).returncode == 0
            if one('linear.so', 'linear.c') and all(one('linear_d%d.so' % d, 'exact.c', '-DDEG=%d' % d) for d in degrees): return {'LINEAR': os.path.abspath(os.path.join(out, 'linear.so'))}
    return {}
if __name__ == '__main__': print(build(sys.argv[1], sys.argv[2], [int(x) for x in sys.argv[3:]] or [8]))
