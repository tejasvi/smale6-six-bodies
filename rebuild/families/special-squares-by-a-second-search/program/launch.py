"""launch.py PROGRAM args.. : runs one program of this folder with its own modules, before anything that is installed"""
import multiprocessing, os, runpy, sys
H = os.path.dirname(os.path.abspath(__file__)); sys.dont_write_bytecode = True; sys.path.insert(0, H); import ways; ways.install()
if __name__ == '__main__': multiprocessing.set_start_method('fork'); p = os.path.join(H, sys.argv[1]); sys.path[:0] = [os.path.dirname(p), H + '/base', H]; sys.argv = [p] + sys.argv[2:]; runpy.run_path(p, run_name='__main__')
