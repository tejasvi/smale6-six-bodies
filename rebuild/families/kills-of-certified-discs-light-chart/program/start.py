# start.py PROGRAM ARGUMENTS ..: runs one of the search programs of this folder, after same_digits.py has put functions with the same last digits in place where this system would answer otherwise
import os, runpy, sys
import same_digits
sys.argv = sys.argv[1:]; sys.path[0] = os.path.dirname(sys.argv[0]); runpy.run_path(sys.argv[0], run_name='__main__')
