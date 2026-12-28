"""settings.py: in which form the last digits of a run are. numpy and its matrix library, with which the texts were first made, choose their order of operations by the processor:
form 0 on processors with AVX-512, form 1 on processors with AVX2. data/runs.tsv: run, form of its tiles, form of its seams, and `old` for the runs that rounded the middle and
the half width of a box in place of its edges."""
import os

DATA = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'data')
with open(os.path.join(DATA, 'runs.tsv')) as f:
    RUNS = {r[0]: r[1:] for r in (line.rstrip('\n').split('\t') for line in f)}
OLD = {r for r, x in RUNS.items() if x[2:] == ['old']}


def form_of(run, seams=False):
    return int(RUNS[run][1 if seams else 0])
