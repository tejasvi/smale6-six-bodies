import os
import sys
import json
import gzip
import argparse
DROP = {'sec', 'cpu_s'}

def norm(x):
    if isinstance(x, dict):
        return {k: norm(v) for k, v in sorted(x.items()) if k not in DROP}
    if isinstance(x, list):
        return [norm(v) for v in x]
    return x

def load(path):
    if path.endswith('.gz'):
        return json.load(gzip.open(path, 'rt'))
    return json.load(open(path))
