#!/bin/bash
# bash make.sh MODULE OUT        writes the Lean text of MODULE below OUT
# bash make.sh --all OUT [K N]   writes all texts (or the share K of N, 0 <= K < N)
set -eu
python3 -I -B "$(dirname "$0")/program/tubes.py" "$@"
