#!/bin/bash
# bash make.sh MODULE OUT      writes the Lean text of MODULE to OUT/<its path>.lean
# bash make.sh --all OUT [N]   writes all texts, N processes side by side
# bash make.sh --sums [N]      writes nothing, prints one line a text: module TAB SHA-256
# Needs Python 3.13 or later (PYTHON, default python3) with numpy and mpmath, and zstd. Reads only this folder.
set -eu
exec "${PYTHON:-python3}" -B "$(cd "$(dirname "$0")" && pwd)/program/make_text.py" "$@"
