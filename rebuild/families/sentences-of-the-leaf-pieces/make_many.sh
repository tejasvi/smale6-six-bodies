#!/bin/bash
# bash make_many.sh NAMES OUT    NAMES: a file with one module a line; LANES=<n> processes side by side (else one a processor)
set -eu -o pipefail
HERE=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
mkdir -p "$2"
exec "${PYTHON:-python3}" -B "$HERE/program/write_texts.py" --many "$1" "$2"
