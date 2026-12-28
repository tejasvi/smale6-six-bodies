#!/bin/bash
# make.sh MODULE OUT: writes the Lean text of MODULE to OUT. It reads the texts of the certificates that the module covers (A/B/C.lean for the module A.B.C): from OUT, else from the folder $CERTIFICATES, else from data/certificates, which holds only what the samples need. A text that is missing is named (code 3).
set -eu
mkdir -p "$2"; o=$(cd "$2" && pwd); c=${CERTIFICATES:+$(cd "$CERTIFICATES" && pwd)}; cd "$(dirname "$0")"
exec python3 -B program/write_forms.py "$1" "$o" "$o:${c:-data/certificates}:data/certificates"
