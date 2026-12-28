#!/bin/bash
# bash make.sh MODULE OUT        writes the Lean text of MODULE to OUT/PMH1T0K/..
# bash make.sh --all OUT [N]     writes all files of the table, with N processes (some 14 GB of text)
# bash make.sh --needs MODULE    the names of the certificate files that MODULE imports; their texts are looked for below OUT, then below data/
set -eu
P="$(dirname "$0")/program/kill_files.py"
case "$1" in
  --all)   shift; exec python3 -I -B "$P" all "$@" ;;
  --needs) exec python3 -I -B "$P" needs "$2" ;;
  *)       exec python3 -I -B "$P" make "$1" "$2" ;;
esac
