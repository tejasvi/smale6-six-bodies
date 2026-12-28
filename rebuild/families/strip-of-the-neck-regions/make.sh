#!/bin/bash
# make.sh MODULE OUT: writes the Lean files of the region that MODULE belongs to below OUT. Here the input table of one region is given: PRST.D01V01.
set -eu
r=$(cut -d. -f2 <<< "$1"); o=$2
[ -s "data/$r.tsv" ] || { echo "no input table for region $r; given are: $(cd data && ls *.tsv)"; exit 1; }
export NSPKG=PRST PACKK=8 PACKPK=1 PACKPKF=1 PACKW=1 NTGS_A=1/32 NTGV=1/32 NTGUNIT=80 NOTIGHTX=1
t=$(mktemp -d)
python3 -I -B program/region.py program/lib "data/$r.tsv" data/leaves "$o" "$t" --cuts --degkey --sesblk --chunk 14 --degx --sesw2 --ntunion
