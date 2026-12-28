#!/bin/bash
# make.sh MODULE OUT        writes the Lean text of MODULE to OUT/<module as path>.lean; all files of its window come with it (they are searched and written together)
# needs: bash, awk, zstd, python3 (3.9 or later, nothing beside its own library). Reads only this folder; works in OUT/.work
stage_one(){ zstd -dcq "$D/cells.tsv.zst" | awk -F'\t' -v z="$cell" -v l="$line" -v i="$I" '$1==z && $2==l && $3==i{sub(/^[0-9]+\t[0-9]+\t[0-9]+\t/,""); print}' > "$T/boxes.jsonl"; zstd -dcq "$D/records.tsv.zst" | awk -F'\t' -v l="$line" '$1==l{for(i=0;i<l;i++)print ""; sub(/^[0-9]+\t/,""); print; exit}' > "$T/records.jsonl"
sj=$T/$w.json; rm -f "$sj" "$1"; ng=; [ "$side" = B ] && ng=--neg
python3 -I -B "$P/stage_one/window_stage_one.py" "$T/boxes.jsonl" $line $I $K "$D/r5hfprog_V1.json" $slo $shi "$1" $w.S1 "$sj" --sbox=$cu,$cv,$hu,$hv --scsr=$sc,$sr $ng --t1json="$D/trees/t1_$split.json" --clpre="$D/clpre12_v1.json" --certs="$T/records.jsonl" > "$T/one.log" 2>&1 || { tail -n 3 "$T/one.log"; echo "stage one failed"; exit 4; }; }
row(){ R=$(zstd -dcq "$D/windows.tsv.zst" | awk -F'\t' -v w="$1" '$1==w{print; exit}'); [ -n "$R" ] || { echo "no window of this folder: $1"; exit 3; }; IFS=$'\t' read -r w line I K cu cv hu hv slo shi sc sr ev side split fam cell <<< "$R"; }
write_texts(){ set -uo pipefail; export LC_ALL=C; H=$(cd "$(dirname "$0")" && pwd); M=$1; mkdir -p "$2"; O=$(cd "$2" && pwd); m=$(echo "$M" | sed -E 's/\.(S1|WM|E\.(Data|C[0-9]+|Hok2))$//'); D=$H/data; P=$H/program; T=$O/.work/$m; mkdir -p "$T/tails"
j=$(zstd -dcq "$D/joins.tsv.zst" | awk -F'\t' -v w="$m" '$1==w{print; exit}')
if [ -n "$j" ]; then IFS=$'\t' read -r jw l i k labels first second n <<< "$j"; row "$first"; stage_one "$T/S1.lean"; { printf 'line\ti\tk\tlabels\n'; for ((q=1;q<10#$n;q++)); do echo; done; printf '%s\t%s\t%s\t%s\n' "$l" "$i" "$k" "$labels"; } > "$T/row.tsv"; o=$O/${m//.//}/WM.lean; rm -f "$o"
python3 -I -B "$P/window_join.py" "$T/row.tsv" $((10#$n)) "$sj" $first.E $first.WM $second.E $second.WM $m.WM "$o" > "$T/join.log" 2>&1 || { tail -n 3 "$T/join.log"; echo "join failed"; exit 7; }; echo "written $M"; exit; fi
row "$m"; rel=${w//.//}; mkdir -p "$O/$rel"; stage_one "$O/$rel/S1.lean"; parts=--parts=plus
case $fam in TM2) t=tail8t_T_i; lab=E1D.EBLabMonoTPV2; tof=E1D.EBLab.tailTM2; fof=E1D.EBLab.fsTM2; th=TM2;; TM2Q) t=tail8tq_TZQ_i; lab=E1D.EBLabTZQV1; tof=E1D.EBLab.tailTM2Q; fof=E1D.EBLab.fsTM2Q; th=TM2Q;; TZg) t=tail8u_TZg_i; lab=E1D.EBLabTZgV1; tof=E1D.EBLab.tailTZg; fof=E1D.EBLab.fsTZg2; th=TZg;; pin) t=tail8t_P_i; lab=E1D.EBLabTZgV1; tof=E1D.EBLab.tailTZg; fof=E1D.EBLab.fsTZg2; th=TZg; parts="--parts=one --part-base=1000";; esac
for f in "$D"/tails/$t*.json.zst; do b=$(basename "$f" .zst); zstd -dcqf "$f" > "$T/tails/$b"; done
python3 -I -B "$P/cover/window_cover.py" --sidecar="$sj" --tailpat="$T/tails/$t%d.json" --labels=$ev --procs=1 --mode3 $parts --odd-vacuous --dms=4 --dmt=26 --tbail=0.5 --maxleaves=512 --leandir="$O" --mod=$w.E --imp=$w.S1,$lab --b1=$w.S1.b1Of --outs=$w.S1.outsOf --tailof=$tof --fsof=$fof --chunk=32 > "$T/two.log" 2>&1 || { tail -n 3 "$T/two.log"; echo "cover failed"; exit 5; }
[ -s "$O/$rel/E/Hok2.lean" ] || { grep TOTAL "$T/two.log"; echo "the cover is not closed"; exit 6; }; python3 -I -B "$P/share_steps.py" "$O/$rel/E" > "$T/three.log" 2>&1 || { echo "step three failed"; exit 7; }
rm -f "$O/$rel/WM.lean"; python3 -I -B "$P/window_theorem_$th.py" "$sj" $w.E $w.WM "$O/$rel/WM.lean" > "$T/four.log" 2>&1 || { tail -n 3 "$T/four.log"; echo "last file failed"; exit 8; }
[ -s "$O/${M//.//}.lean" ] && echo "written $M" || { echo "not written: $M"; exit 9; }; }
# each call works in a folder of its own below OUT/.work and moves the finished texts to their places by renaming them: calls side by side, also for one window, do not meet; OUT/.work can be deleted when no call runs
main(){ set -uo pipefail; mkdir -p "$2/.work" || exit 2; Z=$(cd "$2" && pwd); X=$(mktemp -d "$Z/.work/run.XXXXXX") || exit 2; r=$(write_texts "$1" "$X"); c=$?
if [ $c = 0 ]; then (cd "$X" && find . -path ./.work -prune -o -type f -name '*.lean' -print) | while IFS= read -r f; do mkdir -p "$Z/${f%/*}"; mv -f "$X/$f" "$Z/$f"; done; find "$X/.work" -type f -size +0 | while IFS= read -r f; do : > "$f"; done; fi; echo "$r"; exit $c; }
main "$@"; exit
