#!/bin/bash
# SCLU/plannerU2.bin: tree planner of the united kit U2 (program plnU2 beside this file), limit 900 s by the clock
exec timeout 900 "$(dirname "$(readlink -f "$0")")/plnU2" "$@"
