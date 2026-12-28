#!/bin/bash
# SCLU/plannerU1.bin: tree planner of the united kit U1 (program plnU1 beside this file), limit 900 s by the clock
exec timeout 900 "$(dirname "$(readlink -f "$0")")/plnU1" "$@"
