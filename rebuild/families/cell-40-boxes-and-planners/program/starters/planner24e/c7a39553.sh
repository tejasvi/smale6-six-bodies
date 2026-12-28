#!/bin/bash
# : some planner runs never end (boxes without a register cost nothing in its estimate); after 900 s the plan comes back without its last line and the command writes the solution down as OPEN. The planner is not part of any proof.
exec timeout --foreground -k 5 900 "$(dirname "$0")/planner24e_real.bin" "$@"
