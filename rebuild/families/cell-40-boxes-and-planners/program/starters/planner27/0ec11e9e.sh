#!/bin/bash
# : K40SZ/planner27.bin of kit near5b with ONE line repaired (planner27r_real.bin: the masses are halved in the direction that is really the widest; before, all three widths were 0 as whole numbers on small boxes and eta was always taken) and a longer descent in the squares (allowed growth 12, look 4 levels ahead; before 4 and 2)
# another part limit of 900 seconds by the clock as before. The planner is not part of any proof.
a=("$@"); a[2]=12; a[3]=4; exec timeout --foreground -k 5 900 "$(dirname "$0")/planner27r_real.bin" "${a[@]}"
