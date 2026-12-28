See CHECK.md. Sources in `program/`, examples with planted faults in `planted/`.

Build: `g++ -O2 -std=c++17 -pthread -o closure program/closure.cpp`, `g++ -O2 -std=c++17 -o file_list program/file_list.cpp`; the Lean programs run with `lean --run`.
Order of a rebuild of the last file: compile everything below it once, or fetch the 202,019 files at or below the light modules and the direct imports; then `compile_light.sh`.
