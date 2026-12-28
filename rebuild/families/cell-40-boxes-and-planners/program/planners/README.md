# The search programs (planners) of cell 40, inputs 30 and 31: their texts, and how to make them again

1. **What they are.** A command of this cell (for example `i41p`, `z40s`, `chart_box`) starts a program beside its kit while Lean compiles a module. The program answers with a plan: how to cut the box, and which test closes each piece. Lean builds the proof from the plan and the kernel checks it. Nothing in the proof rests on these programs: a wrong plan is refused by the kernel, a missing one leaves the module without a proof.

2. **What lies here.**
   - `src/<program>/`: the Lean texts of the program itself and its small C files; `MODULES` (order of compiling), `LINK` (order of all modules at the link), `FRONT` (objects in front of them), `BUILD_NAME` (the name at the first link, it stands inside the program).
   - `lib/`: the 177 library modules of the cell that are linked into the programs, as texts, listed in an order of import in `LIB_MODULES`. 174 of them are the texts of the proof (out of the heads of five the name of a page of ours was taken); `K40S.Nat1`, `K40S.Nat2` and `K40S.Ev2C` are fast versions of tests for the planners only and stand nowhere else.
   - `fast/`: C++ texts of three objects with fast whole-number kernels (`OBJECTS`: object, main text, list of name spaces, sum of the object that was used), and `cpuid_zen5.c` (how the arithmetic library asks for the processor; speed only).
   - `NEEDED_LIBRARY.tsv`: the 4,690 modules outside Mathlib that stand below the programs. Their compiled files are needed, except the three that this folder makes itself.
   - `KEPT.tsv`: program, SHA-256 of the program that was used for the proof, SHA-256 of the program that `build_planners.sh` makes (point 4).
   - `build_planners.sh`: makes everything; its head says what each stage does.

3. **How to make them.** Work in a copy of this folder, the script writes into it. Set `LEAN_HOME` (Lean 4.35.0), `MATHLIB_PACKAGES` (the folder `.lake/packages` of the compiled Mathlib) and `LIBRARY` (one folder with the compiled files of the modules in `NEEDED_LIBRARY.tsv`, files or links), then

       bash build_planners.sh . 40 fast lib comp link

   `40` is the number of processes side by side. The stage `fast` needs `g++` and `ld`; it may run on another machine than the other three, in the same folder. Afterwards `bin/<program>` leads to each program, and `RESULT.tsv` says `SAME_BYTES` when it has the third sum of `KEPT.tsv`.
   With 40 processes side by side, on a machine shared with other work, all 67 programs took 7 to 8 minutes, some 2.5 processor hours and at most 35 GiB of memory; the folder then holds some 10 GB.

4. **What decides over the bytes.** The code, not the comments: a changed comment gives the same sum, a changed number another one (both tried). The clang of the Lean toolchain and the order of the link matter; the machine does not. One folder would: `lean.h` writes the path of its own file into 25 of the 67 programs (the macro `__FILE__`). The script therefore puts `/lean` in place of the folder in which Lean lies, and the bytes are the same wherever that is. The programs that we used for the proof hold the name of our folder there: that is the only difference between the second and the third sum in `KEPT.tsv` (but for `hgpU2x`, point 5). With the name of our folder (variable `LEAN_PREFIX`) 66 of the 67 programs came out with the second sum; for 42 programs the two sums are the same. For the objects in `fast/` it is g++ 15.2.0; another compiler gives other bytes and the same answers.

5. **Two programs with one name, and one text that is not the exact one.** `hgpU2` and `hgpU2x` are two versions of a program that two kits know under the same name `hgpU2`; `hgpU2x` is the older one (a library without the search for the direction with the fewest living squares). For `hgpU2x` the exact wording of one function of the planner (`solW` in `HGMP40/PlanP1.lean`) was not saved. The text here was written again from the kept program; it gives a program with other bytes than the kept one (the third sum in `KEPT.tsv` is that of the text given here) and the same answers: on 16 boxes with two settings each, the whole answer (the plan and all counts, without the time) was the same as that of the program used for the proof, 32 of 32. `hgpU2` differs from it in 26 of these 32 cases, so the comparison does see a difference. The other 66 programs come out byte for byte, but for the name of that folder.

6. **The clock.** The planners work against a clock (variable `K40CLOCK` in the small shell texts that start them). On a slower or faster machine another plan can win; the module then has other bytes and the same statement.
