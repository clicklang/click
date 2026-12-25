# C against gcc and clang on master 7cd2653e01

Every program is compiled with clang -O0 (undefined behavior trapped) and gcc -O2.
Click gets the true result, a false one, and `0 == 0` where the program is undefined.

- `g.py A B`: random functions on typed parameters with stated values.
- `g2.py A B`: random `main`s writing through aliasing pointers into arrays, structs, bit-fields and globals.
- `g3.py A B`: random functions of unknown 8-bit inputs; every input is run, and the claims fail only at the rarest one.
- `d.py`, `e.py [regex]`: hand-written programs. `m2.py`, `m4.py`, `m5.py`: the reduced crashes.
- `sum.sh`, `sy.sh`: summaries of a result file.

Set `S` to a folder with `bin/click-m7c` and `p16/`, and `B` to another binary name.

No false claim and no undefined program was accepted. Two crashes and some refusals of correct programs were found.

clang's checker also traps on a bad constant shift in the arm of `? :` that is not taken.
`g.py` and `g2.py` now call a program undefined only when gcc's checker agrees. The saved result files are from before that;
`recount.py` rechecks them: 27 of 569 were defined, and Click accepted no false result for them (`r.recount`).
`g3.py` still uses clang alone.
