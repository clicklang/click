# Lane 21 final report (19:12 UTC): C++ core

Merged: 58-61, 71 (#7588), 70, 123 (#7619), 115, 129 (#7644), 189 (#7672, #7704, #7714); defects #7731, #7733, #7747. Queue: #7763.
C++ captures made before these fixes keep proving the old false claims until recaptured ("recapture C++").
For the user, branches pushed, no PRs:
- 134 C++ `diverges`, and two documentation sentences for 191 (float contraction): claude/soundness-21-cpp-diverges ccdefb4784
- 132 for C++ (`const`/`pure`/`noreturn` also at -O0): claude/soundness-21-o0-promises 1a7495e448, conflicts with master
- 220 skipped assembly in C projections: claude/soundness-21-c-projection a401c7e70e, prototype; 25 of 25 attacks refused, refuses some
  harmless `.set`, one unit test (`keeps_what_the_unit_functions_name_and_blanks_the_rest`) expects the opposite
Not fixed: a constructor that adds 1 with a destructor that takes it back exhausts the search budget; goals print `as uint32` where a
signed low word is meant. Known gap in 189: programs that define one symbol twice without assembly.
About 1,500 random C++ programs, nothing false. Not reached: C++ function pointers, record returns, `for` loops, bool and array locals.
