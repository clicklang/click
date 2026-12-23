# True programs newer masters refuse (lane 29, 2026-12-23 18:00 UTC, C only)

3,424 of its own test programs that verified on 42385e10 were rerun on e456a225:
3,418 still verify, 6 do not. Older losses were rerun on e456a225 or #7737's build.

Worth restoring:
1. #7713, 5 programs: `*o = *p` with field-by-field ownership and padding (lane 5 on it).
2. #7662, 21: after a `do` loop, or a `while` whose test changes a variable, `loop ensuring`
   no longer has the invariant (`do { i = i + 1; } while (i < 3)`, `ensuring { fact i == 3; }`). No way round found.
3. #7611, 18: a resource fact over both indexes of a 2-D array. Way round: two nested `forall`s.
4. #7673, 23: `r = x / 2 + id(2); get(&x);` in a loop. Fix: #7688, reviewed, waits for the user.

By design or with an easy way round: #7691 (18, own `ffs`, `isnan`...: rename or `static`), #7615 (8),
#7658 (4), #7627 (2), and one program each for #7603, #7609, #7676, #7677, #7684, #7660.
