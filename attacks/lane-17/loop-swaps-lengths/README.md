# A loop that swaps two folded local lengths

`sC` is the true control. `sF` claims after the loop, and `sB` at the start of
each pass, that `vec(&i, d)` still contains `d[0]`; both are false and accepted on
master 8bb2308a. `sJ` claims it of `j` and is refused there too.
