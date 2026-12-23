verifying "t.c";
int32 fits(uint64 n, uint64 cap) { ensures result != 0 implies (let s = n; s + 1) <= cap; }
