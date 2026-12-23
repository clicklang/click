verifying "t.c";
int32 fits(uint64 n, uint64 cap) { ensures result != 0 implies (let s = n; s) < cap; ensures result != 0 implies n + 1 <= cap; }
