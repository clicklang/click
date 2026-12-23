verifying "t.c";
int32 f(int32 x) { owns c; requires 0 <= c and c <= 10; ensures c == old(c) + 1; ensures result == x; }
int32 g() { owns c; ensures result == 2; }
