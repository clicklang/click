verifying "a.c";
int32 f() { owns g; requires g == 1; ensures result == 7; }
