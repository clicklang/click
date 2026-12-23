verifying "a.c";
void seti(int32 n) { owns g; ensures g == n; }
int32 geti() { views g; ensures result == g; }
int32 f() { owns g; requires g == 1; ensures result == 4; }
