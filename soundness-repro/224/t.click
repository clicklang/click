verifying "a.c";
verifying "b.c";
void s() { owns v; ensures v == 2; }
int f() { owns v; requires v == 1; ensures result == 0; }
