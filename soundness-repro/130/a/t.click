verifying "t.c";
int32* g() { ensures result != 0; }
int32 f() { ensures result == 1; }
