verifying "t.c";
int32* id(int32* p) { ensures result == p; }
int32 f() { ensures result == 1; }
