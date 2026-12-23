verifying "t.c";
int32 cnz(int32* p) { ensures p != 0 implies result == 1; ensures p == 0 implies result == 0; }
int32 f() { ensures result == 1; }
