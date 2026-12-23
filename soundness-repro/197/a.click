verifying "a.c";
void w(int32* p) { owns p[0..1]; ensures p[0] == 9; }
int32 f() { ensures result == 0 or result == 1; }
