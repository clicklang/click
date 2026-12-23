verifying "t.c";
int32 get(int32* p) { owns p[0..1]; ensures result == result; }
int32 top() { ensures result == result; }
