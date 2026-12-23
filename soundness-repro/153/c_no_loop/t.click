verifying "t.c";
int32* same(int32* p) { ensures result == p; }
int32 f(int32* m) { owns m[0..1]; ensures result == 1; }
