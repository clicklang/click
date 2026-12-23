verifying "t.c";
int32 f(int32* m) { owns m[0..4]; ensures result == 2; }
