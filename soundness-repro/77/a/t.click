verifying "t.c";
int32 f(int32* m) { owns m[0..3]; ensures result == 1; }
