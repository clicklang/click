verifying "t.c";
int32 eq(int32* p, int32* q) { requires p == q or address(p) != address(q); ensures result == 0 or result == 1; }
int32 f(int32* a, int32* b) { owns a[0..4]; owns b[0..4]; ensures result == 0 or result == 1; }
