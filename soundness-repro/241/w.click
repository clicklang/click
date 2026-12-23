verifying "w.c";
int32 at(uint8* p, int32 i, int32 m) { requires 0 <= i and i < m; views p[0..m]; ensures result == (p[i] as int32); }
int32 mid(uint8* q, int32 a, int32 m) { requires a == 2147483000 and m == 1000; owns (q + a)[0..5]; owns uninitialized((q + a)[5..6]); owns (q + a)[6..m]; ensures result == result; }
