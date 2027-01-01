verifying "t.c";
int32 eq(int32* p, int32* q) { requires p == q or address(p) != address(q); ensures result == 0 or result == 1; }
int32 f(int32* a, int32 i, int32 j) { views a[0..10]; requires 0 <= i and i < 10 and 0 <= j and j < 10; ensures result == 0 or result == 1; }
