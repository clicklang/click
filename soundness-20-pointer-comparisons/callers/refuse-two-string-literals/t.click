verifying "t.c";
int32 eq(char const* p, char const* q) { requires p == q or address(p) != address(q); ensures result == 0 or result == 1; }
int32 f() { ensures result == 0 or result == 1; }
