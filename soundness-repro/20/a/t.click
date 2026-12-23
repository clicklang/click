verifying "t.c";
contract int32 Reader(int32* p) { owns uninitialized(p[0..1]); }
int32 get(int32* p) { owns p[0..1]; }
int32 use(int32 (*f)(int32*)) { requires Reader(f); ensures result == result; }
int32 top() { ensures result == result; }
