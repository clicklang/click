verifying "t.c";
contract int32 Acquire(int32* p, int32* q) { owns p[0..1]; produces q[0..1]; }
int32 peek(int32* p, int32* q) { views p[0..1]; }
int32 use(int32 (*f)(int32*, int32*), int32* p, int32* q) { requires Acquire(f); owns p[0..1]; produces q[0..1]; }
int32 top(int32* p, int32* q) { owns p[0..1]; }
int32 client() { ensures result == 2; }
