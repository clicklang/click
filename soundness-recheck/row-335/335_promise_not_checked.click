verifying "335_promise_not_checked.c";
extern void lose(uint8* a) { consumes a[0..1]; produces uninitialized(a[0..1]); }
void f(uint8* a) { requires defined(a[0]); owns uninitialized(a[0..1]); }
int32 g() { ensures 0 == 0; }
