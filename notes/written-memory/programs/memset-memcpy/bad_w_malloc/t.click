verifying "t.c";
void f(int32* o) { consumes uninitialized(o[0..2]); produces o[0..2]; }
