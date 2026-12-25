verifying "t.c";
void f(struct P* p) { consumes *p; produces (p as (uint8 *))[0..8]; ensures 0 == 0; }
