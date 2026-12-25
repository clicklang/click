verifying "t.c";
resource bytes(p: uint8*) { owns p[0..8]; }
void f(struct P* p) { consumes uninitialized(*p); produces bytes(p as (uint8 *)); ensures 0 == 0; } by { step_until(function.exit); fold(bytes(p as (uint8 *))); close(); }
