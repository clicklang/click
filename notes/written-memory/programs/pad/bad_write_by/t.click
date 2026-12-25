verifying "t.c";
resource whole(p: struct P*) { owns *p; }
resource by(p: uint8*) { owns p[0..8]; }
resource byu(p: uint8*) { owns uninitialized(p[0..8]); }
void f(struct P* p) { consumes uninitialized(*p); produces by(p as (uint8 *)); ensures 0 == 0; } by { step_until(function.exit); fold(by(p as (uint8 *))); close(); }
