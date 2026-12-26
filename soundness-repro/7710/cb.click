verifying "j.c";
contract void Fr(int32* x) { consumes c(x); } resource c(x: int32*) { let q: int32* where q == x; owns allocation(q, 4); owns q[0..1]; }
int32 w1(int32* x, void (*cb)(int32*)) { requires Fr(cb); consumes c(x); ensures 0 == 0; }
