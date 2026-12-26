verifying "j.c";
resource c(x: int32*) { let q: int32* where q == x; owns allocation(q, 8); owns q[0..2]; }
int32* r1(int32* r) { owns c(r); ensures result == r + 1; }
