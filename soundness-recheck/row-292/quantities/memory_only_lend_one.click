verifying "memory_only_lend_one.c";
resource m(k: int32) { let q: int32* where 0 == 0; owns q[0..1]; }
void one() { owns m(0); }
void lose() { owns 2 of m(0); }
