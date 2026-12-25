verifying "memory_only_2_to_1.c";
resource m(k: int32) { let q: int32* where 0 == 0; owns q[0..1]; }
void lose() { consumes 2 of m(0); produces m(0); }
