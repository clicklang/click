verifying "292_heap_unfold_1_of_2_free_nothing.c";
resource r(k: int32) { let q: int32* where q != 0; owns allocation(q, 4); owns q[0..1]; }
int32 f() { consumes 2 of r(0); ensures result == 1; }
