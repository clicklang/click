verifying "292_heap_drop_r_control.c";
resource r(k: int32) { let q: int32* where q != 0; owns allocation(q, 4); owns q[0..1]; }
int32 f() { consumes r(0); ensures result == 1; }
