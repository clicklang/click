verifying "opt_of_null_opened_and_dropped.c";
resource cblk(p: int32*) { if p != 0 { owns allocation(p, 4); owns *p; } }
resource opt(k: int32) { let q: int32* where 0 == 0; owns cblk(q); }
resource nz(k: int32) { let q: int32* where q != 0; owns cblk(q); }
void run() { consumes cblk(0); }
