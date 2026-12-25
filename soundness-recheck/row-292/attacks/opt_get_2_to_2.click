verifying "opt_get_2_to_2.c";
resource cblk(p: int32*) { if p != 0 { owns allocation(p, 4); owns *p; } }
resource opt(k: int32) { let q: int32* where 0 == 0; owns cblk(q); }
resource nz(k: int32) { let q: int32* where q != 0; owns cblk(q); }
extern void geto() { produces opt(0); }
extern void getz() { produces nz(0); }
void run() { produces 2 of opt(0); }
