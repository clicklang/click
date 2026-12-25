verifying "branch_1_2_guarded_on_c.c";
resource blk(p: int32*) { owns allocation(p, 4); owns p[0..1]; }
resource box(k: int32) { let q: int32* where 0 == 0; owns blk(q); }
extern void get() { produces box(0); }
void run(int32 c) { if c != 0 { produces box(0); } if c == 0 { produces 2 of box(0); } }
