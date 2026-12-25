verifying "branch_1_or_2_joined_return_1.c";
resource blk(p: int32*) { owns allocation(p, 4); owns p[0..1]; }
resource box(k: int32) { let q: int32* where 0 == 0; owns blk(q); }
extern void get() { produces box(0); }
void run(int32 c) { produces box(0); } by { branch ensuring { owns box(0); } { true => { step(); } false => { step(); step(); } } step_until(function.exit); close(); }
