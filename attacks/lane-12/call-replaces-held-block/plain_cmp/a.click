verifying "t.c";
resource blk(q: int32*) { owns q[0..1]; owns allocation(q, 4); fact q != 0; }
resource holder(b: struct box*) { owns b->cell; owns blk(b->cell); }
extern int32* mk() { produces blk(result); }
extern void drop(int32* n) { consumes blk(n); }
void touch(struct box* b) { owns holder(b); } 
int32 f(struct box* b) { owns holder(b); ensures 0 == 0; } 
