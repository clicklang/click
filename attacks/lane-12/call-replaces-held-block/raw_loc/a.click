verifying "t.c";
resource holder(b: struct box*) { owns b->cell; owns b->cell[0..1]; owns allocation(b->cell, 4); }
extern int32* mk() { produces result[0..1]; produces allocation(result, 4); }
extern void drop(int32* n) { consumes n[0..1]; consumes allocation(n, 4); }
void touch(struct box* b) { owns holder(b); } 
int32 f(struct box* b) { owns holder(b); ensures 0 == 0; } 
