verifying "d_struct1_baddouble.c";
resource blk(p: struct s*) { field v: int32; owns allocation(p, sizeof(struct s)); owns p->v; owns p->w; fact p->v == v; }
extern void drop(struct s* p) { consumes z: blk(p); }
void f(struct s* p, struct s* q) { owns h: blk(p); consumes k: blk(q); ensures 0 == 0; } by {
    step(drop, { z: k });
    step_until(function.exit);
    close();
}
