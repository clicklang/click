verifying "t_struct_badtail.c";
resource blk(p: struct s*) { field v: int32; owns allocation(p, sizeof(struct s)); owns p->v; }
resource tail(r: int32*) { field v: int32; owns *r; }
extern void drop(struct s* p) { consumes z: blk(p); }
void f(int32* r, struct s* q) { owns h: tail(r); consumes k: blk(q); ensures 0 == 0; } by {
    step(drop, { z: k });
    step_until(function.exit);
    close();
}
