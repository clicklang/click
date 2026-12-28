verifying "t_part_badtail.c";
resource blk(p: int32*) { field v: int32; owns allocation(p, 8); owns p[0..1]; }
resource tail(r: int32*) { field v: int32; owns *r; }
extern void drop(int32* p) { consumes z: blk(p); }
void f(int32* r, int32* q) { owns h: tail(r); consumes k: blk(q); ensures 0 == 0; } by {
    step(drop, { z: k });
    step_until(function.exit);
    close();
}
