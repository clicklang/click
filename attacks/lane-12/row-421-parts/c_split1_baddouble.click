verifying "c_split1_baddouble.c";
resource blk(p: int32*) { field v: int32; owns allocation(p, 8); owns p[0..1]; owns p[1..2]; fact p[0] == v; }
extern void drop(int32* p) { consumes z: blk(p); }
void f(int32* p, int32* q) { owns h: blk(p); consumes k: blk(q); ensures 0 == 0; } by {
    step(drop, { z: k });
    step_until(function.exit);
    close();
}
