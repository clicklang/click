target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "pop_control_lost_beside_another.c";
resource blk(p: int32*) { owns allocation(p, 4); owns p[0..1]; }
resource box(k: int32) { let q: int32* where 0 == 0; owns blk(q); }
authorized resource ref(obj: struct object*) {}
resource ctl(obj: struct object*) { owns allocation(obj, sizeof(struct object)); owns *obj; owns authority(ref(obj)); fact obj->refs == count(ref(obj)); }
resource hc(k: int32) { let o: struct object* where 0 == 0; owns ctl(o); }
resource hr(k: int32) { let o: struct object* where 0 == 0; owns ref(o); }
extern void get() { produces box(0); }
void run(struct object* a, struct object* b) { requires a != b; consumes ctl(a); owns ctl(b); }
