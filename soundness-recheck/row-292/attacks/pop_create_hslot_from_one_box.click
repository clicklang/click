target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "pop_create_hslot_from_one_box.c";
resource blk(p: int32*) { owns allocation(p, 4); owns p[0..1]; }
resource box(k: int32) { let q: int32* where 0 == 0; owns blk(q); }
authorized resource slot(pool: int32*, p: int32*) { owns allocation(p, 4); owns p[0..1]; }
authorized resource hslot(pool: int32*, k: int32) { owns box(k); }
extern void get() { produces box(0); }
void run(int32* a, int32* p, int32* q) { owns authority(hslot(a, _)); requires count(hslot(a, _)) < 100; consumes 2 of box(0); produces hslot(a, 0); produces box(0); } by { create(hslot(a, 0)); step_until(function.exit); close(); }
