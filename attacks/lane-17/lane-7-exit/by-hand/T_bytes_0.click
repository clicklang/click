verifying "T_bytes_0.c";
resource bbuf(p: struct u*) { owns *p; owns p->d[0..p->n]; }
void f(struct u* p, uint8* a, uint8* b, int32* w) { requires aligned(p, 8); owns bbuf(p); requires p->d == a; requires p->n == 2; consumes a[2..6]; consumes a[7..9]; consumes b[0..4]; ensures separate(bbuf(p), memory(b[1])); } by { with (bbuf(p)) { step(); } step_until(function.exit); close(); }
