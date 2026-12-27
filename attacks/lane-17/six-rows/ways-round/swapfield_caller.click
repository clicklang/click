verifying "c2.c";
resource vec(p: struct vec*) { field len: int32; owns *p; owns p->data[0..1]; fact p->len == len; }
resource spare(b: int32**) { owns *b; owns (*b)[0..1]; }
extern void f(struct vec* n, int32** b, int32* z) { owns l: vec(n); owns spare(b); requires separate(memory(*n), memory(*z)); requires separate(l, memory(*z)); requires separate(spare(b), memory(*z)); ensures separate(l, memory(*z)); }
void top(struct vec* n, int32** b, int32* z) { owns l: vec(n); owns spare(b); owns *z; ensures 0 == 0; } by { unfold(l); have separate(memory(*n), memory(*z)) by { close(); } fold(l); step(); step_until(function.exit); close(); }
