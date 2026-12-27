verifying "T_result_phi_1.c";
resource buf(p: struct s*) { owns *p; owns p->d[0..p->n]; }
int32* f(struct s* p, int32* a, int32* b, int32 i, int32 n) { requires aligned(p, 8); owns buf(p); requires p->d == a; requires p->n == 2; consumes a[2..3]; consumes a[4..6]; consumes b[0..4]; ensures separate(buf(p), memory(result[2])); } by { with (buf(p)) { step(); } if (i != 0) { step_until(function.exit); close(); } else { step_until(function.exit); close(); } }
