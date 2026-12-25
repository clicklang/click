verifying "unfold_refold_memory_only.c";
resource m(k: int32) { let q: int32* where 0 == 0; owns q[0..1]; }
void lose() { owns 2 of m(0); } by { let { q: x } = unfold(m(0)); fold(m(0)); step_until(function.exit); close(); }
