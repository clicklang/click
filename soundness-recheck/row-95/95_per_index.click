verifying "95_per_index.c";
resource b(p: int32*, n: int32) { forall (k: int32) where 0 <= k and k < n { owns p[k..k + 1]; } }
void f(int32* p) { consumes uninitialized(p[0..2]); produces b(p, 2); }
