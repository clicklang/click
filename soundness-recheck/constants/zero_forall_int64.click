verifying "zero_forall_int64.c";
void zero(int8* p, int64 n) {
    requires n == 3000000002i64;
    views p[0..n];
    ensures forall (k: int64) { 3000000000i64 <= k and k < n implies p[k] == 0 };
}
