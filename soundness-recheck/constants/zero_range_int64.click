verifying "zero_range_int64.c";
void zero(int8* p, int64 n) {
    requires n == 3000000002i64;
    views p[0..n];
    ensures (3000000000i64..n).all(|k| { p[k] == 0 });
}
