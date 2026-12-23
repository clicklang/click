verifying "t.c";
double add_one(double x) {
    requires x == float64_from_bits(0x7ff8000000000123u64);
    ensures result == float64_from_bits(0x7ff8000000000000u64) by { step(); rewrite(x, float64_from_bits(0x7ff8000000000123u64)); close(); }
}
