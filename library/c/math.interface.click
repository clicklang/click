int32 __builtin_isinf_sign(double x) {
    ensures ieee_eq(x, float64_from_bits(0x7ff0000000000000u64)) implies result == 1;
    ensures ieee_eq(x, float64_from_bits(0xfff0000000000000u64)) implies result == -1;
    ensures not isinf(x) implies result == 0;
}

double fabs(double x) {
    ensures isnan(x) implies isnan(result);
    ensures ieee_eq(x, float64_from_bits(0u64)) implies result == float64_from_bits(0u64);
    ensures x < float64_from_bits(0u64) implies result == -x;
    ensures x > float64_from_bits(0u64) implies result == x;
}

float fabsf(float x) {
    ensures isnan(x) implies isnan(result);
    ensures ieee_eq(x, float32_from_bits(0u32)) implies result == float32_from_bits(0u32);
    ensures x < float32_from_bits(0u32) implies result == -x;
    ensures x > float32_from_bits(0u32) implies result == x;
}
