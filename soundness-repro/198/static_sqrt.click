verifying "static_sqrt.c";
double sqrt(double x) { ensures ieee_eq(result, float64_from_bits(0x401c000000000000u64)); } by { step_until(function.exit); close(); }
int32 f() { ensures result == 1; } by { step_until(function.exit); close(); }
