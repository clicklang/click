verifying "t.c";
int32 nearzero(double x) { ensures x < float64_from_bits(0x3e112e0be826d695u64) implies result == 1; }
int32 f() { ensures result == 1; }
