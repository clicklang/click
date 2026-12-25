verifying "t.c";
spec enum Bx<T> { Of(T), No, }
int32 f(uint32 n, uint64 m, uint8 b, int32* p, double d) { requires n == 4294967295u32; requires m == 18446744073709551615u64; requires b == 255u8; ensures match Bx::Of(p) { Bx::Of(x) => (let y = x; y + 1), Bx::No => p } == p + 1; }
