verifying "l_sep.c";
resource buf(p: uint8*, n: uint64) { owns p[0u64..n]; }
void g(uint8* p, uint64 n) { consumes p[0u64..n]; produces uninitialized(p[0u64..n]); }
int32 h(const uint8* q, uint64 n) { views q[0u64..n]; requires 1u64 <= n; ensures result == 0; } 
int32 f(uint8* p, uint8** pp, uint8** qq, uint64 n) {
  owns buf(p, n); views pp[0..1]; requires qq == pp; requires pp[0] == p; requires 1u64 <= n;
} by { step(); step(); have z == p by close(); with (buf(p, n)) { have separate(buf(z, n), memory(p[0u64..n])) by close(); step(); step(); } step_until(function.exit); close(); }
