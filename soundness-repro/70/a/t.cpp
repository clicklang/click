__attribute__((noinline)) void touch(int* p) noexcept;
void touch(int* p) noexcept { *p = 7; }
struct G { int* s; int* o; G(int* q) noexcept : s(q), o(q) {} ~G() noexcept { int t = 0; touch(&t); *o = *s; } };
int f(int& r) noexcept { G g(&r); int x = 41; g.s = &x; touch(&x); x = 42; return 0; }
