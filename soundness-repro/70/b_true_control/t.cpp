struct G { int* s; int* o; G(int* q) noexcept : s(q), o(q) {} ~G() noexcept { *o = *s; } };
int f(int& r) noexcept { int x = 41; G g(&r); g.s = &x; x = 42; return 0; }
