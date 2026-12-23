void f(int* p __attribute__((align_value(64)))) noexcept { p[0] = 1; p[1] = 1; p[2] = 1; p[3] = 1; }
