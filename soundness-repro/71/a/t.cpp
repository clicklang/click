void put(int* p) noexcept { *p = 7; }
int f() noexcept { char c = 1; int x __attribute__((aligned(1))) = 5; put(&x); return x; }
