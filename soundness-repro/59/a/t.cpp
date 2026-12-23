extern "C" void put(int** p) noexcept { **p = 7; }
void f(int& out) noexcept { int* x __attribute__((cleanup(put))) = &out; *x = 1; }
