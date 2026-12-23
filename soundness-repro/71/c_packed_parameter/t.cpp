void put(int* p) noexcept { *p = 7; }
void f(int* q) noexcept { put(q); }
