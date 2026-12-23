#include <cstdio>
// t.cpp, with put reporting the alignment its contract requires
void put(int* p) noexcept { printf("put: address%%4=%lu (contract requires 0) ", (unsigned long)p%4); *p = 7; }
int f() noexcept { char c = 1; int x __attribute__((aligned(1))) = 5; put(&x); return x+(c-c); }
int main(){ printf("f=%d\n", f()); }
