#include <cstdio>
int f() noexcept;
int g(int x) noexcept { return 2; }
int main(){ printf("claim: 1; got %d\n", f()); }
