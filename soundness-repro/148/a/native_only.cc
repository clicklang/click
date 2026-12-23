#include <cstdio>
#include <cstdlib>
static int live; static void* m(size_t n){ live++; return malloc(n); } static void fr(void* p){ live--; free(p); }
#define malloc(n) (int*)m(n)
#define free fr
typedef int int32;
void may(int32* x) { throw 7; }
int32 f(int32* x) { int32* p = malloc(4); if (p == 0) { return 0; } *p = 1; may(x); free(p); return 0; }
int main(){ int x=0; try { f(&x); } catch (int) {} printf("claim: no block leaks; blocks still allocated: %d\n", live); }
