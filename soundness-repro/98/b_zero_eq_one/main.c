#include <sys/mman.h>
int main(void) { size_t n = 2147483648ul + 4096; unsigned char *m = mmap(0, n, PROT_READ|PROT_WRITE, MAP_PRIVATE|MAP_ANONYMOUS|MAP_NORESERVE, -1, 0); if (m == MAP_FAILED) { printf("mmap failed\n"); return 2; } printf("claim: 0 == 1 after f returns; it returned %d\n", f(m + 2147483648ul + 1)); return 0; }
