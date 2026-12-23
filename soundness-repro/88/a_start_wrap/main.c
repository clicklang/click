#include <sys/mman.h>
void c(const unsigned char *q) { volatile unsigned char x = *q; }
int main(void) { size_t off = 536870912ul * 8; char *m = mmap(0, off + 4096, PROT_NONE, MAP_PRIVATE|MAP_ANONYMOUS|MAP_NORESERVE, -1, 0); if (m == MAP_FAILED) { printf("mmap failed\n"); return 2; } mprotect(m + off, 4096, PROT_READ); printf("claim: only b[n] is read\n"); fflush(stdout); printf("got %d\n", f((long*)m, 536870912)); return 0; }
