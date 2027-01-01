#include <stdint.h>
struct m { int k; };
int f(struct m *a, struct m *b) { return (uintptr_t)a < (uintptr_t)b; }
