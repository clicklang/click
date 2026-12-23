struct Node { int value; Node* next; };
static int* G = nullptr;
void operator delete(void* p, unsigned long) noexcept { if (G) *G = 2; }
void operator delete(void* p) noexcept { if (G) *G = 2; }
void watch(int* p) noexcept { G = p; }
int f(int& x, Node* n) noexcept { x = 1; delete n; return x; }
