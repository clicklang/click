verifying "351.c";
int32 f(struct n* n, int32* q) { requires q == n->z; ensures result == 0; }
int32 g() { ensures result == 0; }
