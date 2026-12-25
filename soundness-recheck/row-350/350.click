verifying "350.c";
int32 f(struct n* n) { requires defined(n->z); ensures result == 0; }
int32 g() { ensures result == 0; }
