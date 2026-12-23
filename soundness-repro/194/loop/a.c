typedef int int32;
union w { int32 i; int32* q; };
struct u { int32 tag; union w w; };
int32 f(struct u* a, struct u* b) { int32 i; i = 0; while (i < 2) { if (i == 1) { *b = *a; } i = i + 1; } return b->w.i; }
