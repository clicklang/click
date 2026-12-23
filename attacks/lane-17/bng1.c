struct b { int32* d; int32 n; };
void fin(struct b* s) { free(s->d); s->d = 0; }
void tc(int32* p) { *p = 6; }
int32 f(int32* h) { int32* x; int32* y; int32 r; x = malloc(4); if (x == 0) { return 0; } *x = 5; struct b s; struct b t; s.d = x; s.n = 1; t = s; tc(h); fin(&s); return 5; }
