struct P { unsigned char a; int b; };
int caller(struct P* p, struct P* q) { void* v = p; unsigned char* c = v; c[1] = 7; *p = *q; if (c[1] == 7) { return 1; } return 0; }
